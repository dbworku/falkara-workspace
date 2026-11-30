import { Array, Option, pipe } from 'effect';

/**
 * The index of the expression that is the value of a declaration of the text of an image, or its proof where it is a theorem, with where its digits start in the text, if the image holds a definition or a theorem of that name.
 *
 * The declaration is found by its name, as the image writes a name component by component, so that a change survives the image being written anew.
 */
const valueOf = (
  text: string,
  declaration: string,
): Option.Option<{ readonly start: number; readonly digits: string }> =>
  pipe(
    declaration.split('.'),
    Array.reduce(Option.some('0'), (prefix, component) =>
      Option.flatMap(prefix, (pre) =>
        Option.fromNullishOr(
          new RegExp(
            `^\\{"in":(\\d+),"str":\\{"pre":${pre},"str":${RegExp.escape(JSON.stringify(component))}\\}\\}$`,
            'm',
          ).exec(text)?.[1],
        ),
      ),
    ),
    Option.flatMap((name) =>
      Option.fromNullishOr(
        new RegExp(`^\\{"(?:def|thm)":\\{.*"name":${name},.*"value":(\\d+)\\}\\}$`, 'dm').exec(
          text,
        ),
      ),
    ),
    Option.flatMap((match) =>
      Option.all({
        start: Option.fromNullishOr(match.indices?.[1]?.[0]),
        digits: Option.fromNullishOr(match[1]),
      }),
    ),
  );

/**
 * The image with one byte changed in the value of a declaration, as an image corrupted in transit or by hand would be: the last digit of the index of the expression that is the value of the declaration, or the proof where the declaration is a theorem, lowered by one where it is not zero, so that the value is another expression that the image holds, which the kernel of Lean has to refuse. The expression is often no closed term, which the kernel refuses for its loose bound variables.
 *
 * None where the image holds no definition or theorem of that name.
 */
export const corrupted = (image: ArrayBuffer, declaration: string): Option.Option<ArrayBuffer> => {
  const text = new TextDecoder().decode(image);
  return pipe(
    valueOf(text, declaration),
    Option.map(({ start, digits }) => ({ start, digits, digit: digits.search(/[1-9]0*$/) })),
    Option.filter(({ digit }) => digit >= 0),
    Option.map(
      ({ start, digits, digit }) =>
        new Uint8Array(image).with(
          new TextEncoder().encode(text.slice(0, start)).length + digit,
          digits.charCodeAt(digit) - 1,
        ).buffer,
    ),
  );
};

/**
 * The image that stays well-formed and is wrong: the value of a declaration, or its proof where it is a theorem, replaced by that of another declaration, a closed term of another type, which the kernel of Lean has to refuse as a mismatch of types, as an image whose constants were mixed up would be.
 *
 * None where the image holds no definition or theorem of either name.
 */
export const swapped = (
  image: ArrayBuffer,
  declaration: string,
  donor: string,
): Option.Option<ArrayBuffer> => {
  const text = new TextDecoder().decode(image);
  return Option.map(
    Option.all([valueOf(text, declaration), valueOf(text, donor)]),
    ([{ start, digits }, given]) =>
      new TextEncoder().encode(
        `${text.slice(0, start)}${given.digits}${text.slice(start + digits.length)}`,
      ).buffer,
  );
};
