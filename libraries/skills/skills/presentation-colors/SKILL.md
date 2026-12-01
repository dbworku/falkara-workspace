---
name: presentation-colors
description: Define and use colors with @falkara/presentation. A color is a hue and a rule in its Colorimetry module, written for every medium from sRGB to HDR. Use when a project defines its brand, its surfaces or any other color with @falkara/presentation, writes colors into CSS or StyleX, or asks how colors work in Falkara.
---

# Colors with @falkara/presentation

## The model

A color is a set of decisions, never a hex code picked by eye.

- **A hue and a rule** make a color. The hue says which color it is; the rule picks the color of that hue in each medium.
- **The medium is output.** sRGB, Display P3, Rec. 2020 and BT.2100 with PQ and HLG each write the same definition in a form of their own. A project never decides a color per medium unless it means to, and then says why.
- **The foundation is fixed by the library**: the CIE 1931 2° observer and the white of CIE standard illuminant D65, taken as its spectrum. Every number is exact (`Rational` of Effect), and every color is proven to lie in the gamut of its medium before it is written.
- **Nothing reaches CSS by hand.** A project's own colors reach CSS only through `write` or `writeMedia`. Do not write `#…`, `rgb()` or `oklch()` values for them.

Everything lives in `@falkara/presentation/Colorimetry`. It runs at build time: milliseconds per color, so work colors out once and write them as CSS.

## The hue

A hue is given by a wavelength, as CIE S 017 defines it:

- `dominantWavelength` for a color the spectrum holds: red, orange, yellow, green, blue.
- `complementaryWavelength` for a color it does not: pink, purple, magenta. The color lies on the far side of the white from that spectral light, and mixed with it gives white.

The library ships no table of the CIE observer, as its license (CC BY-SA 4.0) would extend to the package. The project supplies the one row at its wavelength, from the CIE 1931 2° dataset (https://doi.org/10.25039/CIE.DS.xvudnb9b), exactly as published:

```ts
const hue =
  yield *
  Colorimetry.complementaryWavelength({
    wavelength: 518,
    xBar: Rational.makeUnsafe(4798504n, 100000000n), // 0.04798504
    yBar: Rational.makeUnsafe(6708752n, 10000000n), // 0.6708752
    zBar: Rational.makeUnsafe(8998272n, 100000000n), // 0.08998272
  });
```

- Write each value as a `Rational` from its decimal digits. Never as a JavaScript number such as `0.04798504`, which is a binary approximation and not the published value.
- Use a whole nanometer, as the table is published every 1 nm.
- Cite the dataset beside the row and say why the hue was chosen, as it is a decision of the project.
- The library cannot check that the row belongs to the wavelength, nor that a complementary wavelength suits a purple; get both from the table.

## The rules

Each rule gives a `Definition`: a color independent of the medium, which computes nothing until it is written.

**`purest({ hue, headroom? })`**: the purest color of the hue each medium shows, at the highest luminance the headroom allows. The rule for a brand.

- `headroom` is the largest linear channel relative to the white, `whiteLevel` (1) by default, so that an HDR medium shows the color as bright as SDR does.
- A headroom above 1 makes the color shine above the white in HDR, up to the peak of the medium. WCAG 2.2 says nothing about luminance above the white; never use it for text, and mind WCAG Three Flashes if it moves.

**`white`**: the white of each medium.

**`mix({ base, tint, share, luminance })`**: a mixture of two colors in each medium, as lights mix. The rule for surfaces, such as a page that is white with a little of the brand's light. Needs @falkara/presentation 0.11.0 or later.

- `share` is the share of the tint from 0 to 1, as the percentage of the tint in CSS `color-mix(in xyz-d65, base, tint P%)`. It sets the chromaticity.
- `luminance` is the relative luminance of the result as WCAG 2.2 defines it, above 0 and at most 1. It sets the lightness, and with it every contrast against the surface.

```ts
const brand = Colorimetry.purest({ hue });

const page = Colorimetry.mix({
  base: Colorimetry.white,
  tint: brand,
  share: Rational.makeUnsafe(1n, 50n),
  luminance: Colorimetry.relativeLuminance(Rational.makeUnsafe(9n, 10n)),
});
```

The tint mixes as the color it defines in each medium, so a surface follows its brand everywhere, Display P3 included.

**`byMedium(definition, exceptions)`**: a definition with an exception for some media, keyed by the names in `media`. Write beside each exception why that medium departs from the rule.

```ts
const brand = Colorimetry.byMedium(Colorimetry.purest({ hue }), {
  // Why Display P3 departs from the purest color of the hue: …
  displayP3: otherDefinition,
});
```

**`define((medium) => …)`**: a rule of the project's own. It returns an Effect of an `InGamut` color, so it ends in `inGamut(medium, color)`, which proves the color fits the medium or fails with the reason.

## Reading colors

**`writeMedia(definition)`** writes a definition for every medium and gives a record of CSS colors:

```ts
yield * Colorimetry.writeMedia(brand);
// {
//   srgb: 'color(srgb 1 0 0.79008)',
//   displayP3: 'color(display-p3 1 0 0.83057)',
//   rec2020: 'color(rec2020 1 0 0.91518)',
//   rec2100Pq: 'color(rec2100-pq 0.58069 0 0.55857)',
//   rec2100Hlg: 'color(rec2100-hlg 0.74999 0 0.70773)',
// }
```

- A failure is a `FailedInMedium` that names the medium and carries the reason.
- A second argument picks other media, such as the exact white: `Colorimetry.writeMedia(brand, Record.map(Colorimetry.media, Colorimetry.onExactWhite))`. A browser reads those on the white of the standard, five decimal places away.

**`inMedium(definition, medium)`** and **`inMedia(definition)`** give the colors without writing them, as `InGamut` values for further computation. **`write(medium, color)`** writes one; it takes a color proven in the gamut of that same medium only.

Run the definitions inside `Effect.gen` and yield each result. At the edge of a build, run the whole with `Effect.runSync`, so that a refused decision stops the build with the library's reason.

## Into CSS

Order the media from the widest support to the narrowest, as a display that shows Rec. 2020 also matches the query for Display P3:

```css
--brand: color(srgb 1 0 0.79008);
@media (color-gamut: p3) {
  --brand: color(display-p3 1 0 0.83057);
}
@media (color-gamut: rec2020) {
  --brand: color(rec2020 1 0 0.91518);
}
@media (dynamic-range: high) {
  --brand: color(rec2100-pq 0.58069 0 0.55857);
}
```

- A browser that does not know `rec2100-pq` drops that declaration and keeps the one before.
- CSS has no query that chooses between PQ and HLG; use PQ for the HDR branch.
- With StyleX, hand the record to `stylex.env` from the build, and define each color once with `stylex.defineVars` and the same queries as conditions. Components then use the variable and never see the media.

## Contrast

WCAG 2.2 Contrast (Enhanced), Level AAA, asks 7:1 for text and 4.5:1 for large text. Contrast depends on the relative luminance of the two colors alone.

- The purest color of a hue rarely reaches 7:1 against a light or a dark surface. Use a brand for surfaces, marks and large text on dark, not for body text.
- `Color.contrast`, `Color.verify` and `Color.shade` take `oklch()` colors today. Contrast between definitions, checked in every medium, is planned. Until it lands, do not pick text shades by eye: leave the color out or derive it with `Color.shade` and say which.

## Do not

- Write a project's own color as a hex, `rgb()` or `oklch()` value.
- Write a published number as a JavaScript float.
- Repeat a color per medium by hand instead of `writeMedia`.
- Pass a `Direction` where a color is expected, or a luminance in cd/m² where a value relative to the white is; the types refuse both.
- Give a color for text a headroom above `whiteLevel`.
