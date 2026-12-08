module

meta import Lean.Meta.Basic
meta import Translator.Target.Effect.Vector
meta import TypeScript.Print

/-!
# Vector

The module defines the checks of the tests of Effect that the vectors of the primitives take: a
value compares with its initializer and a stream with the initializers of its first elements, which
{lit}`Stream.take` collects, each with the statement that its rule assumes, and a term that binds a
name that the test binds refuses with the reason.

## Implementation Notes

The checks compare the printed tests with their expected text by {lit}`#guard_msgs` on
{lit}`#eval`, as {lit}`#guard` emits no message on success, which the linter
{option}`linter.hashCommand` of Mathlib refuses.
-/

open Translator Translator.Effect

/--
info: /** Checks that `Rational.sum(x, y)` is `x + y`. */
it('rationalAdd', () => {
const actual = Rational.sum(Rational.fromBigInt(2n), Rational.fromBigInt(3n));
const expected = Rational.fromBigInt(5n);
expect(actual).toEqual(expected);
});

/** Checks that `Stream.zip(s, t)` pairs the elements of `s` and `t`, in order. */
it('streamZip', () => {
const actual = Effect.runSync(Stream.runCollect(Stream.take(Stream.zip(s, t), 3)));
const expected = [[Rational.fromBigInt(1n), Rational.makeUnsafe(1n, 2n)]];
expect(actual).toEqual(expected);
});
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  let vectors : List Core.Vector :=
    [{ primitive := .rationalAdd
       term := .primitive .rationalAdd
        [.primitive .rationalLiteral [.natural 2], .primitive .rationalLiteral [.natural 3]]
       expected := .value (.rational 5 1) },
      { primitive := .streamZip
        term := .primitive .streamZip [.bound "s", .bound "t"]
        expected := .prefix [.pair (.rational 1 1) (.rational 1 2)] }]
  match vectors.mapM lowerVector with
  | .ok tests => IO.print (TypeScript.Statement.printBlock tests)
  | .error refusal => Lean.throwError refusal.render

/--
error: A function or a binding has no body in TypeScript, as it binds a name that strict-mode JavaScript refuses there, a reserved word, `undefined`, `arguments`, `eval`, or `__proto__`, or a name that the function binds more than once or keeps for itself.
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  let term :=
    Core.Term.bind "actual" (.number 1) (.primitive .naturalAdd [.bound "actual", .number 2])
  match lowerVector { primitive := .naturalAdd, term, expected := .value (.natural 3) } with
  | .ok _ => pure ()
  | .error refusal => Lean.logError refusal.render
