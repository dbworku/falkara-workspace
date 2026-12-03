module

public import Lean.Environment

import all Design.Program
import all Translator.Target.Effect.Test
import all Translator.Target.Effect.Vector

meta import Binding.Effect.Harness
meta import Lean.CoreM
meta import Lean.Util.FindExpr

/-!
# Harness

The module defines the check of the harness of a test of Effect: no declaration of a module that
writes a test, the tests of the theorems and the laws, of the vectors, and of a design, names a
member of a module of Effect but by a function of the harness, so every function of Effect that a
test trusts beyond the rules lies in {module}`Binding.Effect.Harness`, and a new one fails the
check until the harness lists it. Every one of the modules names the harness, so the check reads
the values of their declarations. The list of the harness holds every function of the harness once,
in the order of its declaration, so the register of the assumptions names the whole of the harness.

## Implementation Notes

The check reads the value of every declaration of the modules in the environment, which their
import of the whole of each module holds, rather than the text of the files, so it sees the
auxiliary declarations of a {lit}`match` as well. A declaration names a member of a module of
Effect where it applies the constructor of the member to the name of the module as a literal, as a
writer writes it, while a {lit}`match` on the symbols of a file, such as the imports of a design,
takes the constructor apart rather than builds it.

The check compares the result with its expected value by {lit}`#guard_msgs` on {lit}`#eval`, as
{lit}`#guard` emits no message on success, which the linter {option}`linter.hashCommand` of Mathlib
refuses.
-/

public section

open Lean

/-- The modules that write a test of Effect. -/
def testWriters : List Name :=
  [`Translator.Target.Effect.Test, `Translator.Target.Effect.Vector, `Design.Program]

/-- Gives every declaration of a module that writes a test whose value satisfies a predicate, by its
module and its name. -/
def writerDeclarationsWhere (environment : Environment) (predicate : Expr → Bool) :
    List (Name × Name) :=
  environment.constants.map₁.toList.filterMap fun (name, information) ↦ do
    let index ← environment.getModuleIdxFor? name
    let module ← environment.header.moduleNames[index.toNat]?
    let value ← information.value?
    if testWriters.contains module && predicate value then some (module, name) else none

/-- info: [] -/
#guard_msgs in
#eval show CoreM (List (Name × Name)) from do
  return writerDeclarationsWhere (← getEnv) fun value ↦
    (value.find? fun
      | .app (.app (.const name _) (.lit (.strVal _))) _ =>
        name == ``Translator.TypeScript.Symbol.effect
      | _ => false).isSome

-- Every module that writes a test names the harness, so the check above reads their values.
/-- info: [true, true, true] -/
#guard_msgs in
#eval show CoreM (List Bool) from do
  let naming := writerDeclarationsWhere (← getEnv) fun value ↦
    (value.find? (·.isConstOf ``Translator.Effect.Harness.symbol)).isSome
  return testWriters.map fun module ↦ naming.any (·.1 == module)

-- The list of the harness holds every function of the harness once, in the order of its
-- declaration.
/-- info: true -/
#guard_msgs in
#eval show CoreM Bool from do
  let harness ← getConstInfoInduct ``Translator.Effect.Harness
  return Translator.Effect.Harness.all.map (·.ctorIdx) == List.range harness.numCtors
