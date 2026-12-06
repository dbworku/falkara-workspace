module

public meta import Translator.Lean.Reify
public meta import Translator.Lean.Reify.Term
import Binding.Effect.Simulation.Coalgebra
import Binding.Effect.Simulation.Coalgebra.MealyMachine
import Binding.Effect.Simulation.Coalgebra.StreamCoalgebra
import Binding.Effect.Simulation.Functor
import Binding.Effect.Simulation.Functor.BinaryProductFunctor
import Binding.Effect.Simulation.Functor.EffectFunctor
import Binding.Effect.Simulation.Functor.ExponentFunctor
import Translation.Rules
import all Falkara.Simulation.Coalgebra
import all Falkara.Simulation.Coalgebra.MealyMachine
import all Falkara.Simulation.Coalgebra.StreamCoalgebra
import all TranslatorTest.Fixture.Point

/-!
# Term

The module defines the checks of the trees that the reading gives the terms of a theorem and of a
definition: a local by its name, a constant that a rule tells of without a lookup, a function of the
theory, and the constructor of a structure of the theory with the names of its fields, and the
explicit arguments of each, and the functions, the bindings, the pairs taken apart, and the
operations of the monad of the definitions of the map of the outputs of a stream coalgebra and of
two Mealy machines in series, whose functions of a map and of a bind keep the names of the fields
of the step that their parameters take.

## Implementation Notes

The checks compare the heads and the explicit arguments of the trees with their expected values
rather than the trees themselves, as a tree carries the expressions of Lean it was read from, by
{lit}`#guard_msgs` on {lit}`#eval`, as {lit}`#guard` emits no message on success, which the linter
{option}`linter.hashCommand` of Mathlib refuses. A tree of a definition is compared as text, a node
on every line, and a hygienic name as Lean prints it, with its macro scopes erased, as the scopes
change with the module that makes them.
-/

public section

open Translator Translator.Lean

/-- Gives the lines of the text of a tree, a node on every line, indented by its depth, with the
explicit arguments of an application alone, as its other arguments are types and instances, and
the body of a binding and of a pair taken apart at the depth of the node. -/
meta def linesOf : Nat → Nat → TermTree → List String
  | 0, _, _ => ["…"]
  | fuel + 1, depth, tree =>
    let indentation := "".pushn ' ' (2 * depth)
    let nameOf := fun (name : Lean.Name) ↦
      if name.hasMacroScopes then s!"{name.eraseMacroScopes}✝" else name.toString
    match tree with
    | .bound name _ =>
      [indentation ++ match name.splitOn "._@" with
        | [plain] => plain
        | hygienic :: _ => s!"{hygienic}✝"
        | [] => name]
    | .literal value _ => [s!"{indentation}{value}"]
    | .text value _ => [s!"{indentation}{value.quote}"]
    | .apply constant head arguments fields _ =>
      let written := match head with
        | .plain => ""
        | .projection field _ => s!" [projection {field}]"
        | .constructor reference _ _ => s!" [constructor {"".intercalate reference.words}]"
        | .bundle reference fields _ =>
          s!" [bundle {"".intercalate reference.words}: {", ".intercalate (fields.map
            fun (field : String × Bool) ↦ if field.2 then s!"{field.1} type" else field.1)}]"
        | .function reference _ => s!" [function {"".intercalate reference.words}]"
      let named := match fields with
        | some fields => s!" \{{", ".intercalate (fields.map Prod.snd)}}"
        | none => ""
      s!"{indentation}{constant}{written}{named}" :: arguments.flatMap fun
        | .mk argument true => linesOf fuel (depth + 1) argument
        | .mk _ false => []
    | .call function arguments _ =>
      s!"{indentation}call" :: (function :: arguments).flatMap (linesOf fuel (depth + 1))
    | .lambda binders body _ _ =>
      let names := ", ".intercalate (binders.map fun b ↦
        s!"{nameOf b.name}{if b.used then "" else " (unused)"}")
      s!"{indentation}fun {names}" :: linesOf fuel (depth + 1) body
    | .bind name value body _ =>
      s!"{indentation}have {nameOf name}" :: linesOf fuel (depth + 1) value ++
        linesOf fuel depth body
    | .destructure pair pattern body _ =>
      let named := fun (fields : Option (List (Lean.Name × String))) ↦ match fields with
        | some fields => s!" \{{", ".intercalate (fields.map Prod.snd)}}"
        | none => ""
      let rec patternOf : PairPattern → String
        | .name name => nameOf name
        | .pair fields first second => s!"({patternOf first}, {patternOf second}{named fields})"
      let taken := match pattern with
        | .name name => nameOf name
        | .pair fields first second => s!"{patternOf first}, {patternOf second}{named fields}"
      s!"{indentation}take apart into {taken}" ::
        linesOf fuel (depth + 1) pair ++ linesOf fuel depth body
    | .other _ => [s!"{indentation}other"]

/--
info: [("Option.some", "plain", ["Geometry.Point.mk"]),
  ("Geometry.Point.mk", "constructor of Point with first", ["coordinate"]),
  ("Geometry.pointAt", "function pointAt", ["coordinate"])]
-/
#guard_msgs in
#eval show Lean.MetaM (List (String × String × List String)) from do
  let rules ← rulesOf
  Lean.Meta.forallTelescope (← Lean.getConstInfo ``Geometry.pointAt_first).type
    fun _ conclusion ↦ do
      let .app (.app (.app _ sides) left) right := conclusion | return []
      let summary := fun (tree : TermTree) ↦ match tree with
        | .apply constant head arguments _ _ =>
          let written := match head with
            | .plain => "plain"
            | .projection field _ => s!"projection {field}"
            | .constructor reference fields _ =>
              s!"constructor of {"".intercalate reference.words} with {", ".intercalate fields}"
            | .bundle reference _ _ => s!"bundle {"".intercalate reference.words}"
            | .function reference _ => s!"function {"".intercalate reference.words}"
          let explicit := arguments.filterMap fun
            | .mk (.apply name _ _ _ _) true => some name.toString
            | .mk (.bound name _) true => some name
            | _ => none
          [(constant.toString, written, explicit)]
        | _ => []
      let right ← reifyTerm rules `Geometry (fuelOf right) (some sides) right
      let left ← reifyTerm rules `Geometry (fuelOf left) (some sides) left
      let inner := match right with
        | .apply _ _ [_, .mk inner _] _ _ => summary inner
        | _ => []
      return summary right ++ inner ++ summary left

/--
info: fun Output
  fun MappedOutput
    fun m
      fun inst✝
        fun inst✝
          fun coalgebra, f
            CategoryTheory.Endofunctor.Coalgebra.mk [bundle StreamCoalgebra: State type, structure]
              CategoryTheory.Endofunctor.Coalgebra.V [projection State]
                coalgebra
              TypeCat.ofHom
                fun state
                  Functor.map
                    fun step
                      Prod.mk {output, next}
                        call
                          f
                          Prod.fst {output, next}
                            step
                        Prod.snd {output, next}
                          step
                    DFunLike.coe
                      CategoryTheory.ConcreteCategory.hom
                        CategoryTheory.Endofunctor.Coalgebra.str [projection structure]
                          coalgebra
                      state
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  let information ← Lean.getConstInfo ``Falkara.Simulation.StreamCoalgebra.mapOutput
  let some value := information.value? | return
  let tree ← reifyTerm (← rulesOf) `Falkara.Simulation (fuelOf value) (some information.type) value
  IO.print ("\n".intercalate (linesOf 256 0 tree))

/--
info: fun Input
  fun Middle
    fun Output
      fun m
        fun inst✝
          fun inst✝
            fun first, second
              CategoryTheory.Endofunctor.Coalgebra.mk [bundle MealyMachine: State type, structure]
                Prod
                  CategoryTheory.Endofunctor.Coalgebra.V [projection State]
                    first
                  CategoryTheory.Endofunctor.Coalgebra.V [projection State]
                    second
                TypeCat.ofHom
                  fun x✝
                    take apart into firstState, secondState
                      x✝
                    have firstStep
                      DFunLike.coe
                        CategoryTheory.ConcreteCategory.hom
                          CategoryTheory.Endofunctor.Coalgebra.str [projection structure]
                            first
                        firstState
                    have secondStep
                      DFunLike.coe
                        CategoryTheory.ConcreteCategory.hom
                          CategoryTheory.Endofunctor.Coalgebra.str [projection structure]
                            second
                        secondState
                    TypeCat.ofHom
                      fun input
                        Bind.bind
                          DFunLike.coe
                            CategoryTheory.ConcreteCategory.hom
                              firstStep
                            input
                          fun firstResult
                            Functor.map
                              fun secondResult
                                Prod.mk {output, next}
                                  Prod.fst {output, next}
                                    secondResult
                                  Prod.mk
                                    Prod.snd {output, next}
                                      firstResult
                                    Prod.snd {output, next}
                                      secondResult
                              DFunLike.coe
                                CategoryTheory.ConcreteCategory.hom
                                  secondStep
                                Prod.fst {output, next}
                                  firstResult
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  let information ← Lean.getConstInfo ``Falkara.Simulation.MealyMachine.series
  let some value := information.value? | return
  let tree ← reifyTerm (← rulesOf) `Falkara.Simulation (fuelOf value) (some information.type) value
  IO.print ("\n".intercalate (linesOf 256 0 tree))
