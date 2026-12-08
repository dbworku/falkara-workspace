/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import TypeScript.Kernel.Memory
public import TypeScript.Kernel.Signature

/-! # Checked binary64 dense and scatter row writers

Lowers {lit}`denseRows` and {lit}`scatterRows` with unified fixed-buffer, disjointness, and
positive safe-integer capacity guards, splitting conditional step triples into statement branches
so fast/slow numeric arms allocate zero heap tuples. -/

public section

namespace Translator.TypeScript

/-- Lower a dense or scatter-add binary64 row writer into a reusable checked host function. -/
def writerBlock (s : KernelScope) (rows width step : Expression)
    (plan : Sum (Expression × Expression) (Expression × Expression × Expression × Expression)) :
    Option (List Statement) := do
  let ref := s.ref
  let c := s.bind
  let guardBad := fun bad message ↦ guardFault s bad message (some (nat 0)) []
  let checked := fun bad message operand ↦ guardFault s bad message (some operand) []
  let row := ref "row"
  let lane := ref "i"
  let source := ref "source"
  let out := ref "out"
  let scratch := ref "scratch"
  let dest := Expression.binary .add (ref "base") lane
  let buildUpdate := fun (carry : Bool) ↦ applyStep step [ref "acc", ref "delta"] <|
    branchValue fun pair ↦ do
      let (prepare, next, value, accepted) := match pair with
        | .asConst (.array [a, .asConst (.array [b, ok])]) => ([], a, b, ok)
        | _ =>
          let tail := Expression.element (ref "pair") (nat 1)
          ([c "pair" pair], .element (ref "pair") (nat 0),
            .element tail (nat 0), .element tail (nat 1))
      let check := match accepted with
        | .literal (.boolean true) => []
        | ok => [checked (.not ok) "invalid cell" (ref "cell")]
      let save := if carry then [c "next" next] else []
      let writeAcc := if carry then [.assign (s.name "acc") (ref "next")] else []
      return prepare ++ save ++ [c "cell" value] ++ check ++
        writeAcc ++ [.assignIndex out dest (ref "cell")]
  let rawUpdate ← buildUpdate false
  let carry := statementsUse (s.name "acc") rawUpdate
  let update ← if carry then buildUpdate true else pure rawUpdate
  let scan := fun count body ↦
    (if carry then [Statement.mutable (s.name "acc") (nat 0)] else []) ++
    [.forRange (s.name "i") (nat 0) count (nat 1) body]
  let (params, checks, body) ← match plan with
    | .inl (extent, read) => do
      let loop ← applyStep read [source, row, lane] fun delta ↦ some (c "delta" delta :: update)
      let group ← applyStep extent [source, row] fun value ↦ do
        let count := ref "count"
        let bounded := Expression.binary .and (.binary .lessEqual (nat 0) count)
          (.binary .lessEqual count (ref "width"))
        return [c "extent" value, c "count" (math "trunc" [ref "extent"]),
          checked (.not bounded) "invalid extent" (ref "extent")] ++ scan count loop ++
          [.ifElse (.binary .lessThan count (ref "width")) [.expression none (method out "fill"
            [nat 0, .binary .add (ref "base") count, .binary .add (ref "base") (ref "width")])] []]
      pure ([], [], group)
    | .inr (work, updates, address, value) => do
      let add ← applyStep value [source, row, ref "j"] fun v ↦ some [
        .assignIndex scratch (ref "slot") (.binary .add (atZero scratch (ref "slot")) v)]
      let scatter ← applyStep address [source, row, ref "j"] fun v ↦ some
        ([c "slot" (math "floor" [v]), guardBad (.not (.binary .and (.binary .lessEqual (nat 0) (ref "slot"))
          (.binary .lessThan (ref "slot") (ref "work")))) "invalid slot"] ++ add)
      pure ([c "work" work, c "updates" updates],
        [requireFixedOrdinaryView s scratch (some (nat 0)) [],
          guardBad (badScratchCapacity scratch (ref "work") (ref "width")) "scratch capacity",
          guardBad (.binary .or (overlaps source scratch) (overlaps out scratch)) "overlapping views"],
        [.expression none (method scratch "fill" [nat 0, nat 0, ref "work"]),
          .forRange (s.name "j") (nat 0) (ref "updates") (nat 1) scatter] ++
          scan (ref "width") (c "delta" (atZero scratch lane) :: update))
  let execution := [
    requireFixedOrdinaryView s source (some (nat 0)) [],
    requireFixedOrdinaryView s out (some (nat 0)) [],
    guardBad (badOutputCapacity out (ref "rows") (ref "width")) "output capacity",
    guardBad (overlaps source out) "overlapping views"] ++ checks ++
    [.forRange (s.name "row") (nat 0) (ref "rows") (nat 1)
      (c "base" (.binary .multiply row (ref "width")) :: body)]
  let args := floatWriterParameters s.name
  return [c "rows" rows, c "width" width] ++ params ++
    [.return (.arrow [] args .inline none (.block execution))]

end Translator.TypeScript
