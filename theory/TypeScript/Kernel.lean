/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import TypeScript.Print

/-! # Lowering bounded numeric folds and owned buffers -/

public section

namespace Translator.TypeScript

/-- The bounded loops recognized by the target. The builder receives only its index. -/
inductive Kernel where
  /-- Increasing indices with a fixed stride. -/
  | range
  /-- A while loop with an upper bound on its iterations. -/
  | boundedWhile
  /-- A bounded loop returning an observation of its final state. -/
  | whileResult
  /-- Transform a private binary64 accumulator by rows. -/
  | float64Rows
  /-- Search directly for the next byte that can change the state. -/
  | byteExits
  /-- Groups of bounded read-modify-write steps over an owned signed-word table. -/
  | scatterInt32
  /-- A fresh typed buffer initialized at each index. -/
  | build (constructor : String)
  deriving Repr, BEq

/-- Number of value arguments in the corresponding Lean combinator. -/
def Kernel.arity : Kernel → Nat
  | .range | .whileResult | .byteExits | .float64Rows => 5
  | .boundedWhile => 4
  | .scatterInt32 => 9
  | .build _ => 2

private abbrev Substitution := List (String × Expression)

private def project (whole index : Expression) : Expression :=
  match whole, index with
  | .asConst (.array values), .literal (.number i) => values[i]?.getD (.element whole index)
  | _, _ => .element whole index

private def field (whole : Expression) (name : String) : Expression :=
  match whole with
  | .object properties =>
    ((properties.filterMap fun
      | .mk _ key value => if key == name then some value else none
      | _ => none).getLast?).getD (.member whole name)
  | _ => .member whole name

/-- Substitute scalar locals for the components of a callback argument. Only inline expressions
in the first-order numeric fragment. -/
private def replace (env : Substitution) : Expression → Option Expression
  | .identifier name => some ((env.lookup name).getD (.identifier name))
  | e@(.literal _) | e@(.numeral ..) | e@(.symbol _) => some e
  | .element a i => project <$> replace env a <*> replace env i
  | .elementNonNull a i => .elementNonNull <$> replace env a <*> replace env i
  | .member a name => (field · name) <$> replace env a
  | .binary op a b => .binary op <$> replace env a <*> replace env b
  | .unary op a => .unary op <$> replace env a
  | .not a => .not <$> replace env a
  | .asConst a => .asConst <$> replace env a
  | .parenthesized a => .parenthesized <$> replace env a
  | .conditional c a b => .conditional <$> replace env c <*> replace env a <*> replace env b
  | .call f xs => .call <$> replace env f <*> xs.attach.mapM (fun ⟨e, h⟩ ↦
    have := List.sizeOf_lt_of_mem h
    replace env e)
  | .array xs => .array <$> xs.attach.mapM (fun ⟨e, h⟩ ↦
    have := List.sizeOf_lt_of_mem h
    replace env e)
  | .object ps => .object <$> ps.attach.mapM fun ⟨p, h⟩ ↦
    have := List.sizeOf_lt_of_mem h
    match p with
    | .mk doc name e => .mk doc name <$> replace env e
    | _ => none
  | _ => none

termination_by e => sizeOf e
decreasing_by
  all_goals simp_all <;> omega

private def bindArgument (value : Expression) : Binding → Option Substitution
  | .identifier name => some [(name, value)]
  | .array bindings => do
    return (← bindings.attach.mapIdxM fun i ⟨b, h⟩ ↦
      have := List.sizeOf_lt_of_mem h
      bindArgument (project value (.literal (.number i))) b).flatten
  | .object bindings => do
    return (← bindings.attach.mapM fun ⟨(key, b), h⟩ ↦
      have := List.sizeOf_lt_of_mem h
      bindArgument (field value key) b).flatten
  | .rest _ => none

termination_by b => sizeOf b
decreasing_by
  all_goals simp_all <;> omega

private def inlineStatements (env : Substitution) (finish : Expression → Option (List Statement)) :
    List Statement → Option (List Statement)
  | [.return value] => replace env value >>= finish
  | .constant doc false name type value :: rest => do
    return .constant doc false name type (← replace env value) ::
      (← inlineStatements (env.filter (·.1 != name)) finish rest)
  | [.ifElse test yes no] => do
    return [.ifElse (← replace env test) (← inlineStatements env finish yes)
      (← inlineStatements env finish no)]
  | _ => none

/-- Lift a branch on an immutable per-row flag across a pass over a private buffer. The
prefix stays inside the selected cell loop, preserving the order and number of its evaluations.
The depth bound limits code growth for an arbitrary user-supplied row descriptor. -/
private def rowLoops (cell : List Statement → Statement) (stable : Expression → Bool) :
    Nat → List Statement → List Statement
  | 0, body => [cell body]
  | fuel + 1, body => Id.run do
    let front := body.dropLast
    let choice := match body.getLast? with
      | some (.ifElse test yes no) => some (test, yes, no)
      | some (.assignIndex a i (.conditional test yes no)) =>
        some (test, [.assignIndex a i yes], [.assignIndex a i no])
      | _ => none
    let some (test, yes, no) := choice | return [cell body]
    if !stable test then return [cell body]
    -- A same-named binding in the prefix would shadow the per-row local.
    if let .identifier name := test then
      if front.any (fun st ↦ st.declaredName? == some name) then return [cell body]
    return [.ifElse test (rowLoops cell stable fuel (front ++ yes))
      (rowLoops cell stable fuel (front ++ no))]

private def applyStep (f : Expression) (args : List Expression)
    (finish : Expression → Option (List Statement)) : Option (List Statement) := do
  let .arrow [] params _ _ body := f | match f with
    | .identifier _ | .symbol _ => finish (.call f args)
    | _ => none
  guard (params.length == args.length)
  let env := (← (params.zip args).mapM fun (.mk binding _, value) ↦ bindArgument value binding).flatten
  match body with
  | .expression value => replace env value >>= finish
  | .block stmts => inlineStatements env finish stmts

/-- A state layout has one local per leaf and remembers how to return the final product. -/
private inductive LayoutTree where
  | scalar (name : String)
  | tuple (trees : List LayoutTree)
  | record (fields : List (String × LayoutTree))

private def layout (stem : String) : Expression → LayoutTree
  | .asConst (.array xs) =>
    .tuple (xs.attach.mapIdx fun i ⟨e, h⟩ ↦
      have := List.sizeOf_lt_of_mem h
      layout (stem ++ "_" ++ toString i) e)
  | .object ps =>
    .record (ps.attach.zipIdx.filterMap fun (⟨p, h⟩, i) ↦
      have := List.sizeOf_lt_of_mem h
      match p with
      | .mk _ key v => some (key, layout (stem ++ "_" ++ toString i) v)
      | _ => none)
  | _ => .scalar stem

termination_by e => sizeOf e
decreasing_by
  all_goals simp_all <;> omega

private def LayoutTree.value : LayoutTree → Expression
  | .scalar name => .identifier name
  | .tuple xs => .asConst (.array (xs.attach.map fun ⟨x, h⟩ ↦
    have := List.sizeOf_lt_of_mem h
    x.value))
  | .record fs => .object (fs.attach.map fun ⟨(key, t), h⟩ ↦
    have := List.sizeOf_lt_of_mem h
    .mk none key t.value)

termination_by t => sizeOf t
decreasing_by
  all_goals simp_all <;> omega

private def leaves (tree : LayoutTree) (value : Expression) : Option (List (String × Expression)) :=
  match tree, value with
  | .scalar name, v => some [(name, v)]
  | .tuple xs, .asConst (.array vs) => do
    guard (xs.length == vs.length)
    return (← xs.attach.zipIdx.mapM fun (⟨x, h⟩, i) ↦ do
      have := List.sizeOf_lt_of_mem h
      leaves x (← vs[i]?)).flatten
  | .record fs, .object ps => do
    guard (fs.length == ps.length)
    return (← fs.attach.zipIdx.mapM fun (⟨(name, child), h⟩, i) ↦ do
      have := List.sizeOf_lt_of_mem h
      let .mk _ key v ← ps[i]? | none
      guard (key == name)
      leaves child v).flatten
  | _, _ => none
termination_by sizeOf tree
decreasing_by
  all_goals simp_all <;> omega

/-- Evaluate all the next-state components against the old state, then commit them together. -/
private def updateState (tree : LayoutTree) : Expression → Option (List Statement)
  | .conditional test yes no => do
    return [.ifElse test (← updateState tree yes) (← updateState tree no)]
  | value => do
    let vs ← leaves tree value
    let temps := vs.map fun (name, e) ↦ Statement.constant none false (name ++ "$next") none e
    let writes := vs.map fun (name, _) ↦ Statement.assign name (.identifier (name ++ "$next"))
    return temps ++ writes

private def freshPrefix (source : String) (index : Nat) : Nat → Option String
  | 0 => none
  | fuel + 1 =>
    let prefixName := "$k" ++ toString index ++ "_"
    if source.contains prefixName then freshPrefix source (index + 1) fuel else some prefixName

/-- A finish callback can declare names used earlier by its caller. Keep those bindings in
their original lexical scope, so a callback-local declaration cannot shadow the loop inputs. -/
private def observe (result : List Statement) : List Statement :=
  match result with
  | [.return _] => result
  | _ => [.scope result]

/-- Instantiate one loop as a block. All step results are evaluated before any state local is
overwritten, so a product update can exchange fields or read a field written by another lane. -/
def Kernel.block? (kernel : Kernel) (args : List Expression) : Option (List Statement) := do
  -- A fresh prefix across the arguments includes free identifiers, callback binders and symbols.
  let source := String.join (args.map Expression.print)
  let prefixName ← freshPrefix source 0 (source.length + 1)
  let localName := fun (suffix : String) ↦ prefixName ++ suffix
  let ref := fun key ↦ Expression.identifier (localName key)
  let num := fun n ↦ Expression.literal (.number n)
  let c := fun key ↦ Statement.constant none false (localName key) none
  let one := num 1
  let fuelTest := fun condition ↦
    let available := Expression.binary .lessThan (num 0) (ref "fuel")
    match condition with
    | .literal (.boolean true) => available
    | _ => .binary .and available condition
  match kernel, args with
  | .float64Rows, [length, rows, initial, prepare, step] =>
    let lane := ref "i"
    let destination := ref "out"
    let cells := fun body ↦ Statement.forRange (localName "i") (num 0) (ref "n") one body
    let store := fun value ↦ Statement.assignIndex destination lane value
    let previous := Expression.binary .coalesce (.element destination lane) (num 0)
    let runRow ← applyStep prepare [ref "row"] fun value ↦ do
      let tree := layout (localName "arg") value
      let components ← leaves tree value
      let bindings := components.map fun (name, e) ↦ Statement.constant none false name none e
      let update ← applyStep step [tree.value, previous, lane] fun v ↦ some [store v]
      -- A staged row local has one value for the whole pass. Reading that local before the
      -- loop cannot add a call or change the behavior of a getter, even for an empty buffer.
      let rowLocal := fun (test : Expression) ↦ match test with
        | .identifier name => components.any (·.1 == name)
        | _ => false
      return bindings ++ rowLoops cells rowLocal 4 update
    return [c "n" length, c "rows" rows, c "initial" initial,
      c "out" (.construct (.symbol (.global "Float64Array")) [ref "n"]),
      cells [store (ref "initial")], .forRange (localName "row") (num 0) (ref "rows") one runRow,
      .return destination]
  | .byteExits, [bytes, initial, exitByte, advance, finish] =>
    let tree := layout (localName "s") initial
    let init ← leaves tree initial
    let [.return byte] ← applyStep exitByte [tree.value] (fun v ↦ some [.return v]) | none
    let body ← applyStep advance [tree.value, ref "found"] (updateState tree)
    let result ← applyStep finish [tree.value] fun v ↦ some [.return v]
    let search := c "found" (.call (.member (ref "bytes") "indexOf") [byte, ref "cursor"])
    let step := .ifElse (.binary .lessThan (ref "found") (num 0)) (observe result)
      ([.scope body, .assign (localName "cursor") (.binary .add (ref "found") one)])
    return [c "bytes" bytes, c "end" (.member (ref "bytes") "length"),
      .mutable (localName "cursor") (num 0)] ++ init.map (fun (name, v) ↦ .mutable name v) ++
      [.whileLoop (.binary .lessThan (ref "cursor") (ref "end")) [search, step]] ++ observe result
  | .scatterInt32, [size, groups, budget, initial, start, active, address, update, finish] =>
    let tree := layout (localName "s") initial
    let initializers ← leaves tree initial
    let startBody ← applyStep start [tree.value, ref "i"] (updateState tree)
    let [.return condition] ← applyStep active [tree.value] (fun v ↦ some [.return v]) | none
    let index ← applyStep address [tree.value] fun v ↦ some [.assign (localName "addr") v]
    let writes ← applyStep update [tree.value, ref "old"] fun result ↦ do
      let (before, word, state) ← match result, tree with
        | .asConst (.array [word, state]), _ => some ([], word, state)
        | .call .., .scalar _ => some ([c "change" result],
            .element (ref "change") (num 0), .element (ref "change") one)
        | _, _ => none
      return before ++ [c "word" word] ++ (← updateState tree state) ++
        [.assignIndex (ref "out") (ref "addr") (ref "word")]
    let result ← applyStep finish [tree.value, ref "out"] fun v ↦ some [.return v]
    let setup := match index with
      | [.assign _ v] => [c "addr" v]
      | _ => [.mutable (localName "addr") (num 0), .scope index]
    let inner := [.assign (localName "fuel") (.binary .subtract (ref "fuel") one)] ++ setup ++
      [c "old" (.binary .coalesce (.element (ref "out") (ref "addr")) (num 0))] ++ writes
    let outer := [.scope startBody, .mutable (localName "fuel") (ref "budget"),
      .whileLoop (fuelTest condition) inner]
    return [c "out" (.construct (.symbol (.global "Int32Array")) [size]),
      c "groups" groups, c "budget" budget] ++
      initializers.map (fun (name, v) ↦ .mutable name v) ++
      [.forRange (localName "i") (num 0) (ref "groups") one outer] ++ observe result
  | .build constructor, [size, element] =>
    let index := ref "i"
    let body ← applyStep element [index] fun v ↦ some [.assignIndex (ref "out") index v]
    return [c "n" size, c "out" (.construct (.symbol (.global constructor)) [ref "n"]),
      .forRange (localName "i") (num 0) (ref "n") one body, .return (ref "out")]
  | .range, [_, stop, _, initial, f]
  | .boundedWhile, [stop, initial, _, f]
  | .whileResult, [stop, initial, _, f, _] =>
    let tree := layout (localName "s") initial
    let initializers ← leaves tree initial
    let decls := initializers.map fun (name, value) ↦ Statement.mutable name value
    let store := updateState tree
    match kernel, args with
    | .range, [start, _, stride, _, _] =>
      let body ← applyStep f [tree.value, ref "i"] store
      let bound := match stride with
        | .literal (.number (_ + 1)) => ref "stop"
        | _ => .conditional (.binary .lessThan (num 0) (ref "stride")) (ref "stop") (num 0)
      return [c "start" start, c "stop" stop, c "stride" stride] ++ decls ++
        [.forRange (localName "i") (ref "start") bound (ref "stride") body, .return tree.value]
    | .boundedWhile, [_, _, test, _] | .whileResult, [_, _, test, _, _] =>
      let [.return condition] ← applyStep test [tree.value] fun v ↦ some [.return v] | none
      let body ← applyStep f [tree.value] store
      let result ← match kernel, args with
        | .whileResult, [_, _, _, _, finish] =>
          applyStep finish [tree.value] fun v ↦ some [.return v]
        | _, _ => some [.return tree.value]
      return [.mutable (localName "fuel") stop] ++ decls ++
        [.whileLoop (fuelTest condition)
          (.assign (localName "fuel") (.binary .subtract (ref "fuel") one) :: body)] ++ observe result
    | _, _ => none
  | _, _ => none

end Translator.TypeScript
