/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import TypeScript.Print

/-! # Expression inlining, nested loop copying, and scalarized state layouts -/

public section

namespace Translator.TypeScript

/-- Substitution of scalar expressions for callback parameter names. -/
abbrev Substitution := List (String × Expression)

/-- Names and first-order expression builders scoped to one lowered kernel block. -/
structure KernelScope where
  /-- Unique lexical prefix disjoint from surrounding identifiers. -/
  prefixName : String

/-- Qualify a local variable suffix within this kernel block. -/
def KernelScope.name (s : KernelScope) (k : String) : String := s.prefixName ++ k
/-- Refer to a kernel-scoped local variable. -/
def KernelScope.ref (s : KernelScope) (k : String) : Expression := .identifier (s.name k)
/-- Declare an immutable kernel-scoped constant. -/
def KernelScope.bind (s : KernelScope) (k : String) (v : Expression) : Statement :=
  .constant none false (s.name k) none v
/-- Bind non-atomic expressions once while reusing literals and identifiers directly. -/
def KernelScope.atom (s : KernelScope) (k : String) : Expression → List Statement × Expression
  | e@(.literal _) | e@(.identifier _) => ([], e) | e => ([s.bind k e], s.ref k)
/-- Numeric literal helper. -/
def nat (v : Nat) : Expression := .literal (.number v)
/-- Method call helper. -/
def method (obj : Expression) (k : String) (args : List Expression) : Expression :=
  .call (.member obj k) args
/-- Call a method on {lit}`Math`. -/
def math (k : String) (args : List Expression) : Expression :=
  method (.symbol (.global "Math")) k args
/-- Construct a fresh typed array from a global constructor name and length. -/
def allocate (k : String) (n : Expression) : Expression := .construct (.symbol (.global k)) [n]
/-- Read an indexed element defaulting missing entries to zero. -/
def atZero (a i : Expression) : Expression := .binary .coalesce (.element a i) (nat 0)
/-- Wrap statements in a lexical block only when they introduce a declaration. -/
def wrapBlock (ss : List Statement) : List Statement :=
  if ss.any (·.declaredName?.isSome) then [.scope ss] else ss
/-- Find a fresh {lit}`$k<n>_` prefix absent from the rendered arguments. -/
def freshPrefix (source : String) (i : Nat) : Nat → Option String
  | 0 => none
  | fuel + 1 =>
    let p := "$k" ++ toString i ++ "_"
    if source.contains p then freshPrefix source (i + 1) fuel else some p

private def project : Expression → Expression → Expression
  | w@(.asConst (.array xs)), i@(.literal (.number k)) => xs[k]?.getD (.element w i)
  | w, i => .element w i
private def field (w : Expression) (k : String) : Expression := match w with
  | .object ps =>
    ((ps.filterMap fun | .mk _ n v => if n == k then some v else none | _ => none).getLast?).getD
      (.member w k)
  | _ => .member w k

/-- Substitute scalar locals for callback parameters in the first-order fragment. -/
def replace (env : Substitution) : Expression → Option Expression
  | .identifier n => some ((env.lookup n).getD (.identifier n))
  | e@(.literal _) | e@(.numeral ..) | e@(.symbol _) => some e
  | .element a i => project <$> replace env a <*> replace env i
  | .member a k => (field · k) <$> replace env a
  | .binary op a b => .binary op <$> replace env a <*> replace env b
  | .unary op a => .unary op <$> replace env a | .not a => .not <$> replace env a
  | .asConst a => .asConst <$> replace env a | .parenthesized a => .parenthesized <$> replace env a
  | .conditional c a b => .conditional <$> replace env c <*> replace env a <*> replace env b
  | .construct f xs => .construct <$> replace env f <*> xs.attach.mapM fun ⟨e, h⟩ ↦
      have := List.sizeOf_lt_of_mem h; replace env e
  | .call f xs => .call <$> replace env f <*> xs.attach.mapM fun ⟨e, h⟩ ↦
      have := List.sizeOf_lt_of_mem h; replace env e
  | .array xs => .array <$> xs.attach.mapM fun ⟨e, h⟩ ↦
      have := List.sizeOf_lt_of_mem h; replace env e
  | .object ps => .object <$> ps.attach.mapM fun ⟨p, h⟩ ↦
      have := List.sizeOf_lt_of_mem h
      match p with | .mk d n e => .mk d n <$> replace env e | _ => none
  | _ => none
termination_by e => sizeOf e
decreasing_by all_goals simp_all <;> omega
private def bindArgument (v : Expression) : Binding → Option Substitution
  | .identifier n => some [(n, v)]
  | .array bs => (·.flatten) <$> bs.attach.mapIdxM fun i ⟨b, h⟩ ↦
      have := List.sizeOf_lt_of_mem h; bindArgument (project v (nat i)) b
  | .object bs => (·.flatten) <$> bs.attach.mapM fun ⟨(k, b), h⟩ ↦
      have := List.sizeOf_lt_of_mem h; bindArgument (field v k) b
  | .rest _ => none
termination_by b => sizeOf b
decreasing_by all_goals simp_all <;> omega
private abbrev InlineM := StateT Nat Option
private def temporary (stem : String) : InlineM String := do
  let i ← get; set (i + 1); return stem ++ toString i
private def copyLoop (stem : String) (fuel : Nat) (env : Substitution)
    (fin : Option (Expression → Option (List Statement))) (stmts : List Statement) :
    InlineM (List Statement) := do
  let n + 1 := fuel | failure
  let (copy, sub) := (copyLoop stem n, fun e ↦ liftM (replace env e))
  match stmts with
  | [] => if fin.isSome then failure else pure []
  | [.return v] =>
    let some k := fin | failure
    liftM (replace env v >>= k)
  | .constant d false n ty v :: rest =>
    let f ← temporary stem
    return .constant d false f ty (← sub v) :: (← copy ((n, .identifier f) :: env) fin rest)
  | .mutable n v ty :: rest =>
    let f ← temporary stem
    return .mutable f (← sub v) ty :: (← copy ((n, .identifier f) :: env) fin rest)
  | .assign n v :: rest =>
    let some (.identifier n) := env.lookup n | failure
    return .assign n (← sub v) :: (← copy env fin rest)
  | .assignIndex a i v :: rest =>
    return .assignIndex (← sub a) (← sub i) (← sub v) :: (← copy env fin rest)
  | .forRange k a b c body :: rest =>
    let f ← temporary stem; let body ← copy ((k, .identifier f) :: env) none body
    return .forRange f (← sub a) (← sub b) (← sub c) body :: (← copy env fin rest)
  | .whileLoop t body :: rest =>
    return .whileLoop (← sub t) (← copy env none body) :: (← copy env fin rest)
  | .ifElse t y n :: rest =>
    let t ← sub t
    if rest.isEmpty then return [.ifElse t (← copy env fin y) (← copy env fin n)]
    return .ifElse t (← copy env none y) (← copy env none n) :: (← copy env fin rest)
  | .scope body :: rest =>
    if rest.isEmpty then return [.scope (← copy env fin body)]
    return .scope (← copy env none body) :: (← copy env fin rest)
  | .expression d e :: rest => return .expression d (← sub e) :: (← copy env fin rest)
  | .throwError e :: _ => return [.throwError (← sub e)] | _ => failure
private def bindValues (stem : String)
    (lower : (Expression → Option (List Statement)) → Expression → Option (List Statement))
    (fin : List Expression → Option (List Statement)) :
    Nat → List Expression → List Expression → Option (List Statement)
  | _, [], rev => fin rev.reverse
  | i, e :: es, rev => lower (fun v ↦ do
    let n := stem ++ toString i
    let rest ← bindValues stem lower fin (i + 1) es (.identifier n :: rev)
    return [.scope (.constant none false n none v :: rest)]) e
private def inlineValueAux (fuel : Nat) (env : Substitution)
    (fin : Expression → Option (List Statement)) (value : Expression) :
    Option (List Statement) := do
  if let some e := replace env value then return ← fin e
  let n + 1 := fuel | none
  let lower := inlineValueAux n env
  let used := String.join ((value :: env.map Prod.snd).map Expression.print)
  let obs := match value with
    | .call (.parenthesized (.arrow [] [] .inline none (.block inner))) [] =>
      match inner.getLast? with | some (.return e) => e | _ => .identifier "$p"
    | _ => .identifier "$p"
  let names := used ++ String.join (((fin obs).getD []).map Statement.print)
  let stem ← freshPrefix names 0 (names.length + 1)
  let seq := fun k es f ↦ bindValues (stem ++ k) lower f 0 es []
  match value with
  | .call (.parenthesized (.arrow [] [] .inline none (.block inner))) [] =>
    return [.scope (← (copyLoop (stem ++ "nested") (used.length + 1) env (some fin) inner).run' 0)]
  | .conditional c y n => lower (fun c ↦ return [.ifElse c (← lower fin y) (← lower fin n)]) c
  | .binary op l r => lower (fun a ↦ do
      let (nm, x) := (stem ++ "left", Expression.identifier (stem ++ "left"))
      let rest ← match op with
        | .and => pure [.ifElse x (← lower fin r) (← fin x)]
        | .or => pure [.ifElse x (← fin x) (← lower fin r)]
        | .coalesce => pure [.ifElse (.binary .strictEquals
            (.binary .coalesce x (.literal .undefined)) (.literal .undefined))
            (← lower fin r) (← fin x)]
        | _ => lower (fun b ↦ fin (.binary op x b)) r
      return [.scope (.constant none false nm none a :: rest)]) l
  | .asConst (.array xs) => seq "item" xs fun vs ↦ fin (.asConst (.array vs))
  | .array xs => seq "item" xs fun vs ↦ fin (.array vs)
  | .object fs =>
    let ps ← fs.mapM fun | .mk d k v => some ((d, k), v) | _ => none
    seq "field" (ps.map Prod.snd) fun vs ↦
      fin (.object ((ps.zip vs).map fun (((d, k), _), v) ↦ .mk d k v))
  | .element a i => seq "index" [a, i] fun | [b, o] => fin (project b o) | _ => none
  | .call (.member r k) args =>
    seq "arg" (r :: args) fun | o :: vs => fin (method o k vs) | _ => none
  | .call f args => seq "arg" (f :: args) fun | f :: vs => fin (.call f vs) | _ => none
  | .construct f args => seq "arg" (f :: args) fun | f :: vs => fin (.construct f vs) | _ => none
  | .not a => lower (fun x ↦ fin (.not x)) a | .unary op a => lower (fun x ↦ fin (.unary op x)) a
  | .parenthesized a => lower (fun x ↦ fin (.parenthesized x)) a
  | .member a k => lower (fun x ↦ fin (field x k)) a | _ => none
private def inlineValue (env : Substitution) (fin : Expression → Option (List Statement))
    (v : Expression) : Option (List Statement) :=
  (replace env v).elim (inlineValueAux (v.print.length + 1) env fin v) fin
private def inlineStatements (env : Substitution) (fin : Expression → Option (List Statement)) :
    List Statement → Option (List Statement)
  | [.return v] => inlineValue env fin v
  | .constant d false n ty v :: rest => inlineValue env (fun v ↦
      (.constant d false n ty v :: ·) <$> inlineStatements (env.filter (·.1 != n)) fin rest) v
  | [.ifElse c y n] => inlineValue env (fun c ↦
      return [.ifElse c (← inlineStatements env fin y) (← inlineStatements env fin n)]) c
  | _ => none
/-- Lift a branch on an immutable per-row flag across a pass over a private buffer. -/
def rowLoops (cell : List Statement → Statement) (stable : Expression → Bool) :
    Nat → List Statement → List Statement
  | 0, body => [cell body]
  | fuel + 1, body => Id.run do
    let front := body.dropLast
    let some (t, y, n) := (match body.getLast? with
      | some (.ifElse t y n) => some (t, y, n)
      | some (.assignIndex a i (.conditional t y n)) =>
        some (t, [.assignIndex a i y], [.assignIndex a i n])
      | _ => none) | return [cell body]
    if !stable t then return [cell body]
    if let .identifier nm := t then
      if front.any (·.declaredName? == some nm) then return [cell body]
    return [.ifElse t (rowLoops cell stable fuel (front ++ y))
      (rowLoops cell stable fuel (front ++ n))]
/-- Inline a callback expression into statements via continuation passing. -/
def applyStep (f : Expression) (args : List Expression)
    (fin : Expression → Option (List Statement)) : Option (List Statement) := do
  let .arrow [] params _ _ body := f | match f with
    | .identifier _ | .symbol _ => fin (.call f args) | _ => none
  guard (params.length == args.length)
  let env := (← (params.zip args).mapM fun (.mk b _, v) ↦ bindArgument v b).flatten
  match body with
  | .expression v => inlineValue env fin v | .block ss => inlineStatements env fin ss
/-- Split conditional expressions into statement branches before destructuring tuples. -/
def branchValue (fin : Expression → Option (List Statement)) : Expression → Option (List Statement)
  | .conditional t y n => return [.ifElse t (← branchValue fin y) (← branchValue fin n)]
  | .parenthesized inner => branchValue fin inner | v => fin v
/-- Scalarized layout of a tuple loop accumulator. -/
inductive LayoutTree where
  /-- One scalar mutable local. -/ | scalar (name : String)
  /-- Positional product layout. -/ | tuple (trees : List LayoutTree)
/-- Derive a scalarized layout tree from an initial expression. -/
def layout (stem : String) : Expression → LayoutTree
  | .asConst (.array xs) => .tuple (xs.attach.mapIdx fun i ⟨e, h⟩ ↦
      have := List.sizeOf_lt_of_mem h; layout (stem ++ "_" ++ toString i) e)
  | _ => .scalar stem
termination_by e => sizeOf e
decreasing_by all_goals simp_all <;> omega
/-- Reconstruct the expression view of a scalarized state layout. -/
def LayoutTree.value : LayoutTree → Expression
  | .scalar n => .identifier n
  | .tuple xs => .asConst (.array (xs.attach.map fun ⟨x, h⟩ ↦
      have := List.sizeOf_lt_of_mem h; x.value))
termination_by t => sizeOf t
decreasing_by all_goals simp_all <;> omega
/-- Match a next-state expression against a layout tree to obtain leaf assignments. -/
def leaves (tree : LayoutTree) (v : Expression) : Option (List (String × Expression)) :=
  match tree, v with
  | .scalar n, v => some [(n, v)]
  | .tuple xs, .asConst (.array vs) => do
    guard (xs.length == vs.length)
    (·.flatten) <$> xs.attach.zipIdx.mapM fun (⟨x, h⟩, i) ↦
      have := List.sizeOf_lt_of_mem h; do leaves x (← vs[i]?)
  | _, _ => none
termination_by sizeOf tree
decreasing_by all_goals simp_all <;> omega
/-- Commit next-state components, eliding self-copies and redundant temporaries when independent. -/
def updateState (tree : LayoutTree) : Expression → Option (List Statement) :=
  branchValue fun v ↦ do
    let vs := (← leaves tree v).filter fun (n, e) ↦ e != .identifier n
    let names := vs.map Prod.fst
    if vs.all fun (n, e) ↦ names.all fun m ↦ m == n || !(e.print.contains m) then
      return vs.map fun (n, e) ↦ .assign n e
    return vs.map (fun (n, e) ↦ .constant none false (n ++ "$next") none e) ++
      vs.map (fun (n, _) ↦ .assign n (.identifier (n ++ "$next")))
/-- Keep callback-local declarations in a nested lexical block so they cannot shadow loop inputs. -/
def observe : List Statement → List Statement | [.return v] => [.return v] | ss => [.scope ss]

end Translator.TypeScript
