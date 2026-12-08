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
def KernelScope.name (s : KernelScope) (key : String) : String := s.prefixName ++ key

/-- Refer to a kernel-scoped local variable. -/
def KernelScope.ref (s : KernelScope) (key : String) : Expression := .identifier (s.name key)

/-- Declare an immutable kernel-scoped constant. -/
def KernelScope.bind (s : KernelScope) (key : String) (v : Expression) : Statement :=
  .constant none false (s.name key) none v

/-- Numeric literal helper. -/
def nat (v : Nat) : Expression := .literal (.number v)

/-- Method call helper. -/
def method (obj : Expression) (key : String) (args : List Expression) : Expression :=
  .call (.member obj key) args

/-- Call a method on {lit}`globalThis.Math`. -/
def math (key : String) (args : List Expression) : Expression :=
  method (.symbol (.global "Math")) key args

/-- Construct a fresh typed array from a global constructor name and length. -/
def allocate (key : String) (length : Expression) : Expression :=
  .construct (.symbol (.global key)) [length]

/-- Read an indexed element defaulting missing entries to zero, avoiding non-null assertions under
{lit}`noUncheckedIndexedAccess`. -/
def atZero (array index : Expression) : Expression :=
  .binary .coalesce (.element array index) (nat 0)

/-- Find a fresh {lit}`$k<n>_` prefix absent from the rendered arguments. -/
def freshPrefix (source : String) (index : Nat) : Nat → Option String
  | 0 => none
  | fuel + 1 =>
    let prefixName := "$k" ++ toString index ++ "_"
    if source.contains prefixName then freshPrefix source (index + 1) fuel else some prefixName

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

/-- Substitute scalar locals for the components of a callback argument in the first-order fragment. -/
def replace (env : Substitution) : Expression → Option Expression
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
  | .construct f xs => .construct <$> replace env f <*> xs.attach.mapM (fun ⟨e, h⟩ ↦
    have := List.sizeOf_lt_of_mem h
    replace env e)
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

private abbrev InlineM := StateT Nat Option

private def temporary (stem : String) : InlineM String := do
  let i ← get
  set (i + 1)
  return stem ++ toString i

/-- Copy a block emitted by a nested fold, alpha-renaming all bindings before inserting the
continuation. A return inside a loop body is refused because it would exit the enclosing fold. -/
private def copyLoop (stem : String) (fuel : Nat) (env : Substitution)
    (finish : Option (Expression → Option (List Statement))) (stmts : List Statement) :
    InlineM (List Statement) := do
  let n + 1 := fuel | failure
  let copy := copyLoop stem n
  match stmts with
  | [] => if finish.isSome then failure else pure []
  | [.return v] =>
    let some k := finish | failure
    liftM (replace env v >>= k)
  | .constant doc false name ty v :: rest =>
    let fresh ← temporary stem
    let some v := replace env v | failure
    return .constant doc false fresh ty v :: (← copy ((name, .identifier fresh) :: env) finish rest)
  | .mutable name v ty :: rest =>
    let fresh ← temporary stem
    let some v := replace env v | failure
    return .mutable fresh v ty :: (← copy ((name, .identifier fresh) :: env) finish rest)
  | .assign name v :: rest =>
    let some (.identifier name) := env.lookup name | failure
    let some v := replace env v | failure
    return .assign name v :: (← copy env finish rest)
  | .assignIndex a i v :: rest =>
    let some a := replace env a | failure
    let some i := replace env i | failure
    let some v := replace env v | failure
    return .assignIndex a i v :: (← copy env finish rest)
  | .forRange key start stop stride body :: rest =>
    let name ← temporary stem
    let some start := replace env start | failure
    let some stop := replace env stop | failure
    let some stride := replace env stride | failure
    let body ← copy ((key, .identifier name) :: env) none body
    return .forRange name start stop stride body :: (← copy env finish rest)
  | .whileLoop test body :: rest =>
    let some test := replace env test | failure
    return .whileLoop test (← copy env none body) :: (← copy env finish rest)
  | .ifElse test yes no :: rest =>
    let some test := replace env test | failure
    if rest.isEmpty then return [.ifElse test (← copy env finish yes) (← copy env finish no)]
    return .ifElse test (← copy env none yes) (← copy env none no) :: (← copy env finish rest)
  | .scope body :: rest =>
    if rest.isEmpty then return [.scope (← copy env finish body)]
    return .scope (← copy env none body) :: (← copy env finish rest)
  | .expression doc e :: rest =>
    let some e := replace env e | failure
    return .expression doc e :: (← copy env finish rest)
  | .throwError e :: _ =>
    let some e := replace env e | failure
    return [.throwError e]
  | _ => failure

private def bindValues (stem : String)
    (lower : (Expression → Option (List Statement)) → Expression → Option (List Statement))
    (finish : List Expression → Option (List Statement)) :
    Nat → List Expression → List Expression → Option (List Statement)
  | _, [], rev => finish rev.reverse
  | i, e :: es, rev => lower (fun value ↦ do
    let name := stem ++ toString i
    let rest ← bindValues stem lower finish (i + 1) es (.identifier name :: rev)
    return [.scope (.constant none false name none value :: rest)]) e

private def inlineValueAux (fuel : Nat) (env : Substitution)
    (finish : Expression → Option (List Statement)) (value : Expression) :
    Option (List Statement) := do
  if let some e := replace env value then return ← finish e
  let n + 1 := fuel | none
  let lower := inlineValueAux n env
  let used := String.join ((value :: env.map Prod.snd).map Expression.print)
  let observed := match value with
    | .call (.parenthesized (.arrow [] [] .inline none (.block inner))) [] =>
      match inner.getLast? with
      | some (.return e) => e
      | _ => .identifier "$placeholder"
    | _ => .identifier "$placeholder"
  let names := used ++ String.join (((finish observed).getD []).map Statement.print)
  let stem ← freshPrefix names 0 (names.length + 1)
  match value with
  | .call (.parenthesized (.arrow [] [] .inline none (.block inner))) [] =>
    return [.scope (← (copyLoop (stem ++ "nested") (used.length + 1) env (some finish) inner).run' 0)]
  | .conditional test yes no =>
    lower (fun c ↦ do return [.ifElse c (← lower finish yes) (← lower finish no)]) test
  | .binary op left right =>
    lower (fun a ↦ do
      let name := stem ++ "left"
      let x := Expression.identifier name
      let evaluate ← match op with
        | .and => do pure [.ifElse x (← lower finish right) (← finish x)]
        | .or => do pure [.ifElse x (← finish x) (← lower finish right)]
        | .coalesce => do
          let missing := Expression.binary .strictEquals
            (.binary .coalesce x (.literal .undefined)) (.literal .undefined)
          pure [.ifElse missing (← lower finish right) (← finish x)]
        | _ => lower (fun b ↦ finish (.binary op x b)) right
      return [.scope (.constant none false name none a :: evaluate)]) left
  | .asConst (.array xs) =>
    bindValues (stem ++ "item") lower (fun vs ↦ finish (.asConst (.array vs))) 0 xs []
  | .array xs =>
    bindValues (stem ++ "item") lower (fun vs ↦ finish (.array vs)) 0 xs []
  | .object fields =>
    let props ← fields.mapM fun
      | .mk doc key v => some ((doc,key),v)
      | _ => none
    bindValues (stem ++ "field") lower (fun vs ↦
      finish (.object ((props.zip vs).map fun (((doc,key),_),v) ↦ .mk doc key v))) 0
      (props.map Prod.snd) []
  | .element a i | .elementNonNull a i =>
    bindValues (stem ++ "index") lower (fun
      | [base, offset] => match value with
        | .elementNonNull .. => finish (.elementNonNull base offset)
        | _ => finish (project base offset)
      | _ => none) 0 [a, i] []
  | .call (.member receiver key) args =>
    bindValues (stem ++ "arg") lower (fun
      | obj :: vs => finish (.call (.member obj key) vs)
      | _ => none) 0 (receiver :: args) []
  | .call callee args | .construct callee args =>
    bindValues (stem ++ "arg") lower (fun
      | f :: vs => match value with
        | .construct .. => finish (.construct f vs)
        | _ => finish (.call f vs)
      | _ => none) 0 (callee :: args) []
  | .not a => lower (fun x ↦ finish (.not x)) a
  | .unary op a => lower (fun x ↦ finish (.unary op x)) a
  | .parenthesized a => lower (fun x ↦ finish (.parenthesized x)) a
  | .member a key => lower (fun x ↦ finish (field x key)) a
  | _ => none

private def inlineValue (env : Substitution) (finish : Expression → Option (List Statement))
    (value : Expression) : Option (List Statement) :=
  match replace env value with
  | some e => finish e
  | none => inlineValueAux (value.print.length + 1) env finish value

private def inlineStatements (env : Substitution) (finish : Expression → Option (List Statement)) :
    List Statement → Option (List Statement)
  | [.return value] => inlineValue env finish value
  | .constant doc false name type value :: rest =>
    inlineValue env (fun v ↦ do
      return .constant doc false name type v ::
        (← inlineStatements (env.filter (·.1 != name)) finish rest)) value
  | [.ifElse test yes no] =>
    inlineValue env (fun c ↦ do
      return [.ifElse c (← inlineStatements env finish yes) (← inlineStatements env finish no)]) test
  | _ => none

/-- Lift a branch on an immutable per-row flag across a pass over a private buffer. -/
def rowLoops (cell : List Statement → Statement) (stable : Expression → Bool) :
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
    if let .identifier name := test then
      if front.any (fun st ↦ st.declaredName? == some name) then return [cell body]
    return [.ifElse test (rowLoops cell stable fuel (front ++ yes))
      (rowLoops cell stable fuel (front ++ no))]

/-- Inline a callback expression into statements via continuation passing. -/
def applyStep (f : Expression) (args : List Expression)
    (finish : Expression → Option (List Statement)) : Option (List Statement) := do
  let .arrow [] params _ _ body := f | match f with
    | .identifier _ | .symbol _ => finish (.call f args)
    | _ => none
  guard (params.length == args.length)
  let env := (← (params.zip args).mapM fun (.mk binding _, value) ↦ bindArgument value binding).flatten
  match body with
  | .expression value => inlineValue env finish value
  | .block stmts => inlineStatements env finish stmts

/-- Split conditional expressions into statement branches before destructuring tuples so neither
branch allocates an intermediate array literal in hot loops. -/
def branchValue (finish : Expression → Option (List Statement)) :
    Expression → Option (List Statement)
  | .conditional test yes no => do
    return [.ifElse test (← branchValue finish yes) (← branchValue finish no)]
  | .parenthesized inner => branchValue finish inner
  | value => finish value

/-- Scalarized layout of a tuple or record loop accumulator. -/
inductive LayoutTree where
  /-- One scalar mutable local. -/
  | scalar (name : String)
  /-- Positional product layout. -/
  | tuple (trees : List LayoutTree)
  /-- Named record layout. -/
  | record (fields : List (String × LayoutTree))

/-- Derive a scalarized layout tree from an initial expression. -/
def layout (stem : String) : Expression → LayoutTree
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

/-- Reconstruct the expression view of a scalarized state layout. -/
def LayoutTree.value : LayoutTree → Expression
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

/-- Match a next-state expression against a layout tree to obtain leaf assignments. -/
def leaves (tree : LayoutTree) (value : Expression) : Option (List (String × Expression)) :=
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

/-- Evaluate all next-state components against the previous state, then commit them together. -/
def updateState (tree : LayoutTree) : Expression → Option (List Statement) :=
  branchValue fun value ↦ do
    let vs ← leaves tree value
    let temps := vs.map fun (name, e) ↦ Statement.constant none false (name ++ "$next") none e
    let writes := vs.map fun (name, _) ↦ Statement.assign name (.identifier (name ++ "$next"))
    return temps ++ writes

/-- Keep callback-local declarations in a nested lexical block so they cannot shadow loop inputs. -/
def observe (result : List Statement) : List Statement :=
  match result with
  | [.return _] => result
  | _ => [.scope result]

mutual

/-- Tells whether an expression mentions an identifier with the given name. -/
def expressionUses (target : String) : Expression → Bool
  | .identifier name => name == target
  | .symbol _ | .literal _ | .numeral .. => false
  | .member whole _ | .not whole | .unary _ whole | .parenthesized whole | .asConst whole
  | .instantiation whole _ => expressionUses target whole
  | .element a i | .elementNonNull a i | .binary _ a i =>
    expressionUses target a || expressionUses target i
  | .conditional c a b =>
    expressionUses target c || expressionUses target a || expressionUses target b
  | .call f xs | .construct f xs =>
    expressionUses target f || xs.any (expressionUses target)
  | .array xs => xs.any (expressionUses target)
  | .object ps => ps.any (propertyUses target)
  | .arrow _ _ _ _ body => bodyUses target body

/-- Tells whether an object property mentions an identifier with the given name. -/
def propertyUses (target : String) : Property → Bool
  | .mk _ _ value | .spread value => expressionUses target value
  | .computed key value => expressionUses target key || expressionUses target value

/-- Tells whether a function body mentions an identifier with the given name. -/
def bodyUses (target : String) : Body → Bool
  | .expression e => expressionUses target e
  | .block ss => ss.any (statementUses target)

/-- Tells whether a statement reads an identifier with the given name. -/
def statementUses (target : String) : Statement → Bool
  | .constant _ _ _ _ v | .mutable _ v _ | .assign _ v | .throwError v
  | .expression _ v | .returnIf v | .«return» v => expressionUses target v
  | .assignIndex a i v =>
    expressionUses target a || expressionUses target i || expressionUses target v
  | .forRange _ start stop stride body =>
    expressionUses target start || expressionUses target stop ||
      expressionUses target stride || body.any (statementUses target)
  | .scope body => body.any (statementUses target)
  | .whileLoop c body => expressionUses target c || body.any (statementUses target)
  | .returnWhen c v => expressionUses target c || expressionUses target v
  | .ifElse c t f =>
    expressionUses target c || t.any (statementUses target) || f.any (statementUses target)
  | .function _ _ _ _ _ _ _ _ body => body.any (statementUses target)
  | .typeAlias .. | .interface .. | .exportAs .. | .exportNamespace .. => false

end

/-- Tells whether any statement in the list reads an identifier with the given name. -/
def statementsUse (target : String) (statements : List Statement) : Bool :=
  statements.any (statementUses target)

end Translator.TypeScript
