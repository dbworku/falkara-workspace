/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import TypeScript.Print
public import TypeScript.Kernel.Signature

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
  /-- Search for any byte active in the current state. -/
  | byteSet
  /-- Append triple records during a byte-set traversal. -/
  | byteRecords
  /-- A binary64 writer scanning input rows. -/
  | denseRows
  /-- A binary64 writer scanning resettable scratch rows. -/
  | scatterRows
  /-- Run a writer on fresh arrays and observe completed writes. -/
  | writtenCells
  /-- Prepare a transducer with a checked word sink. -/
  | recordWriter
  /-- Run a record writer with fresh storage. -/
  | writtenWords
  /-- Groups of bounded read-modify-write steps over an owned signed-word table. -/
  | scatterInt32
  /-- A fresh typed buffer initialized at each index. -/
  | build (constructor : String)
  deriving Repr, BEq

/-- Number of value arguments in the corresponding Lean combinator. -/
def Kernel.arity : Kernel → Nat
  | .range | .whileResult | .byteExits | .float64Rows => 5
  | .denseRows => 5
  | .byteSet => 6
  | .writtenWords => 3
  | .byteRecords | .scatterRows => 7
  | .recordWriter => 8
  | .writtenCells | .boundedWhile => 4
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

private def freshPrefix (source : String) (index : Nat) : Nat → Option String
  | 0 => none
  | fuel + 1 =>
    let prefixName := "$k" ++ toString index ++ "_"
    if source.contains prefixName then freshPrefix source (index + 1) fuel else some prefixName

private abbrev InlineM := StateT Nat Option

private def temporary (stem : String) : InlineM String := do
  let i ← get
  set (i + 1)
  return stem ++ toString i

/-- Copy a block emitted by a nested fold. Rename its bindings before inserting the
continuation, so lexical shadowing cannot capture a free name from either side. A return in
a loop body is refused: it would exit the enclosing fold after the function boundary is gone. -/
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
  | .mutable name v :: rest =>
    let fresh ← temporary stem
    let some v := replace env v | failure
    return .mutable fresh v :: (← copy ((name, .identifier fresh) :: env) finish rest)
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

/-- Materialize strict operands from left to right before evaluating a later nested fold.
The primitive numeric callbacks can therefore observe neither duplicated nor reordered reads. -/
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
  -- The common case avoids rendering a first-order expression to compute the recursion budget.
  match replace env value with
  | some e => finish e
  | none => inlineValueAux (value.print.length + 1) env finish value

private def inlineStatements (env : Substitution) (finish : Expression → Option (List Statement)) :
    List Statement → Option (List Statement)
  | [.return value] => inlineValue env finish value
  | .constant doc false name type value :: rest =>
    inlineValue env (fun v ↦ do
      return .constant doc false name type v :: (← inlineStatements (env.filter (·.1 != name)) finish rest)) value
  | [.ifElse test yes no] =>
    inlineValue env (fun c ↦ do
      return [.ifElse c (← inlineStatements env finish yes) (← inlineStatements env finish no)]) test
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
  | .expression value => inlineValue env finish value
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

/-- A finish callback can declare names used earlier by its caller. Keep those bindings in
their original lexical scope, so a callback-local declaration cannot shadow the loop inputs. -/
private def observe (result : List Statement) : List Statement :=
  match result with
  | [.return _] => result
  | _ => [.scope result]

/-- Names and first-order expressions shared by the loop lowerings. -/
private structure KernelScope where
  prefixName : String

private def KernelScope.name (s : KernelScope) (key : String) := s.prefixName ++ key
private def KernelScope.ref (s : KernelScope) (key : String) := Expression.identifier (s.name key)
private def KernelScope.bind (s : KernelScope) (key : String) (v : Expression) :=
  Statement.constant none false (s.name key) none v

private def nat (v : Nat) := Expression.literal (.number v)
private def method (obj : Expression) (key : String) (args : List Expression) :=
  Expression.call (.member obj key) args
private def math (key : String) (args : List Expression) :=
  method (.symbol (.global "Math")) key args
private def allocate (key : String) (length : Expression) :=
  Expression.construct (.symbol (.global key)) [length]
private def checkedError (message : String) :=
  Statement.throwError (.construct (.symbol (.global "RangeError")) [.literal (.string message)])

private def recordStores (s : KernelScope) (record : Expression) (args : List Expression) :
    Option (List Statement) := applyStep record args fun v ↦ do
  let ref := s.ref
  let (before, a, b, c) := match v with
    | .asConst (.array [a, .asConst (.array [b,c])]) => ([],a,b,c)
    | _ => ([s.bind "record" v], .elementNonNull (ref "record") (nat 0),
        .elementNonNull (.elementNonNull (ref "record") (nat 1)) (nat 0),
        .elementNonNull (.elementNonNull (ref "record") (nat 1)) (nat 1))
  let atWord := fun i ↦ Expression.binary .add (ref "used") (nat i)
  -- Evaluating a later field may fault. Start the three stores only after all fields exist.
  return before ++ [s.bind "firstWord" a, s.bind "secondWord" b, s.bind "thirdWord" c,
    .assignIndex (ref "out") (ref "used") (ref "firstWord"),
    .assignIndex (ref "out") (atWord 1) (ref "secondWord"),
    .assignIndex (ref "out") (atWord 2) (ref "thirdWord"), .assign (s.name "used") (atWord 3)]

/-- A half-open byte interval comparison works across typed views with different element sizes.
Empty views touch no cells, even if their byte offset lies within a larger view. -/
private def overlaps (a b : Expression) : Expression :=
  let size := fun v ↦ Expression.member v "byteLength"
  let start := fun v ↦ Expression.member v "byteOffset"
  let beforeEnd := fun x y ↦ Expression.binary .lessThan (start x) (.binary .add (start y) (size y))
  .binary .and (.binary .strictEquals (.member a "buffer") (.member b "buffer"))
    (.binary .and (size a) (.binary .and (size b) (.binary .and (beforeEnd a b) (beforeEnd b a))))

/-- Distinct shared buffer wrappers can name the same backing store. The intrinsic getter
brand-checks the borrowed writable store across realms before any caller-visible mutation. -/
private def requireOrdinaryStore (view : Expression) : Statement :=
  .expression none (method (.symbol (.global "Reflect")) "get"
    [.member (.symbol (.global "ArrayBuffer")) "prototype", .literal (.string "byteLength"),
      .member view "buffer"])

private inductive ByteObservation where
  | fold (finish : Expression)
  | collect (emit record : Expression)
  | into (decode emit record finish : Expression)

private def byteSetBlock (s : KernelScope) (bytes probe initial exits advance : Expression)
    (output : ByteObservation) : Option (List Statement) := do
  let ref := s.ref
  let c := s.bind
  let tree := layout (s.name "s") initial
  let init ← leaves tree initial
  let inputs := [tree.value, ref "pos", ref "byte"]
  let args := match output with
    | .into .. => [tree.value, ref "pos", ref "event"]
    | _ => inputs
  let step ← applyStep advance args (updateState tree)
  let (setup, publish, finish) ← match output with
    | .fold finish => do
      pure ([], [], observe (← applyStep finish [tree.value] (fun v ↦ some [.return v])))
    | .collect emit record => do
      let writes ← recordStores s record args
      let put ← applyStep emit args (fun v ↦ some [.ifElse v writes []])
      pure ([c "out" (allocate "Uint32Array" (.binary .multiply (ref "end") (nat 3))),
        .mutable (s.name "used") (nat 0)], put,
        [.return (method (ref "out") "subarray" [nat 0,ref "used"])])
    | .into _ emit record finish => do
      let result ← applyStep finish [tree.value] fun value ↦ some [
        .return (.asConst (.array [.binary .divide (ref "used") (nat 3),value]))]
      let reject := fun message ↦ [Statement.ifElse (.binary .strictEquals (ref "report")
        (.literal .undefined)) [checkedError message] [],
        .expression none (.call (ref "report") [.literal (.string message)])] ++ observe result
      let writes ← recordStores s record args
      let capacity := Expression.binary .lessThan (.member (ref "out") "length")
        (.binary .add (ref "used") (nat 3))
      let put ← applyStep emit args (fun ok ↦ some [.ifElse ok
        (.ifElse capacity (reject "record capacity") [] :: writes) []])
      pure ([c "out" (ref "sink"), requireOrdinaryStore (ref "out"), .mutable (s.name "used") (nat 0),
        .ifElse (overlaps (ref "bytes") (ref "out")) (reject "overlapping views") []],
        put, observe result)
  let inc := fun key ↦ Statement.assign (s.name key) (.binary .add (ref key) (nat 1))
  let setPosition := fun v ↦ Statement.assign (s.name "pos") v
  -- The last byte can use a different transition table even when every ordinary byte self-loops.
  let search ← applyStep exits [tree.value] fun set ↦ do
    let stale := Expression.binary .or (.binary .strictEquals (ref "pos") (nat 0))
      (.binary .lessThan (ref "hit") (ref "pos"))
    -- A zero marker forces a new search if an unusually wide view cannot encode this hit.
    let stored := Expression.conditional (.binary .lessEqual (ref "hit") (nat 4294967295))
      (ref "hit") (nat 0)
    let refresh := [c "found" (method (ref "bytes") "indexOf" [ref "key", ref "pos"]),
      .assign (s.name "hit") (.conditional (.binary .lessThan (ref "found") (nat 0))
        (ref "end") (ref "found")), .assignIndex (ref "memo") (ref "key") stored]
    let scan := [c "key" (.elementNonNull (ref "set") (ref "j")),
      .mutable (s.name "hit") (.elementNonNull (ref "memo") (ref "key")),
      .ifElse stale refresh [], .ifElse (.binary .lessThan (ref "hit") (ref "least"))
        [.assign (s.name "least") (ref "hit")] []]
    let available := Expression.binary .lessThan (ref "pos") (ref "limit")
    let byte := Expression.elementNonNull (ref "bytes") (ref "pos")
    let key := fun i ↦ Expression.elementNonNull (ref "set") (nat i)
    let miss := fun (i : Nat) ↦ Expression.binary .strictNotEquals byte (ref ("key" ++ toString i))
    let probeThree := [c "key0" (key 0),c "key1" (key 1),c "key2" (key 2),
      .whileLoop (.binary .and available (.binary .and (miss 0) (.binary .and (miss 1) (miss 2))))
        [inc "pos"]]
    let probeTwo := [c "key0" (key 0), c "key1" (key 1),
      .whileLoop (.binary .and available (.binary .and (miss 0) (miss 1))) [inc "pos"]]
    let probeOne := [c "key0" (key 0), .whileLoop (.binary .and available (miss 0)) [inc "pos"]]
    let sizeIs := fun n ↦ Expression.binary .strictEquals (.member (ref "set") "length") (nat n)
    let probeMany := Statement.whileLoop (.binary .and available
      (.binary .lessThan (method (ref "set") "indexOf" [byte]) (nat 0))) [inc "pos"]
    return [c "set" set, c "limit" (math "min" [ref "last", .binary .add (ref "pos") (ref "probe")]),
      .ifElse (sizeIs 3) probeThree [.ifElse (sizeIs 2) probeTwo
        [.ifElse (sizeIs 1) probeOne [.ifElse (sizeIs 0) [setPosition (ref "last")] [probeMany]]]],
      .ifElse (.binary .and (.binary .strictEquals (ref "pos") (ref "limit"))
        (.binary .lessThan (ref "pos") (ref "last")))
        [.mutable (s.name "least") (ref "last"),
         .forRange (s.name "j") (nat 0) (.member (ref "set") "length") (nat 1) scan,
         setPosition (ref "least")] []]
  let process := publish ++ [.scope step, inc "pos"]
  let transition ← match output with
    | .into decode .. => applyStep decode inputs fun event ↦ some (c "event" event :: process)
    | _ => pure process
  let cache := allocate "Uint32Array" (nat 256)
  return [c "bytes" bytes, c "probe" probe, c "end" (.member (ref "bytes") "length"),
    c "last" (.binary .subtract (ref "end") (nat 1)), c "memo" cache,
    .mutable (s.name "pos") (nat 0)] ++ init.map (fun (name,v) ↦ .mutable name v) ++ setup ++
    [.whileLoop (.binary .lessThan (ref "pos") (ref "end"))
      ([.ifElse (.binary .lessThan (ref "pos") (ref "last")) search [],
        c "byte" (.elementNonNull (ref "bytes") (ref "pos"))] ++ transition)] ++ finish

private def writerBlock (s : KernelScope) (rows width step : Expression)
    (plan : Sum (Expression × Expression) (Expression × Expression × Expression × Expression)) :
    Option (List Statement) := do
  let ref := s.ref
  let c := s.bind
  let void := Expression.literal .undefined
  let fault := fun (message : String) (operand : Expression) ↦ [
    Statement.ifElse (.binary .strictEquals (ref "report") void) [checkedError message] [],
    .return (.call (ref "report") [.literal (.string message),operand])]
  let checked := fun bad message operand ↦ Statement.ifElse bad (fault message operand) []
  let guardBad := fun bad message ↦ checked bad message (nat 0)
  let row := ref "row"
  let lane := ref "i"
  let source := ref "source"
  let out := ref "out"
  let scratch := ref "scratch"
  let len := fun v ↦ Expression.member v "length"
  let dest := Expression.binary .add (ref "base") lane
  let update ← applyStep step [ref "acc",ref "delta"] fun pair ↦ do
    let (prepare, next, value, accepted) := match pair with
      | .asConst (.array [a, .asConst (.array [b, ok])]) => ([],a,b,ok)
      | _ =>
        let tail := Expression.elementNonNull (ref "pair") (nat 1)
        ([c "pair" pair], .elementNonNull (ref "pair") (nat 0),
          .elementNonNull tail (nat 0), .elementNonNull tail (nat 1))
    let check := match accepted with
      | .literal (.boolean true) => []
      | ok => [checked (.not ok) "invalid cell" (ref "next")]
    return prepare ++ [c "next" next, c "cell" value] ++ check ++
      [.assign (s.name "acc") (ref "next"), .assignIndex out dest (ref "cell")]
  let scan := fun count body ↦ [Statement.mutable (s.name "acc") (nat 0),
    .forRange (s.name "i") (nat 0) count (nat 1) body]
  let (params, checks, body) ← match plan with
    | .inl (extent,read) => do
      let loop ← applyStep read [source,row,lane] fun delta ↦ some (c "delta" delta :: update)
      let group ← applyStep extent [source,row] fun value ↦ do
        let count := ref "count"
        let bounded := Expression.binary .and (.binary .lessEqual (nat 0) count)
          (.binary .lessEqual count (ref "width"))
        return [c "extent" value, c "count" (math "trunc" [ref "extent"]),
          checked (.not bounded) "invalid extent" (ref "extent")] ++ scan count loop ++
          [.ifElse (.binary .lessThan count (ref "width")) [.expression none (method out "fill"
            [nat 0,.binary .add (ref "base") count,.binary .add (ref "base") (ref "width")])] []]
      pure ([], [], group)
    | .inr (work,updates,address,value) => do
      let add ← applyStep value [source,row,ref "j"] fun v ↦ some [
        .assignIndex scratch (ref "slot") (.binary .add (.elementNonNull scratch (ref "slot")) v)]
      let scatter ← applyStep address [source,row,ref "j"] fun v ↦ some
        ([c "slot" (math "floor" [v]), guardBad (.not (.binary .and (.binary .lessEqual (nat 0) (ref "slot"))
          (.binary .lessThan (ref "slot") (ref "work")))) "invalid slot"] ++ add)
      pure ([c "work" work,c "updates" updates],
        [requireOrdinaryStore scratch, guardBad (.binary .or (.binary .lessThan (len scratch) (ref "work"))
          (.binary .lessThan (ref "work") (ref "width"))) "scratch capacity",
         guardBad (.binary .or (overlaps source scratch) (overlaps out scratch)) "overlapping views"],
        [.expression none (method scratch "fill" [nat 0,nat 0,ref "work"]),
         .forRange (s.name "j") (nat 0) (ref "updates") (nat 1) scatter] ++
          scan (ref "width") (c "delta" (.elementNonNull scratch lane) :: update))
  let execution := [requireOrdinaryStore out, guardBad (.binary .lessThan (len out) (.binary .multiply (ref "rows") (ref "width")))
    "output capacity", guardBad (overlaps source out) "overlapping views"] ++ checks ++
    [.forRange (s.name "row") (nat 0) (ref "rows") (nat 1)
      (c "base" (.binary .multiply row (ref "width")) :: body)]
  let args := floatWriterParameters s.name
  return [c "rows" rows,c "width" width] ++ params ++ [.return (.arrow [] args .inline none (.block execution))]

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
  | .byteSet, [bytes,probe,initial,exits,advance,finish] =>
    byteSetBlock ⟨prefixName⟩ bytes probe initial exits advance (.fold finish)
  | .byteRecords, [bytes,probe,initial,exits,advance,emit,record] =>
    byteSetBlock ⟨prefixName⟩ bytes probe initial exits advance (.collect emit record)
  | .recordWriter, [probe,initial,exits,decode,advance,emit,record,finish] =>
    let s : KernelScope := ⟨prefixName⟩
    let body ← byteSetBlock s (s.ref "input") probe initial exits advance (.into decode emit record finish)
    return [.return (.arrow [] (recordWriterParameters s.name) .inline none (.block body))]
  | .writtenWords, [writer,input,capacity] =>
    return [c "writer" writer, c "input" input, c "sink" (allocate "Uint32Array" capacity),
      .expression none (.call (ref "writer") [ref "input",ref "sink",.arrow [] [] .inline none (.block [])]),
      .return (ref "sink")]
  | .denseRows, [rows,width,extent,read,step] =>
    writerBlock ⟨prefixName⟩ rows width step (.inl (extent,read))
  | .scatterRows, [rows,width,work,updates,index,value,step] =>
    writerBlock ⟨prefixName⟩ rows width step (.inr (work,updates,index,value))
  | .writtenCells, [writer,source,length,work] =>
    return [c "writer" writer,c "source" source,c "out" (allocate "Float64Array" length),
      c "work" (allocate "Float64Array" work),
      .expression none (.call (ref "writer") [ref "source",ref "out",ref "work",
        .arrow [] [] .inline none (.block [])]), .return (ref "out")]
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
    let step := .ifElse (.binary .lessThan (ref "found") (num 0))
      [.assign (localName "cursor") (ref "end")]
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
