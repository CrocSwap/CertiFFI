/- SPDX-License-Identifier: Apache-2.0 -/
import Lean

/-! The last step of `check.py`, run as a program:
`lean --run judge.lean NAME DIR ADDRESS WORD,... WIDTH,... [CALLEE:ADDRESS:WORD,...:WIDTH,...:KIND ...]`
KIND is `proved` (the callee brings its four modules) or `assumed` (only its listing and Paths: its claim must be a
premise of NAME's `result`). In place of the callees: `library:CONTRACT:ADDRESS:SITE,...` for each function whose
contract `Claim.Library.CONTRACT` the statement assumes; SITE is the address of each BL of NAME to it.
Beside proved callees or alone: `constant:ADDRESS:BYTE,...` for each constant of the program file that the statement names, in its order.
Or: `described:NAME:ADDRESS:STACK:RESULT:SITE,...` for each called function that the statement assumes by its description and model. RESULT is
`void` or REGISTER.BITS, SITE as above. It brings only OpenDoor.NAME.Memory and OpenDoor.NAME.Model.

It reads the compiled modules (four, and Memory if it is there) of a proof by hand from DIR and sends each of their constants to a new kernel, on top
of the library only. None of their macros, notations or commands is in force here. Then it asks that kernel whether
`OpenDoor.NAME.code` holds the given words at the given address, whether each word is decoded as the library decodes it,
and whether each access has the given alignment. It reads the axioms off the constants themselves.

Without the question about decoding, a listing with the right words and one wrong instruction would do: nothing in memory
fits it, so every claim about it would hold for no reason.

It prints one JSON object. A nonzero exit means that nothing was accepted.

Each CALLEE (a function that NAME reaches by BL or by a jump at the end) brings its own modules. They are replayed into the same kernel,
its `code` is compared in the same way, and its `result` and `Example.runs` must hold as for NAME. With callees each
statement must apply one of the nine claims of the library that take a list of called codes (`withCallees`) to its
own code, with no premises, and its list of called codes must be written out and hold only compared codes. NAME's
list must hold every callee. A code of the statement that was not compared, or one written out with
`Claim.Code.mk`, ends the check. Every proposition of the library's namespace Claim about a code `f` must stand in
`withCallees` or `notWithCallees`. Without callees the form of the statement is free, but it, too, may name only codes that were compared.

A proved callee has no premises. An assumed callee brings only its listing and Paths. Each premise of NAME's `result`
must be one of the claims in `assumable` about the code of an assumed callee, written out in place, and each
assumed callee must have one. The premises are printed as
assumptions. A premise that must be false is refused: its list of called codes leaves out one that the function reaches, it
keeps a register that the function writes, or it is a Scalar, which allows no data, about a function that uses some. check.py
reads this from the program file and gives it here (`Followed`). `Example.runs` could not be proved without them, so `Example.satisfiable` stands in: a theorem
`X.Satisfiable` of the library for the claim X of `result`, each argument the claim's argument of the same name.
`Example.can_hold`, if there, must have the type built here from `result`: all premises are true, and all conditions can hold at once.

Without an assumed callee `Example.can_hold` must be there, for NAME and for each proved callee: `runs` says what its author likes,
also `True`, and conditions that contradict each other would go unnoticed. So that no condition is hidden from it, a statement must
come to `Claim.Called` about its own code exactly once when its `∀`, premises and definitions are opened, and not inside an `∧` or an
`∨`. One exception: `Memory.Certified` and `Memory.CertifiedVector` hold such a proof themselves (`satisfiable`). If the statement assumes what some code does
(`ownAssumptions`), a `can_hold` without these premises is enough, and the answer says so: with them nobody may be able to prove it,
and without this rule a harmless assumption in front would hide conditions that contradict each other.
A condition inside what the statement promises at the end is not seen here.

A statement that reaches a name of the library's namespace Claim.Library, or `EndedLibrary`, also behind a definition, is
refused without `library:`. With it the statement must have the form that `libraryShape` reads, each assumption must
agree with the program file (address and BLs), and `Example.can_hold` must be there.

With `constant:` the statement must be the library's `Memory.CertifiedWith`. Its first four arguments are built here: no assumed function, load address 0,
the constants with the bytes that check.py read, and the code. The kernel compares. Without `constant:` a statement that reaches a claim or a
condition about constants (`aboutConstants`) is refused, for nobody has compared their bytes.

With `described:` the statement must be `Memory.CertifiedWith`, too, and its first argument is built here: for each function the address, the BLs to it, the
stack and the result as given, and the names that `memory` writes into OpenDoor.NAME.Memory. Only `OpenDoor.NAME.model` is the author's, and nobody can check it:
it is printed. The certificate shows that all conditions but these assumptions hold in one call.

`lean --run judge.lean --constants DIR MODULE,... CODE STATEMENT constant:ADDRESS:BYTE,... ...` asks only this about the proposition STATEMENT, for tests.
`lean --run judge.lean --can-hold DIR MODULE,... CODE STATEMENT CAN_HOLD` asks only whether the conditions of the theorem STATEMENT about
CODE can hold together (`question`), and `--assumptions DIR MODULE,... STATEMENT` only what the statement assumes about code. Both for tests.

It doesn't judge what the statement says. The library itself is taken as built, it is not checked again. -/
open Lean

namespace OpenDoor.Judge

def fail {α : Type} (why : String) : IO α := throw <| .userError why

/-- Only modules of these packages may be imported besides those of the proof. -/
def roots : List Name := [`Init, `Std, `CertiFFI, `IsaWitness, `OSWitness]

/-- The constants of a compiled module, with proofs: the most private one of its files has them all. -/
unsafe def constantsIn (file : System.FilePath) : IO (Array Import × Array (Name × ConstantInfo)) := do
  let mut files := #[file]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let part := level.adjustFileName file
    if ← part.pathExists then files := files.push part
  let parts ← readModuleDataParts files
  let some (first, _) := parts[0]? | fail s!"no data in {file}"
  let some (last, _) := parts.back? | fail s!"no data in {file}"
  -- The names that the constants have themselves, not those of the file's list of names.
  return (first.imports, last.constants.map fun ci => (ci.name, ci))

/-- Everything below some constants, and the axioms among it. -/
def below (env : Kernel.Environment) (start : List Name) (known : NameSet := {}) : IO (NameSet × Array Name) := do
  let mut todo := start
  let mut seen := known
  let mut axioms := #[]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | fail s!"unknown constant {n}"
    if ci matches .axiomInfo _ then axioms := axioms.push n
    let more := match ci with
      | .inductInfo v => v.ctors
      | .ctorInfo v => [v.induct]
      | .recInfo v => v.all
      | _ => []
    let value := (ci.value? (allowOpaque := true)).elim #[] (·.getUsedConstants)
    todo := more ++ ci.type.getUsedConstants.toList ++ value.toList ++ todo
  return (seen, axioms.qsort Name.lt)

/-- The user's constants that an expression reaches. The proofs of theorems don't count. Nothing below the names in
`stop` is followed, but they are among the result. -/
def reached (new : Std.HashMap Name ConstantInfo) (e : Expr) (stop : List Name := []) : Array Name := Id.run do
  let mut todo := e.getUsedConstants.toList
  let mut seen : NameSet := {}
  let mut found := #[]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := new[n]? then
      found := found.push n
      if stop.contains n then continue
      let parts := match ci with
        | .defnInfo d => d.value.getUsedConstants.toList
        | .inductInfo d => d.ctors
        | .ctorInfo d => [d.induct]
        | .recInfo d => d.all
        | _ => []
      todo := todo ++ ci.type.getUsedConstants.toList ++ parts
  return found

/-- The new kernel compares all that `code` consists of: address and entry, count and words, the decoded instructions with
their successors (`rowsOK`), and the alignments. With `moved`, `code` is a function of the load address `base`, and each comparison
is a theorem that begins with `∀ base`: the address must be `base` plus the one in the file, and nothing else may depend on `base`. -/
def sameCode (env : Kernel.Environment) (code : Name) (address : Nat) (words widths : List Nat) (moved : Bool := false) : IO Unit := do
  let bits (w n : Nat) := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit w) (mkRawNatLit n)
  let word := mkApp (mkConst ``BitVec) (mkRawNatLit 32)
  let own := if moved then .app (mkConst code) (.bvar 0) else mkConst code
  let field (n : Name) := mkApp (mkConst (`CertiFFI.Card.Entry.CallSafety.Claim.Code ++ n)) own
  let text (n : Name) := mkApp (mkConst (`CertiFFI.Card.Walk.Listing.Text ++ n)) (field `text)
  let long := mkApp (mkConst ``BitVec) (mkRawNatLit 64)
  let list (type : Expr) (es : List Expr) :=
    es.foldr (fun e l => mkApp3 (mkConst ``List.cons [0]) type e l) (mkApp (mkConst ``List.nil [0]) type)
  let each (type f : Expr) := mkApp4 (mkConst ``List.map [0, 0]) (mkConst ``Nat) type f (mkApp (mkConst ``List.range) (text `count))
  let list32 := list word (words.map (bits 32))
  let all := each word (text `words)
  let nats := mkApp (mkConst ``List [0]) (mkConst ``Nat)
  let pc := mkApp3 (mkConst `CertiFFI.Card.Entry.CallSafety.Layout.pc) (field `pc) (field `text) (mkRawNatLit 0)
  let rows := mkApp2 (mkConst `CertiFFI.Card.Entry.CallSafety.Layout.rowsOK) (field `text) (field `width)
  let lists := mkApp (mkConst ``List [0]) word
  let test := mkApp4 (mkConst ``instDecidableEqList [0]) word (mkApp (mkConst ``instDecidableEqBitVec) (mkRawNatLit 32)) all list32
  let equal (type a b : Expr) := mkApp3 (mkConst ``Eq [1]) type a b
  let refl (type a : Expr) := mkApp2 (mkConst ``Eq.refl [1]) type a
  let every (type : Expr) := if moved then mkForall `base .default long type else type
  let any (value : Expr) := if moved then mkLambda `base .default long value else value
  let place := if moved then mkApp3 (mkConst ``BitVec.add) (mkRawNatLit 64) (.bvar 0) (bits 64 address) else bits 64 address
  -- A sum with an unknown number can't be computed, so for a moved file `entry` itself must be 0.
  let first := if moved then text `entry else pc
  for (what, type, value) in [
      ("address", equal long (field `pc) place, refl long (field `pc)),
      ("entry", equal long first (bits 64 (if moved then 0 else address)), refl long first),
      ("instructions", equal lists all list32,
        mkApp3 (mkConst ``of_decide_eq_true) (equal lists all list32) test (refl (mkConst ``Bool) (mkConst ``true))),
      ("alignments", equal nats (each (mkConst ``Nat) (field `width)) (list (mkConst ``Nat) (widths.map mkRawNatLit)),
        refl nats (each (mkConst ``Nat) (field `width)))] do
    match env.addDeclCore 0 0 (.thmDecl { name := `OpenDoorCode, levelParams := [], type := every type, value := any value }) none with
    | .ok _ => pure ()
    | .error _ => fail s!"the {what} in {code} and in the program file differ"
  let yes := mkConst ``true
  let value := refl (mkConst ``Bool) yes
  -- For a moved code the kernel gets the same statement, for every base, with a proof that lets it compute at base 0 and then compare the texts and widths.
  -- With `base` left open in the computation it runs out of memory for longer functions.
  let rowsProof := if moved then
      let own0 := .app (mkConst code) (bits 64 0)
      let rows0 := mkApp2 (mkConst `CertiFFI.Card.Entry.CallSafety.Layout.rowsOK)
        (mkApp (mkConst (`CertiFFI.Card.Entry.CallSafety.Claim.Code ++ `text)) own0)
        (mkApp (mkConst (`CertiFFI.Card.Entry.CallSafety.Claim.Code ++ `width)) own0)
      mkApp (mkLambda `h .default (equal (mkConst ``Bool) rows0 yes) (mkLambda `base .default long (.bvar 1))) value
    else value
  unless (env.addDeclCore 0 0 (.thmDecl { name := `OpenDoorCode, levelParams := [], type := every (equal (mkConst ``Bool) rows yes), value := rowsProof }) none).toBool do
    fail s!"an instruction in {code} is not the one that its word stands for"

def shown (env : Environment) (e : Expr) (lctx : LocalContext := {}) (inside : Name := .anonymous) : IO String := do
  let options := ({} : Options).set `pp.proofs false
  let ctx : Core.Context := { fileName := "", fileMap := default, maxHeartbeats := 0, options, currNamespace := inside }
  let (text, _) ← ((Meta.ppExpr e).run' { lctx }).toIO ctx { env }
  return text.pretty 110

/-- One called function: name, address, words, alignments, and whether it brings a proof. -/
abbrev Callee := String × Nat × List Nat × List Nat × Bool

/-- What check.py read of an assumed callee: its name, the callees that it reaches, the registers that it or one of them
writes (of x19 to x30 only those that are not loaded back from the stack), and whether they read or write data. -/
abbrev Followed := String × List String × List Nat × Bool

def claimNs : Name := `CertiFFI.Card.Entry.CallSafety.Claim

/-- The premises of a statement: its first arrows whose types are propositions, after the user's definitions at its
head are unfolded, and what is left. The first binder over data (a plan, a state, a number) or a binder that the rest
uses ends them: what follows is the claim itself, and its own conditions are no assumptions. -/
def premises (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (e : Expr) : IO (Array Expr × Expr) := do
  let ctx : Core.Context := { fileName := "", fileMap := default, maxHeartbeats := 0 }
  let isProp (d : Expr) : IO Bool := do
    let (yes, _) ← ((Meta.isProp d).run' {}).toIO ctx { env := .ofKernelEnv env }
    return yes
  let mut e := e.consumeMData
  let mut found := #[]
  for _ in [0:1000] do
    match e with
    | .forallE _ d b _ =>
      if b.hasLooseBVars || !(← isProp d) then break
      found := found.push d
      e := b.consumeMData
    | _ =>
      match e.getAppFn with
      | .const n us =>
        match new[n]? with
        | some (.defnInfo d) => e := ((d.value.instantiateLevelParams d.levelParams us).beta e.getAppArgs).consumeMData
        | _ => break
      | _ => break
  return (found, e)

/-- Whether a type is `Claim.Code` once its head is unfolded, also through the user's abbreviations and definitions. -/
def isCode (env : Kernel.Environment) (type : Expr) : IO Bool := do
  let ctx : Core.Context := { fileName := "", fileMap := default, maxHeartbeats := 0 }
  let (head, _) ← ((Meta.whnf type).run' {}).toIO ctx { env := .ofKernelEnv env }
  return head.consumeMData == mkConst (claimNs ++ `Code)

def calledName : Name := claimNs ++ `Called
def worksWith : Name := claimNs ++ `Memory.WorksWith
def certifiedWith : Name := claimNs ++ `Memory.CertifiedWith
def certifiedNames : List Name := [claimNs ++ `Memory.Certified, claimNs ++ `Memory.CertifiedVector, certifiedWith]
def vectorNames : List Name := [claimNs ++ `Memory.WorksVector, claimNs ++ `Memory.CertifiedVector]

/-- The definition at the head of an expression, unfolded once. -/
def unfoldOnce (env : Kernel.Environment) (e : Expr) : Option Expr := do
  let .const n us := e.getAppFn | none
  let some (.defnInfo d) := env.find? n | none
  return (d.value.instantiateLevelParams d.levelParams us).beta e.getAppArgs

/-- The statement opened down to its last condition: every binder, also those inside the library's claim after its
definitions are unfolded, with `False` in the place of what the claim promises at the end. `Called` is kept as a word, and
the code of each one met on the way is given back. A premise for which `leave` holds is left out and given back, too. The kernel alone decides what is behind any other form, such as a `match`. -/
partial def opened (env : Kernel.Environment) (leave : Expr → Bool) (lctx : LocalContext) (depth : Nat) (e : Expr) :
    IO (Expr × Array Expr × Array (LocalContext × Expr)) := do
  let e := e.consumeMData.headBeta
  match e with
  | .forallE n d b bi =>
    let x : FVarId := ⟨.num `canHold depth⟩
    let (body, codes, left) ← opened env leave (lctx.mkLocalDecl x n d bi) (depth + 1) (b.instantiate1 (.fvar x))
    if !body.containsFVar x && leave d then return (body, codes, #[(lctx, d)] ++ left)
    return (.forallE n d (body.abstract #[.fvar x]) bi, codes, left)
  | .letE _ _ v b _ => opened env leave lctx depth (b.instantiate1 v)
  | _ =>
    if e.getAppFn.constName? == some calledName then
      if let #[f, reaches, plan, E, s, P] := e.getAppArgs then
        let (P, codes, left) ← opened env leave lctx depth P
        return (mkAppN e.getAppFn #[f, reaches, plan, E, s, P], #[f] ++ codes, left)
    if let some more := unfoldOnce env e then return ← opened env leave lctx depth more
    let some e := (Kernel.whnf (.ofKernelEnv env) lctx e).toOption | fail "the kernel can't open the statement of result"
    if e.isForall then opened env leave lctx depth e else return (mkConst ``False, #[], #[])

/-- The type that `Example.can_hold` must have: not every state that meets all premises and conditions fails, so
there is one that meets them all. The proof file can't choose it: it is built here from `result`. With it the codes of all `Called`. -/
def canHoldType (env : Kernel.Environment) (stmt : Expr) (leave : Expr → Bool := fun _ => false) :
    IO (Expr × Array Expr × Array (LocalContext × Expr)) := do
  let (type, codes, left) ← opened env leave {} 0 stmt
  return (mkNot type, codes, left)

/-- The statement behind definitions of the user alone, not behind a `∀` or a premise. -/
def behindUser (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (stmt : Expr) : Expr := Id.run do
  let mut e := stmt.consumeMData.headBeta
  for _ in [0:1000] do
    unless e.getAppFn.constName?.any new.contains do break
    let some more := unfoldOnce env e | break
    e := more.consumeMData.headBeta
  return e

/-- The names of the parameters of a constant, in order. -/
def params (env : Kernel.Environment) (n : Name) : Array Name := Id.run do
  let some ci := env.find? n | return #[]
  let mut e := ci.type
  let mut out := #[]
  for _ in [0:200] do
    match e with
    | .forallE b _ body _ => out := out.push b; e := body
    | _ => break
  return out

/-- The items of a list written out in place, `[a, b]`. -/
partial def listItems (e : Expr) : Option (List Expr) :=
  match e.consumeMData.getAppFnArgs with
  | (``List.cons, #[_, x, rest]) => (listItems rest).map (x :: ·)
  | (``List.nil, #[_]) => some []
  | _ => none

/-- Like `listItems`, also checking that the list's type arguments do not mention any bound variable. -/
partial def listItemsPlain (e : Expr) : Option (List Expr) :=
  match e.consumeMData.getAppFnArgs with
  | (``List.cons, #[ty, x, rest]) => if ty.hasLooseBVars then none else (listItemsPlain rest).map (x :: ·)
  | (``List.nil, #[ty]) => if ty.hasLooseBVars then none else some []
  | _ => none

/-- Whether the statement is one of the library's `certifiedNames` about this code. They are structures with the field `satisfiable`: one
state that meets all conditions. Behind a `∀` or a premise it would not be enough. -/
def isCertified (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (stmt : Expr) (own : Name) (described : Bool := false) : Bool :=
  let e := behindUser env new stmt
  certifiedNames.any (fun n => e.getAppFn.constName? == some n && !new.contains n && (env.find? n).isSome &&
    (((params env n).idxOf? `f).bind (e.getAppArgs[·]?)).map (·.consumeMData) == some (mkConst own) &&
    -- What is assumed about a called function is not among the conditions that `satisfiable` shows. With `described` the answer says so.
    (n != certifiedWith || described || (e.getAppArgs[0]?.bind listItems).any (·.isEmpty)))

/-- The items of a list, for the kernel: it may stand behind definitions. -/
partial def itemsOf (env : Kernel.Environment) (lctx : LocalContext) (e : Expr) : Option (List Expr) := do
  let e ← (Kernel.whnf (.ofKernelEnv env) lctx e).toOption
  match e.getAppFnArgs with
  | (``List.cons, #[_, x, rest]) => (itemsOf env lctx rest).map (x :: ·)
  | (``List.nil, #[_]) => some []
  | _ => none

/-- Those of `items` that permit only some values, each built by its constructor. The last argument is the list of ranges; the empty one permits every value. -/
def limited (env : Kernel.Environment) (lctx : LocalContext) (items : List Expr) : List Expr := items.filterMap fun x =>
  let x := ((Kernel.whnf (.ofKernelEnv env) lctx x).toOption).getD x
  if (x.getAppArgs.back?.bind (itemsOf env lctx)).any (·.isEmpty) then none else some x

/-- The conditions by which a claim of the library, `body`, can leave out inputs: `allowed` with what it stands for, the limits in `inputs`, and those of
fields in `blocks`. Not in it: that memory can be read, how it lies, and the stack. What the judge can't take apart is given back whole. -/
def mayLeaveOut (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (full : Environment) (lctx : LocalContext) (body : Expr) : IO Json := do
  let some head := body.getAppFn.constName? | return .mkObj []
  let arg (n : Name) : Option Expr := ((params env head).idxOf? n).bind (body.getAppArgs[·]?)
  let text (lctx : LocalContext) (e : Expr) := shown full e lctx `CertiFFI.Card.Entry.CallSafety
  let mut out : List (String × Json) := []
  if let some allowed := arg `allowed then
    let mut e := allowed
    let mut lctx := lctx
    for i in [0:1000] do
      e := e.consumeMData.headBeta
      match e with
      | .lam n t b bi =>
        let x : FVarId := ⟨.num `leaveOut i⟩
        lctx := lctx.mkLocalDecl x n t bi
        e := b.instantiate1 (.fvar x)
      | .letE _ _ v b _ => e := b.instantiate1 v
      | _ =>
        unless e.getAppFn.constName?.any new.contains do break
        let some more := unfoldOnce env e | break
        e := more
    unless e.isConstOf ``True do out := out ++ [("allowed", toJson (← text lctx e))]
  let some' (key : String) (whole : Expr) (items : Option (List Expr)) : IO (List (String × Json)) := do
    match items with
    | none => return [(key, toJson (← text lctx whole))]
    | some items =>
      let found := limited env lctx items
      if found.isEmpty then return []
      return [(key, toJson (", ".intercalate (← found.mapM (text lctx))))]
  if let some inputs := arg `inputs then out := out ++ (← some' "inputs" inputs (itemsOf env lctx inputs))
  let mut blocks := (arg `blocks).toList
  if let some one := arg `b then if head == claimNs ++ `Memory.Chained then blocks := blocks ++ [one]
  for whole in blocks do
    let each := if (arg `blocks).any (· == whole) then itemsOf env lctx whole else some [whole]
    let parts := each.bind fun bs => bs.mapM fun b => do
      let b ← (Kernel.whnf (.ofKernelEnv env) lctx b).toOption
      guard (b.isAppOfArity (claimNs ++ `Memory.Block.mk) 7)
      itemsOf env lctx b.getAppArgs[3]!
    let more ← some' "fields" whole (parts.map (·.flatten))
    if let [(_, new')] := more then
      out := match out.find? (·.1 == "fields") with
        | some (_, .str old) => out.filter (·.1 != "fields") ++ [("fields", toJson (old ++ ", " ++ (new'.getStr?.toOption.getD "")))]
        | _ => out ++ more
  return .mkObj out

/-- Whether two closed terms, mostly types, are the same for the kernel. -/
def sameType (env : Kernel.Environment) (a b : Expr) : Bool := (Kernel.isDefEq (.ofKernelEnv env) {} a b).toOption == some true

/-- The claims of the library that take a list of called codes. With callees every statement must apply one of
them (ct2, r1). -/
def withCallees : List Name :=
  [`Scalar, `Calls, `ArrayCalls, `Memory.Works, `Memory.WorksSigned, `Memory.Chained, `Memory.Certified,
    `Memory.WorksVector, `Memory.CertifiedVector].map (claimNs ++ ·)

/-- Those that may be a premise about an assumed callee. `WorksSigned` is not among them: check.py refuses an assumed callee that signs. -/
def assumable : List Name := withCallees.filter (· != claimNs ++ `Memory.WorksSigned)

/-- Every other constant of the library's namespace Claim that takes a code `f` and is a proposition: claim texts
without a list of called codes, statements that follow from `Memory.Works` or `Memory.WorksVector` and are proved beside it
(EveryRun, EveryRunVector, WhenInterrupted), and helpers that say nothing about what a function does. Not with callees. -/
def notWithCallees : List Name :=
  [`Array, `ArrayLoop, `Exact, `Frame, `FrameSigned, `Guarded, `InPlace, `NumberLoop, `Overlap, `ReadsBlocks, `Records, `Search, `SearchTwo,
    `Tables, `TwoArrays, `Updates, `Writes,
    `Called, `ArrayCalls.Satisfiable, `Calls.Satisfiable, `Memory.EveryRun, `Memory.EveryRunVector, `Memory.Satisfiable, `Memory.SatisfiableVector, `Memory.WhenInterrupted,
    `Memory.WorksWith, `Memory.SatisfiableWith, `Memory.CertifiedWith, `Memory.SmallWith,
    `ReadsBlocks.Satisfiable, `Scalar.Satisfiable].map (claimNs ++ ·)

/-- The constants of the namespace Claim in `env` that take a code `f` and are propositions, and are in neither list.
A new one in the library must be sorted into a list before a check with callees can pass. The examples under
Claim.Memory.Tests are left out; `shape` refuses them as statements, like everything outside `withCallees`. -/
def unsorted (env : Kernel.Environment) : Array Name := Id.run do
  let code := mkConst (claimNs ++ `Code)
  let mut out := #[]
  for (n, ci) in env.constants.toList do
    unless claimNs.isPrefixOf n do continue
    if withCallees.contains n || notWithCallees.contains n then continue
    if (claimNs ++ `Memory.Tests).isPrefixOf n then continue
    let mut e := ci.type
    let mut hasF := false
    for _ in [0:300] do
      match e with
      | .forallE b d body _ =>
        if b == `f && d == code then hasF := true
        e := body
      | _ => break
    if hasF && e == .sort 0 then out := out.push n
  return out

/-- One assumed library function: its contract, its address, and the addresses of all BLs to it, in their order. -/
abbrev Assumption := String × Nat × List Nat

def libraryNs : Name := claimNs ++ `Library
def assumedAt : Name := libraryNs ++ `AssumedAt
def libraryEnd : Name := claimNs ++ `Memory.EndedLibrary

/-- The first name with `bad` that an expression reaches through types and definitions, the user's and the library's, and
all names seen on the way. Proofs don't count. `seen`: names of an earlier search, from which nothing bad was reached. -/
def reaches (env : Kernel.Environment) (bad : Name → Bool) (e : Expr) (seen : NameSet := {}) : Option Name × NameSet := Id.run do
  let mut todo := e.getUsedConstants.toList
  let mut seen := seen
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail
    if seen.contains n then continue
    seen := seen.insert n
    if bad n then return (some n, seen)
    let some ci := env.find? n | continue
    let parts := match ci with
      | .defnInfo d => d.value.getUsedConstants.toList
      | .opaqueInfo d => d.value.getUsedConstants.toList
      | .inductInfo d => d.ctors
      | .ctorInfo d => [d.induct]
      | _ => []
    todo := parts ++ ci.type.getUsedConstants.toList ++ todo
  return (none, seen)

/-- One step of the machine. Every relation of the library for a step or a run comes down to the last name, the function of the
model that computes a step; the first two only make the refusal easier to read. Not found: a part of a step, for example the
model's function for one instruction. -/
def machineStep : List Name := [`CertiFFI.Card.Walk.cycleEdge, `OSWitness.Machine.SailCycleV42, `ArmFull.Functions.__TopLevel]

/-- Names that make a premise, or the end of the statement, an assumption about what some code does: a run of the machine, and all of the namespace Claim.Library
but the words for what the caller owes. Only `AssumedAt` may say such things, because only that is printed as assumed. -/
def hiddenAssumption (n : Name) : Bool :=
  n == libraryEnd || machineStep.contains n ||
    libraryNs.isPrefixOf n && ![`Stack, `Frame, `Area, `Space, `MemcpyOwes].any fun w => (libraryNs ++ w).isPrefixOf n

/-- With callees or without: every code that a statement reaches must be one of the compared ones, and none may be built in place. -/
def codesOK (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (compared : List Name) (stmt : Expr) (what : Name) : IO Unit := do
  for n in reached new stmt compared do
    let some ci := new[n]? | continue
    if !compared.contains n && (← isCode env ci.type) then
      fail <| s!"the statement of {what} uses the code {n}, which was not compared with the program file. Give its function with --callee. "
        ++ s!"If {n} is only a name of your own for one of {compared}, write the name from this list in its place"
    -- A code of the library is no code of this program file either.
    for m in ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).elim #[] (·.getUsedConstants)) do
      if new.contains m || compared.contains m then continue
      if let some cm := env.find? m then
        if (← isCode env cm.type) then
          fail s!"the statement of {what} uses the code {m} of the library, which was not compared with the program file"
    if !compared.contains n && (ci.value? (allowOpaque := true)).any (·.getUsedConstants.contains (claimNs ++ `Code.mk)) then
      fail s!"{n} builds a code with Claim.Code.mk. Use the code that listing writes"
  if stmt.getUsedConstants.contains (claimNs ++ `Code.mk) then
    fail s!"the statement of {what} builds a code with Claim.Code.mk. Use the code that listing writes"
  for m in stmt.getUsedConstants do
    if new.contains m || compared.contains m then continue
    if let some cm := env.find? m then
      if (← isCode env cm.type) then
        fail s!"the statement of {what} uses the code {m} of the library, which was not compared with the program file"

/-- A number as in `0x400780`. -/
def hexadecimal (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- A constant of the program file: its address and its bytes, as check.py read them. -/
abbrev Bytes := Nat × List Nat

/-- A called function that is assumed by its description: name, address, bytes of stack, register and bits of its result, and the addresses of all BLs to it. -/
abbrev Described := String × Nat × Nat × Option (Nat × Nat) × List Nat

/-- The names that make a statement depend on bytes of the program file, or on what a called function is assumed to do. -/
def aboutConstants : List Name := [`FileData, `WorksWith, `SatisfiableWith, `CertifiedWith, `Assumed].map (claimNs ++ `Memory ++ ·)

/-- Without --constant: bytes of the program file never stand in a statement of the library's words without being compared. -/
def noConstants (env : Kernel.Environment) (stmt : Expr) (what : Name) : IO Unit := do
  if let (some n, _) := reaches env aboutConstants.contains stmt then
    fail s!"the statement of {what} uses {n}, so it depends on bytes of the program file, or on an assumption about a called function. Give each constant with --constant, and each assumed function with --assumed. Neither goes together with --library, and they don't go together with each other"

/-- Refuse the statement `stmt` of `what` unless it is `Memory.CertifiedWith` with exactly these assumed functions, load address 0, these constants (all of
`wanted` in order when `exact`, or a duplicate-free subset for a proved callee), this code, and a written-out list of called codes drawn from `compared`
(holding every code in `need`). Those arguments are built here, and the kernel compares. With assumed functions the list of called codes must be empty: nobody has
compared another code. The remaining arguments may not speak of constants in the memory again: `allowed`
could assume bytes that nobody has compared. A proof about a table needs no such words, and the words for its entries are not among them. -/
def constantsShape (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (code : Name) (wanted : List Bytes) (stmt : Expr) (what : Name)
    (described : List Described := []) (compared : List Name := [code]) (need : List Name := []) (exact : Bool := true) : IO Unit := do
  let option := if described.isEmpty then "--constant" else "--assumed"
  let e := behindUser env new stmt
  unless e.getAppFn.constName? == some certifiedWith && !new.contains certifiedWith && (env.find? certifiedWith).isSome do
    fail s!"with {option}, the statement of {what} must be {certifiedWith}, with nothing in front of it{if described.isEmpty then "" else ". The command `memory --example` writes it into Example.lean"}"
  let args := e.getAppArgs
  let names := params env certifiedWith
  unless names.extract 0 5 == #[`assumed, `base, `data, `f, `reaches] && args.size == names.size do
    fail s!"judge.lean does not know this form of {certifiedWith}"
  let some assumed := listItems args[0]! | fail s!"in {what}, write the list of assumed functions out in place: [f_, g_]"
  if described.isEmpty && !assumed.isEmpty then
    fail s!"the statement of {what} assumes something about called functions. Without --assumed its first argument must be the empty list, written []"
  unless assumed.length == described.length do
    fail s!"{what} assumes something about {assumed.length} called functions, and {described.length} are given with --assumed. Give each one that the statement names, once and in its order"
  unless args[3]!.consumeMData == mkConst code do fail s!"the claim in {what} must be about {code} itself, written as that name"
  let some reachedCodes := listItems args[4]!
    | fail s!"the statement of {what} names called codes, but not as a list that is written out in place: [A.code, B.code]"
  if !described.isEmpty && !reachedCodes.isEmpty then
    fail s!"the statement of {what} names called codes. With {option} that is not supported yet: write the empty list, []"
  if compared == [code] && !reachedCodes.isEmpty then
    fail s!"the statement of {what} names called codes, but no --callee was given. Give each called function with --callee"
  for x in reachedCodes do
    unless compared.any (mkConst · == x.consumeMData) && x.consumeMData != mkConst code do
      fail s!"in {what}, the called code {x} is not one compared with the program file"
  for c in need do
    unless reachedCodes.any (·.consumeMData == mkConst c) do
      fail s!"the list of called codes in {what} leaves out {c}, which the function reaches"
  codesOK env new compared stmt what
  let bits (w n : Nat) := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit w) (mkRawNatLit n)
  let list (type : Expr) (es : List Expr) := es.foldr (fun e l => mkApp3 (mkConst ``List.cons [0]) type e l) (mkApp (mkConst ``List.nil [0]) type)
  let memory (n : Name) := mkConst (claimNs ++ `Memory ++ n)
  let nat := mkRawNatLit
  let builtAssumed := described.map fun (n, at', stack, result, sites) =>
    let own (x : Name) := mkConst (`OpenDoor ++ Name.mkSimple n ++ x)
    let answer := match result with
      | none => memory `Answer.void
      | some (r, w) => mkApp3 (memory `Answer.bits) (nat r) (nat 0) (nat w)
    mkAppN (memory `Assumed.mk) #[nat at', nat stack, list (mkConst ``Nat) (sites.map nat), own `blocks, own `arrays, own `inputs, answer, own `allowed,
      .app (own `value) (own `model)]
  for ((item, own), (n, at', _, _, sites)) in (assumed.zip builtAssumed).zip described do
    unless sameType env (mkApp (memory `Assumed.distance) item) (nat at') do
      fail s!"{what} assumes something about a function at another address than {n}, {hexadecimal at'}. Give the functions in the order of the statement"
    unless sameType env (mkApp (memory `Assumed.sites) item) (list (mkConst ``Nat) (sites.map nat)) do
      fail s!"in {what}, the list of calls of {n} must be all BLs to it in the program file, in their order, and no other address: {sites.map hexadecimal}"
    unless sameType env item own do
      fail s!"what {what} assumes about {n} is not what `memory` writes for its description, with OpenDoor.{n}.model as the model"
  unless sameType env args[1]! (bits 64 0) do
    fail s!"the load address in {what} must be 0: this program file has fixed addresses"
  let some items := listItems args[2]! | fail s!"in {what}, write the list of constants out in place: [A, B]"
  let built := wanted.map fun (at', raw) =>
    mkApp2 (memory `Constant.mk) (mkRawNatLit at') (list (mkApp (mkConst ``BitVec) (mkRawNatLit 8)) (raw.map (bits 8)))
  let expected ← if exact then do
    unless items.length == wanted.length do
      fail s!"{what} names {items.length} constants, and {wanted.length} are given with --constant. Give each one that the statement names, once and in its order"
    for ((item, own), (at', raw)) in (items.zip built).zip wanted do
      unless sameType env (mkApp (memory `Constant.at_) item) (mkRawNatLit at') do
        fail s!"a constant in {what} has another address than the one given with --constant, {hexadecimal at'}. Give them in the order of the statement"
      unless sameType env item own do
        fail s!"the {raw.length} bytes at {hexadecimal at'} in {what} and in the program file differ"
    pure built
  else do
    let mut matched : List Expr := []
    for item in items do
      let some own := built.find? (sameType env item ·)
        | fail s!"a constant in {what} does not match any constant given with --constant. Give every constant that a called function reads with --constant, and list it in the caller's statement too"
      if matched.any (sameType env · own) then
        fail s!"{what} lists the same constant twice"
      matched := matched ++ [own]
    pure matched
  let whole := mkAppN (mkConst certifiedWith) (#[list (memory `Assumed) builtAssumed, bits 64 0, list (memory `Constant) expected, mkConst code] ++ args.extract 4 args.size)
  unless sameType env stmt whole do fail s!"the statement of {what} is not the claim that judge.lean builds from the program file"
  for a in args.extract 4 args.size do
    if let (some n, _) := reaches env (fun n => aboutConstants.contains n || n == libraryEnd || libraryNs.isPrefixOf n) a then
      fail s!"the statement of {what} uses {n} beside the lists of assumed functions and constants. Only what stands in these lists is compared"

/-- What `libraryShape` found: the names in scope, for printing; for each assumption its premise, its `room`, and the
other premises that speak of the same `room`; and the premises about `plan` or `E` that aren't among those. -/
structure LibraryPart where
  lctx : LocalContext
  found : Array (Assumption × Expr × Expr × Array Expr)
  machine : Array Expr

/-- With `library:` the statement must have this form, after the user's own definitions are unfolded: `∀` and premises, in
any order, once `Called code [] plan E s`, again `∀` and premises, and at the end `EndedLibrary [...] none plan E s ...`.
`plan`, `E` and `s` are bound by a `∀`, so that no author can choose a machine in which the assumption is easy without a
premise that says so. The premises about `plan` and `E` are printed. No premise but `AssumedAt`, and nothing in the end, may
speak of a run of the machine or of what a library function does.
Each `AssumedAt` is a premise by itself, about the same `E` and `s`. Its contract is one of the library, its address and
its BLs are those of the program file, and the list in `EndedLibrary` holds just these addresses. -/
def libraryShape (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (code : Name) (wanted : List Assumption)
    (stmt : Expr) (what : Name) : IO LibraryPart := do
  let unfoldHead (e : Expr) : Option Expr := match e.getAppFn with
    | .const n us => match env.find? n with
      | some (.defnInfo d) => some ((d.value.instantiateLevelParams d.levelParams us).beta e.getAppArgs).consumeMData
      | _ => none
    | _ => none
  let ofUser (e : Expr) : Bool := e.getAppFn.constName?.any new.contains
  let plain (e : Expr) : Expr := Id.run do
    let mut e := e.consumeMData.headBeta
    for _ in [0:1000] do
      unless ofUser e do break
      let some more := unfoldHead e | break
      e := more
    return e
  for n in [assumedAt, libraryEnd] ++ machineStep do
    unless (env.find? n).isSome && !new.contains n do fail s!"the library has no {n}"
  let mut lctx : LocalContext := {}
  let mut premises : Array Expr := #[]
  let mut assumed : Array Expr := #[]
  let mut called : Option (Array Expr) := none
  let mut ended : Option (Array Expr) := none
  let mut clean : NameSet := {}
  -- While the premises that `Called` itself brings are read: the statement behind them.
  let mut behind : Option Expr := none
  let mut own : Array Expr := #[]
  let mut e := stmt
  for i in [0:10000] do
    if behind == some e then behind := none
    e := plain e
    if let .forallE n d b bi := e then
      let x : FVarId := ⟨.num `library i⟩
      if (plain d).getAppFn.constName? == some assumedAt then assumed := assumed.push (plain d)
      else
        let (bad, seen) := reaches env hiddenAssumption d clean
        clean := seen
        if let some bad := bad then
          fail s!"in {what}, a premise that is no AssumedAt speaks of {bad}. What is assumed about a called function must be a premise by itself: AssumedAt Library.memcpy E room s ADDRESS [BL, ...] → ..."
        premises := premises.push d
        if behind.isNone then own := own.push d
      -- Two binders of one name are told apart in the output.
      let shownName := if lctx.any (·.userName == n) then n.appendAfter s!"_{i}" else n
      lctx := lctx.mkLocalDecl x shownName d bi
      e := b.instantiate1 (.fvar x)
    else if e.getAppFn.constName? == some (claimNs ++ `Called) then
      if called.isSome then fail s!"{what} applies Called twice"
      called := some e.getAppArgs
      behind := e.getAppArgs.back?
      let some more := unfoldHead e | fail s!"the library has no definition of Called"
      e := more
    else
      if e.getAppFn.constName? == some libraryEnd then ended := some e.getAppArgs
      break
  let some #[f, codes, plan, E, s, _] := called | fail s!"the statement of {what} must apply Claim.Called to {code}, outside every other definition of the library"
  let some #[library, steps, plan', E', s', scope, Done] := ended
    | fail s!"the statement of {what} must end with EndedLibrary [ADDRESS, ...] none plan E s ..., after its premises"
  unless f.consumeMData == mkConst code do fail s!"Called in {what} must be about {code} itself, written as that name"
  unless (listItems codes).any (·.isEmpty) do fail s!"in {what}, the list of called codes must be [] together with --library"
  let vars := #[plan, E, s].map (·.consumeMData)
  unless vars.all (·.isFVar) && #[plan', E', s'].map (·.consumeMData) == vars do
    fail s!"in {what}, plan, E and s must be bound by ∀, and be the same ones in Called and in EndedLibrary"
  for (part, x) in [("steps", steps), ("scope", scope), ("Done", Done)] do
    let (bad, seen) := reaches env hiddenAssumption x clean
    clean := seen
    if let some bad := bad then
      fail s!"in {what}, the end of the statement ({part} of EndedLibrary) speaks of {bad}. What is assumed about a called function must be a premise by itself, not a condition in the end"
  let bits (n : Nat) := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 64) (mkRawNatLit n)
  let long := mkApp (mkConst ``BitVec) (mkRawNatLit 64)
  let list (ns : List Nat) := ns.foldr (fun n l => mkApp3 (mkConst ``List.cons [0]) long (bits n) l) (mkApp (mkConst ``List.nil [0]) long)
  let same (a b : Expr) : Bool := !a.hasFVar && sameType env a b
  let hex (n : Nat) := "0x" ++ String.ofList (Nat.toDigits 16 n)
  let told (a : Assumption) : String := a.1 ++ " at " ++ hex a.2.1
  let mut found := #[]
  for d in assumed do
    let #[c, E', room, s', target, sites] := d.getAppArgs | fail s!"in {what}, an AssumedAt has not all its arguments"
    unless #[E', s'].map (·.consumeMData) == #[vars[1]!, vars[2]!] do fail s!"in {what}, an AssumedAt is not about the E and s of the claim"
    let some a := wanted.find? fun a => same target (bits a.2.1)
      | fail s!"in {what}, an assumption is about an address that no function given with --library has: {wanted.map told}"
    unless plain c == mkConst (libraryNs ++ Name.mkSimple a.1) do
      fail s!"in {what}, the contract assumed at {hex a.2.1} is not Library.{a.1}. Only the contracts of the library can be assumed"
    unless same sites (list a.2.2) do
      fail s!"in {what}, the list of calls of {a.1} must be all BLs to it in the program file, in their order, and no other address: {a.2.2.map hex}"
    if found.any fun (b, _) => b.2.1 == a.2.1 then fail s!"in {what}, {a.1} at {hex a.2.1} is assumed twice"
    if let (some bad, _) := reaches env hiddenAssumption room clean then fail s!"in {what}, the `room` of {a.1} speaks of {bad}"
    let inRoom := (collectFVars {} room).fvarIds.filter fun x => !vars.contains (.fvar x)
    let about := premises.filter fun p => inRoom.any p.containsFVar
    found := found.push (a, d, room, about)
  for a in wanted do
    unless found.any fun (b, _) => b.2.1 == a.2.1 do fail s!"{a.1} is given with --library, but {what} has no premise AssumedAt about {hex a.2.1}"
  let some items := listItems (plain library) | fail s!"in {what}, write the list of addresses in EndedLibrary out in place"
  unless items.length == wanted.length && wanted.all fun a => items.any (same · (bits a.2.1)) do
    fail s!"in {what}, the list in EndedLibrary must hold just the addresses of the assumed functions: {wanted.map (hex ·.2.1)}"
  let machine := own.filter fun p => (p.containsFVar vars[0]!.fvarId! || p.containsFVar vars[1]!.fvarId!) && !found.any fun (_, _, _, about) => about.contains p
  return { lctx, found, machine }

/-- The relation of the library for a run in which every instruction is a named one with an allowed shape. -/
def recordedRun : Name := `CertiFFI.Card.Entry.Recorded

/-- An expression without marks, `let` and beta-redexes at its head. No definition is opened. -/
partial def bare (e : Expr) : Expr := match e with
  | .mdata _ b => bare b
  | .letE _ _ v b _ => bare (b.instantiate1 v)
  | _ => if e.isHeadBetaTarget then bare e.headBeta else e

/-- `e` with its local variables numbered in the order in which they occur: the same for two expressions that differ only in them. -/
def numbered (e : Expr) : Expr := e.abstract ((collectFVars {} e).fvarIds.map .fvar)

/-- The premises that assume what some code does: each speaks of a step of the machine. `true` beside it: it speaks of a recorded run.
What a statement promises is no premise. The statement is opened piece by piece, also behind definitions, in a claim of the library, for
example in its `allowed`, and in a structure. Two rules keep this safe. A constant of the library whose arguments don't speak of a step
is passed over: nothing of the user is in it. And what can't be opened counts as a premise, for example the arguments of a variable
`F : Prop → Prop`, the two sides of `=`, or the condition of an `if`. -/
def ownAssumptions (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (stmt : Expr) (what : Name) :
    IO (LocalContext × Array (Expr × Bool)) := do
  for n in recordedRun :: machineStep do
    unless (env.find? n).isSome && !new.contains n do fail s!"the library has no {n}"
  let mut lctx : LocalContext := {}
  let mut found : Array (Expr × Bool) := #[]
  let mut clean : NameSet := {}
  let mut met : Std.HashSet Expr := {}
  let mut todo : Array Expr := #[stmt]
  let mut i := 0
  while !todo.isEmpty do
    i := i + 1
    if i > 20000 then fail s!"the statement of {what} is too long for this check to find its premises"
    let e := bare todo.back!
    todo := todo.pop
    if met.contains (numbered e) then continue
    met := met.insert (numbered e)
    let (speaks, seen) := reaches env machineStep.contains e clean
    if speaks.isNone then
      clean := seen
      continue
    let args := e.getAppArgs
    let mut premises : Array Expr := #[]
    match e.getAppFn with
    | .forallE n d b bi | .lam n d b bi =>
      let x : FVarId := ⟨.num `own i⟩
      if e.isForall then premises := #[d] else todo := todo.push d
      let shownName := if lctx.any (·.userName == n) then n.appendAfter s!"_{i}" else n
      lctx := lctx.mkLocalDecl x shownName d bi
      todo := todo.push (b.instantiate1 (.fvar x))
    | .const h us =>
      if !new.contains h && !args.any fun a => (reaches env machineStep.contains a clean).1.isSome then continue
      if (h == ``ite || h == ``dite) && !new.contains h && args.size ≥ 5 then
        premises := #[args[1]!] ++ args.extract 5 args.size
        todo := todo ++ args.extract 3 5
      else match env.find? h with
      | some (.defnInfo d) => todo := todo.push ((d.value.instantiateLevelParams d.levelParams us).beta args)
      | some (.inductInfo d) =>
        -- An index, such as the right side of `=`, says something that no field shows, and so does what a constructor puts there: for
        -- `a = b` this is `a`. A parameter needs no line of its own: it says only what the fields and these two places show.
        premises := args.extract d.numParams args.size
        for c in d.ctors do
          let some ci := env.find? c | fail s!"{c} is missing"
          let mut field := ci.type.instantiateLevelParams ci.levelParams us
          for a in args.extract 0 d.numParams do field := field.bindingBody!.instantiate1 a
          while field.isForall do
            i := i + 1
            let x : FVarId := ⟨.num `own i⟩
            lctx := lctx.mkLocalDecl x field.bindingName! field.bindingDomain! field.bindingInfo!
            todo := todo.push field.bindingDomain!
            field := field.bindingBody!.instantiate1 (.fvar x)
          premises := premises ++ field.getAppArgs.extract d.numParams field.getAppNumArgs
      | some (.recInfo r) =>
        let some e' := (Kernel.whnf (.ofKernelEnv env) lctx e).toOption | fail s!"the kernel can't open the statement of {what}"
        if e'.getAppFn.isConstOf h then
          -- A case distinction that depends on a variable: it is one of its cases. Not so if a case can use the one before.
          let args := e'.getAppArgs
          let first := r.numParams + r.numMotives
          let again := match env.find? r.getMajorInduct with | some (.inductInfo d) => d.isRec | _ => true
          if again then premises := args
          else
            premises := args.extract 0 first ++ args.extract (first + r.numMinors) args.size
            todo := todo ++ args.extract first (first + r.numMinors)
        else todo := todo.push e'
      | _ => premises := args.push e
    | .proj .. =>
      let some e' := (Kernel.whnf (.ofKernelEnv env) lctx e).toOption | fail s!"the kernel can't open the statement of {what}"
      if e'.getAppFn.isProj then premises := #[e'] else todo := todo.push e'
    | _ => premises := args
    for d in premises do
      let (bad, seen) := reaches env machineStep.contains d clean
      if bad.isNone then clean := seen
      else if !found.any (numbered ·.1 == numbered d) then found := found.push (d, (reaches env (· == recordedRun) d).1.isSome)
  -- `allowed s` beside `allowed s x y` would only be the same once more.
  let more := found.filter fun (d, _) => !found.any fun (d', _) =>
    d.getAppNumArgs < d'.getAppNumArgs && numbered (mkAppN d'.getAppFn (d'.getAppArgs.extract 0 d.getAppNumArgs)) == numbered d
  return (lctx, more)

/-- The library, the library with every constant of the modules `mods` in `dir` sent through a new kernel, and these constants.
`refusal`: the words for a module that imports another one than those and the library. Last: the functions whose Memory.lean, and no other
file, declares `Within`. -/
unsafe def load (dir : System.FilePath) (mods : List Name) (refusal : Name → Name → String) :
    IO (Environment × Kernel.Environment × Std.HashMap Name ConstantInfo × List Name) := do
  let dir ← IO.FS.realPath dir
  let mut imports : Array Import := #[{ module := `CertiFFI.Card.Entry.CallSafety.Claim }, { module := `CertiFFI.Card.Entry.CallSafety.LayoutPlan }]
  let mut new : Std.HashMap Name ConstantInfo := {}
  let mut stated : List Name := []
  let mut home : Std.HashMap Name Name := {}
  for m in mods do
    let (imps, consts) ← constantsIn (modToFilePath dir m "olean")
    for i in imps do
      if mods.contains i.module then continue
      unless roots.contains i.module.getRoot do
        fail (refusal m i.module)
      if ((← IO.FS.realPath (← findOLean i.module)).toString.startsWith (dir.toString ++ "/")) then
        fail s!"{i.module} is not the one of the library"
      unless imports.any (·.module == i.module) do imports := imports.push { module := i.module }
    for (n, ci) in consts do
      if let some first := home[n]? then
        -- Memory.lean is what `memory` writes, so here it is a helper theorem that Lean adds, not a name of the user.
        if first.getString! == "Memory" && m.getString! == "Memory" then
          fail <| s!"{n} is declared twice, in {first} and in {m}. This is a limit of the check and says nothing against your functions: Lean writes the same helper theorem into both files. "
            ++ "In one check, give only one function a Memory.lean. For each other function write the statement and the proof by hand, as in docs/by-hand/examples/copy4_ok"
        fail s!"{n} is declared twice, in {first} and in {m}"
      home := home.insert n m
      new := new.insert n ci
      if n == n.getPrefix ++ `Within && m == n.getPrefix ++ `Memory then stated := n.getPrefix :: stated
  -- The notations of the library, for printing. The user's modules are not among the imports.
  enableInitializersExecution
  let library ← importModules imports {} (loadExts := true)
  return (library, ← library.toKernelEnv.replay new, new, stated)

/-- Whether two constants say the same. Of a theorem only what it says: the kernel checks its proof. -/
def sameConstant : ConstantInfo → ConstantInfo → Bool
  | .defnInfo a, .defnInfo b => a.levelParams == b.levelParams && a.type == b.type && a.value == b.value
  | .thmInfo a, .thmInfo b => a.levelParams == b.levelParams && a.type == b.type
  | .inductInfo a, .inductInfo b => a.levelParams == b.levelParams && a.type == b.type && a.numParams == b.numParams && a.numIndices == b.numIndices && a.ctors == b.ctors
  | .ctorInfo a, .ctorInfo b => a.levelParams == b.levelParams && a.type == b.type && a.induct == b.induct && a.cidx == b.cidx && a.numFields == b.numFields
  | .recInfo a, .recInfo b => a.levelParams == b.levelParams && a.type == b.type
  -- The stand-in for the model of an assumed function has only its type.
  | .axiomInfo a, .defnInfo b => a.levelParams == b.levelParams && a.type == b.type
  | _, _ => false

/-- A file that `check` compiled alone, `own`, against the file of the author in `dir`: each name must say the same in both. For Memory.lean this is the description
of the memory of `fn`, for Model.lean of an assumed function the type of its model. Lean reads these files behind others of the author, and they could give the
text another meaning. -/
unsafe def sameDescription (dir own : System.FilePath) (fn part : String) : IO Unit := do
  let (_, wanted) ← constantsIn own
  let (_, there) ← constantsIn (modToFilePath dir (`OpenDoor ++ .str (.str .anonymous fn) part) "olean")
  let there : Std.HashMap Name ConstantInfo := .ofList there.toList
  let needed := if part == "Memory" then "Mem" else "model"
  unless wanted.any (·.1 == `OpenDoor ++ .str (.str .anonymous fn) needed) do fail s!"the description of the memory of {fn} declares nothing"
  for (n, ci) in wanted do
    let some ci' := there[n]? | fail s!"OpenDoor/{fn}/{part}.lean does not declare {n}, which belongs to its description. Run `memory` again"
    unless sameConstant ci ci' do
      if part == "Model" then fail s!"{n} in OpenDoor/{fn}/Model.lean must be a definition with the type that `memory --assumed` printed"
      fail s!"{n} in OpenDoor/{fn}/Memory.lean does not say what the description says. Something in a file that it imports, such as OpenDoor/{fn}/Paths.lean, changes how Lean reads it. Take it out, or run `paths` again"

/-- What a file in front of a Memory.lean may add to Lean: the kinds of entries that `paths` and `memory` bring. None of them
changes how Lean reads the next file, but for instances, and `helperAdds` looks at these. -/
def harmless : List Name := [
  `Lean.Compiler.LCNF.Specialize.specCacheExt, `Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt, `Lean.Compiler.LCNF.baseExt, `Lean.Compiler.LCNF.ctorLayoutExt,
  `Lean.Compiler.LCNF.impureSigExt, `Lean.Compiler.LCNF.impureTrivialStructureInfoExt, `Lean.Compiler.LCNF.impureTypeExt, `Lean.Compiler.LCNF.monoExt,
  `Lean.Compiler.LCNF.monoTypeExt, `Lean.Compiler.LCNF.trivialStructureInfoExt, `Lean.Compiler.inlineAttrs, `Lean.IR.declMapExt,
  `Lean.Meta.Grind.grindExt, `Lean.Meta.Match.Extension.extension, `Lean.Meta.completionBlackListExt, `Lean.Meta.simpExtension,
  `Lean.auxRecExt, `Lean.declMetaExt, `Lean.declRangeExt, `Lean.deprecatedModuleExt,
  `Lean.exportedAxiomsExt, `Lean.extraModUses, `Lean.metaExt, `Lean.modPkgExt,
  `Lean.namespacesExt, `Lean.noConfusionExt, `Lean.noncomputableExt, `Lean.privateConstKindsExt,
  `Lean.projectionFnInfoExt, `Lean.protectedExt, `Lean.structureExt, `reducibilityCore,
  `Lean.docStringExt, `Lean.moduleDocExt, `Lean.defeqAttr, `Lean.backwardDefeqAttr,
  -- For the functions that a Model.lean defines: recursion, `match`, induction.
  `Lean.sparseCasesOnExt, `recExt, `Lean.Elab.Term.elabAsElim, `Lean.Elab.Structural.eqnInfoExt, `Lean.Elab.WF.eqnInfoExt, `Lean.Linter.lintLogExt, `Lean.Meta.funIndInfoExt]

/-- Refuse a compiled file in front of a Memory.lean that adds something else to Lean, such as a notation, a macro, another name for a constant or an instance.
Lean itself makes an instance `_sizeOf_inst` for each structure. -/
unsafe def helperAdds (dir : System.FilePath) (m : Name) : IO Unit := do
  let file := modToFilePath dir m "olean"
  let mut files := #[file]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let part := level.adjustFileName file
    if ← part.pathExists then files := files.push part
  let place := "/".intercalate (m.components.map (·.toString)) ++ ".lean"
  let only := if m.getString! == "Model" then "definitions and theorems" else "what `paths`, `states` and `memory` write, and theorems"
  for (part, _) in ← readModuleDataParts files do
    for (kind, entries) in part.entries do
      if entries.isEmpty || harmless.contains ((privateToUserName? kind).getD kind) then continue
      if kind == ``Meta.instanceExtension then
        for e in entries do
          let entry : ScopedEnvExtension.Entry Meta.InstanceEntry := unsafeCast e
          let name := match entry with | .global i => i.globalName? | .scoped _ i => i.globalName?
          -- The class is looked up in the same file.
          let type := name.bind fun n => (part.constNames.idxOf? n).bind fun i => part.constants[i]?.map (·.type)
          unless name.any (·.getString! == "_sizeOf_inst") && type.any (·.getForallBody.getAppFn.isConstOf ``SizeOf) do fail s!"{place} declares the instance {name.getD .anonymous}. This file may hold only {only}"
      else fail s!"{place} extends Lean ({kind}). This file may hold only {only}"

/-- `helperAdds` for each file of the author that this Memory.lean imports, also through others. -/
unsafe def beforeMemory (dir : System.FilePath) (memory : Name) : IO Unit := do
  let mut todo := [memory]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let m := todo.head!
    todo := todo.tail
    if seen.contains m then continue
    seen := seen.insert m
    if m != memory then helperAdds dir m
    let (data, _) ← readModuleData (modToFilePath dir m "olean")
    todo := (data.imports.toList.map (·.module)).filter ((`OpenDoor).isPrefixOf ·) ++ todo

/-- The class that a constant with this type is an instance of, if it is one: definitions at the head are opened, `∀` is passed. -/
partial def classOf (library : Environment) (env : Kernel.Environment) (type : Expr) (fuel : Nat := 64) : Option Name :=
  match fuel, type.consumeMData with
  | 0, _ => none
  | fuel + 1, .forallE _ _ b _ => classOf library env b fuel
  | fuel + 1, e => match e.getAppFn with
    | .const n us =>
      if isClass library n then some n
      else match env.find? n with
        | some (.defnInfo d) => classOf library env ((d.value.instantiateLevelParams d.levelParams us).beta e.getAppArgs) fuel
        | _ => none
    | _ => none

/-- Whether two instances of the class can differ: not for `Decidable`, and not for a class that is a proposition. -/
def canDiffer (library : Environment) (c : Name) : Bool :=
  c != ``Decidable && (library.find? c).any fun ci => !ci.type.getForallBody.isProp

/-- What gives a sign, a number or another part of a class a meaning of the author's: an instance that is not one of the library's own instances. Lean
prints such a sign like the ordinary one. `parts`: what is printed or reached, with the name of the constant that it belongs to. An instance of the
author is given by its name, and everything else with the place where it stands. Instances of the classes in `data` are not counted. -/
def ownMeanings (library : Environment) (env : Kernel.Environment) (parts : Array (Name × Expr)) (data : List Name := []) : Array String := Id.run do
  let known := (Meta.instanceExtension.getState library).instanceNames
  let isMeaning (n : Name) : Bool := (env.find? n).any fun ci => (classOf library env ci.type).any fun c => canDiffer library c && !data.contains c
  let mut found := #[]
  for (place, e) in parts do
    for n in e.getUsedConstants do
      if library.contains n then
        -- One of the library's that the author made an instance is not among `known`, and a constructor isn't either.
        unless known.contains n || isMeaning place || !isMeaning n do found := found.push s!"{n} in {place}"
      else if isMeaning n then found := found.push s!"{n}"
      -- An instance can also come out of a proof that there is one, or be bound. Then only its class is named.
      if !isMeaning place && !data.contains n && canDiffer library n && isClass library n then found := found.push s!"{n} in {place}"
  return found.foldl (fun acc x => if acc.contains x then acc else acc.push x) #[]

/-- For printing only: the library with its notations, and the user's names with their types. -/
def withNames (library : Environment) (new : Std.HashMap Name ConstantInfo) : Environment := Id.run do
  let mut full := library
  for (n, ci) in new do
    let decl := Declaration.axiomDecl { name := n, levelParams := ci.levelParams, type := ci.type, isUnsafe := false }
    if let .ok more := full.addDeclCore 0 0 decl none (doCheck := false) then full := more
  return full

def standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The type for `Example.can_hold` as an author can paste it: `(fun x => a) b` reduced, and `++` in the place of the model's own `+++`,
which stands for the same operation and is known only after an `open`. -/
def pasted (env : Environment) (e : Expr) : IO String := do
  let (e, _) ← (Core.betaReduce e).toIO { fileName := "", fileMap := default } { env }
  return (← shown env e).replace " +++" " ++"

/-- Whether all conditions of the statement `stmt` of `result` can hold together: `canHold` is a theorem of the type built here, or
the statement is one of `certifiedNames`. `own`: the statement assumes what some code does; then a proof without these premises is enough, and
"without" is given back. `known`: constants whose axioms were checked before.
Otherwise what shows it, "" if nothing does and that is allowed (`free`). Beside it the wanted type. -/
def conditionsHold (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (full : Environment) (code result canHold : Name)
    (stmt : Expr) (own free : Bool) (known : NameSet) (place : Option Expr := none) (described : Bool := false) :
    IO (String × String × Array String) := do
  if isCertified env new stmt code described then return (if described then "but_assumed" else "certified", "", #[])
  unless (env.find? calledName).isSome && !new.contains calledName do fail s!"the library has no {calledName}"
  let (want, codes, _) ← canHoldType env stmt
  unless codes.map (·.consumeMData) == #[place.elim (mkConst code) (.app (mkConst code))] do
    fail s!"this command can't find all conditions of {result}. The statement must begin with them, and must speak once of a call of {code}, with `Called` or with a claim of the library. An `and` or an `or` around it is refused, because a condition could be hidden there. If you want to show two things, put both into the end of the statement."
  let (less, _, left) ← if own then canHoldType env stmt (fun d => (reaches env machineStep.contains d).1.isSome) else pure (want, #[], #[])
  let text ← pasted full less
  let left ← left.mapM fun (lctx, d) => shown full d lctx
  match (if new.contains canHold then env.find? canHold else none) with
  | none =>
    unless free do
      fail s!"{canHold} is missing. It must show that the conditions of {result} can hold together. If they contradict each other, the theorem says nothing about any call. Add this to Example.lean:\n  theorem can_hold : {text} := fun bad => ...\nIf `runs` applies `result` to your start state, give `bad` the same arguments. If you can't prove it, look for conditions that exclude each other.{if left.isEmpty then "" else s!"\n{text} leaves out what the statement assumes about called functions. If you can prove it with these assumptions, prove that, and `can_hold` follows from it."}{if (behindUser env new stmt).getAppFn.constName? == some (claimNs ++ `Memory.WhenInterrupted) then "\nFor interrupted calls you can hardly prove this. Let `result` be the claim about the run without interruption, for example `Memory.Works`. How to get from there to interrupted calls: docs/by-hand/every-run.md." else ""}"
    return ("", text, #[])
  | some (.thmInfo v) =>
    let whole := sameType env v.type want
    unless whole || own && sameType env v.type less do
      fail s!"{canHold} does not say that the conditions of {result} can hold together. It must have this type: {text}"
    let (_, more) ← below env [canHold] known
    let extra := more.filter fun a => !standard.contains a
    unless extra.isEmpty do fail s!"axioms beyond the standard ones in {canHold}: {extra.toList}"
    return if whole then ("can_hold", text, #[]) else ("without", text, left)
  | some _ => fail s!"{canHold} is not a theorem"

/-- The question of `conditionsHold` alone, for tests: the theorem `result` about `code` and the theorem `canHold` stand in the
modules `mods` of `dir` under any names. Nothing is compared with a program file. `check` never calls this. -/
unsafe def question (dir : System.FilePath) (mods : List Name) (code result canHold : Name) : IO Json := do
  let (library, env, new, _) ← load dir mods fun m i => s!"{m} imports {i}, which is not of the library and not in the list"
  let some (.thmInfo v) := (if new.contains result then env.find? result else none) | fail s!"{result} is missing, or it is not a theorem"
  if v.type.getUsedConstants.contains (claimNs ++ `Anywhere) then fail s!"{result} speaks of every load address. This command does not know that form, `check` does"
  let (known, axioms) ← below env [result]
  let extra := axioms.filter fun a => !standard.contains a
  unless extra.isEmpty do fail s!"axioms beyond the standard ones in {result}: {extra.toList}"
  let (_, own) ← ownAssumptions env new v.type result
  let (by', want, left) ← conditionsHold env new (withNames library new) code result canHold v.type (!own.isEmpty) false known
  return .mkObj [("shown_by", toJson by'), ("wanted", toJson want), ("left_out", toJson left), ("own", toJson own.size)]

/-- What `ownAssumptions` finds in the theorem `result` alone, for tests. `check` never calls this. -/
unsafe def assumptionsOf (dir : System.FilePath) (mods : List Name) (result : Name) : IO Json := do
  let (library, env, new, _) ← load dir mods fun m i => s!"{m} imports {i}, which is not of the library and not in the list"
  let some (.thmInfo v) := (if new.contains result then env.find? result else none) | fail s!"{result} is missing, or it is not a theorem"
  if v.type.getUsedConstants.contains (claimNs ++ `Anywhere) then fail s!"{result} speaks of every load address. This command does not know that form, `check` does"
  let (lctx, own) ← ownAssumptions env new v.type result
  let full := withNames library new
  return .mkObj [("own", toJson (← own.mapM fun (d, recorded) => do
    return Json.mkObj [("premise", toJson (← shown full d lctx)), ("recorded", toJson recorded)]))]

/-! ### A file that Linux may load at any address

`result` must be `Claim.Anywhere fun base => C ...`: directly one claim of the library about `code base`, and `base` stands nowhere else.
Two parts of `Memory.Works` and `Memory.WorksSigned` are the author's own conditions, `allowed` and `stack`, and both could look at the program counter. So
`allowed` may use the state only for the registers x0 to x7, `stack` must be a number, and `Memory.byArguments` looks at the other parts. The example must be small,
`Memory.Small`: otherwise a claim could ask for so much memory that hardly any load address is left. -/

def movableClaims : List Name := [`Scalar, `Exact, `Frame, `FrameSigned, `Memory.Works, `Memory.WorksSigned].map (claimNs ++ ·)

/-- The load address for which `Example.can_hold` shows that the conditions can hold. The author can't choose it. -/
def exampleBase : Expr := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 64) (mkRawNatLit 0x10000000)

/-- An expression opened until it is `count` times `fun`: marks, `let` and definitions of the user at its head are removed. -/
def lambdas (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (what : String) (count : Nat) (e : Expr) : IO Expr := do
  let mut e := bare e
  for _ in [0:1000] do
    if e.getNumHeadLambdas ≥ count then return e
    let some h := e.getAppFn.constName? | break
    unless new.contains h do break
    let some more := unfoldOnce env e | break
    e := bare more
  fail s!"{what} must be written as `fun`, with all its arguments"

def number (env : Kernel.Environment) (e : Expr) : Option Nat := do
  guard (!e.hasLooseBVars && !e.hasFVar)
  match (Kernel.whnf (.ofKernelEnv env) {} e).toOption with
  | some (.lit (.natVal n)) => some n
  | some (.const ``Nat.zero _) => some 0
  | _ => none

/-- Refuse unless `e` uses the state `s` only as `Claim.arg bits s r` with r from 0 to 7. Definitions of the user that get `s` are opened. -/
partial def argumentsOnly (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (what : String) (s : FVarId) (e : Expr) (left : Nat := 1000) :
    IO Unit := do
  let go e := argumentsOnly env new what s e left
  let no {α : Type} : IO α := fail s!"{what} may use the state only as `Claim.arg bits s r` with a number r from 0 to 7, for a file that is loaded at any address"
  unless e.containsFVar s do return
  match e with
  | .mdata _ b | .proj _ _ b => go b
  | .lam _ d b _ | .forallE _ d b _ => go d; go b
  | .letE _ t v b _ => go t; go v; go b
  | .app .. =>
    let args := e.getAppArgs
    if e.getAppFn.isConstOf (claimNs ++ `arg) then
      if let #[bits, state, r] := args then
        if state.consumeMData == .fvar s && !bits.containsFVar s && (number env r).any (· ≤ 7) then return
      no
    if e.isHeadBetaTarget then return ← go e.headBeta
    if let some h := e.getAppFn.constName? then
      if new.contains h then
        if left == 0 then fail s!"{what} has too many definitions behind each other"
        -- A theorem or a constructor can't be opened. Then its arguments are looked at below, as for a word of the library: `s` itself is still refused.
        if let some more := unfoldOnce env e then return ← argumentsOnly env new what s more.headBeta (left - 1)
    go e.getAppFn
    for a in args do go a
  | _ => no

def checkKernelBool (env : Kernel.Environment) (declName : Name) (test : Expr) (why : String) : IO Unit := do
  let bool := mkConst ``Bool
  let yes := mkConst ``true
  let type := mkApp3 (mkConst ``Eq [1]) bool test yes
  let value := mkApp2 (mkConst ``Eq.refl [1]) bool yes
  unless (env.addDeclCore 0 0 (.thmDecl { name := declName, levelParams := [], type, value }) none).toBool do
    fail why

def checkKernelBoolBase (env : Kernel.Environment) (declName : Name) (test : Expr) (why : String) : IO Unit := do
  let bool := mkConst ``Bool
  let yes := mkConst ``true
  let long := mkApp (mkConst ``BitVec) (mkRawNatLit 64)
  let type := mkForall `base .default long (mkApp3 (mkConst ``Eq [1]) bool test yes)
  let value := mkLambda `base .default long (mkApp2 (mkConst ``Eq.refl [1]) bool yes)
  unless (env.addDeclCore 0 0 (.thmDecl { name := declName, levelParams := [], type, value }) none).toBool do
    fail why

/-- The claim of the library behind `Claim.Anywhere`, and the statement whose conditions the example must meet: that for one load address, with `Small`
(or `SmallWith` when constants are given) in the place of `allowed`. `others`: the codes that the list of called codes may name, each compared with the
program file. `need`: those that it must name. -/
def behindAnywhere (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (code : Name)
    (address count : Nat) (wanted : List Bytes) (stmt : Expr) (what : Name) (others need : List Name := []) : IO (Name × Expr) := do
  let anywhere := claimNs ++ `Anywhere
  let library (n : Name) := !new.contains n && (env.find? n).isSome
  if wanted.isEmpty then
    unless library anywhere && library (claimNs ++ `Memory.byArguments) && library (claimNs ++ `Memory.Small) do fail s!"the library has no {anywhere}"
    let form := s!"Linux may load this file at any address. So {what} must be written as `Claim.Anywhere fun base => ...`, and directly behind it one of the claims {movableClaims} about `{code} base`"
    let .app (.const outer _) inner := stmt.consumeMData | fail form
    let .lam _ _ body _ := inner.consumeMData | fail form
    unless outer == anywhere do fail form
    let body := body.consumeMData
    let some head := body.getAppFn.constName? | fail form
    unless movableClaims.contains head && library head do fail form
    let names := params env head
    let args := body.getAppArgs
    unless names.size == args.size do fail form
    let arg (n : Name) : Option Expr := (names.idxOf? n).bind (args[·]?)
    let some at' := names.idxOf? `f | fail form
    unless args[at']!.consumeMData == .app (mkConst code) (.bvar 0) do fail form
    if !need.isEmpty && !names.contains `reaches then
      fail s!"{head} has no list of called codes, so the statement of {what} can't name the functions that it calls"
    if names.contains `reaches then
      let some items := (arg `reaches).bind listItemsPlain | fail s!"in {what}, write the list of called codes out in place: [A.code base, B.code base], or []"
      let mut named : List Name := []
      for x in items do
        let some c := match x.consumeMData with
            | .app g b => if b.consumeMData == .bvar 0 then g.consumeMData.constName? else none
            | _ => none
          | fail s!"in {what}, write each called code as `NAME.code base`, with the bound load address itself. It is {x}"
        unless others.contains c && c != code do
          fail s!"in {what}, the list of called codes names {c}. It may name only the code of a function that is given with --callee, and not the function's own"
        if named.contains c then fail s!"in {what}, the list of called codes names {c} twice"
        named := c :: named
      for c in need do
        unless named.contains c do fail s!"the list of called codes in {what} leaves out {c}, which the function reaches"
    for (n, x) in names.zip args do
      if n == `f || n == `reaches then continue      -- Both are fixed above.
      if x.hasLooseBVars then
        let too := if others.isEmpty then "" else " and in the list of called codes"
        fail s!"in {what}, the load address may stand only in `{code} base`{too}. It stands in `{n}`, too"
      -- No second code, neither here nor behind a definition of the user.
      let mut used := x.getUsedConstants
      for c in reached new x do
        if let some ci := new[c]? then used := used ++ ci.type.getUsedConstants ++ (ci.value? (allowOpaque := true)).elim #[] (·.getUsedConstants)
      for m in used do
        let some ci := env.find? m | fail s!"unknown constant {m}"
        if m == code || others.contains m || (claimNs ++ `Code).isPrefixOf m || !new.contains m && (← isCode env ci.type) then
          fail s!"in {what}, `{n}` speaks of a code ({m}). For a file that is loaded at any address only the claim itself may"
    let most := 2^23
    if [claimNs ++ `Frame, claimNs ++ `FrameSigned].contains head then
      unless ((arg `frame).bind (number env)).any (· ≤ most) do fail s!"in {what}, `frame` must be a number of at most {most}"
    if [claimNs ++ `Memory.Works, claimNs ++ `Memory.WorksSigned].contains head then
      let some [allowed, stack, blocks, arrays, inputs] := [`allowed, `stack, `blocks, `arrays, `inputs].mapM arg | fail form
      let .lam _ _ b _ ← lambdas env new s!"`allowed` in {what}" 1 allowed | fail form
      let s : FVarId := ⟨`state⟩
      argumentsOnly env new s!"`allowed` in {what}" s (b.instantiate1 (.fvar s))
      let .lam _ _ (.lam _ _ (.lam _ _ room _) _) _ ← lambdas env new s!"`stack` in {what}" 3 stack | fail form
      unless (number env room).isSome do fail s!"`stack` in {what} must be a number for a file that is loaded at any address"
      let test := mkApp3 (mkConst (claimNs ++ `Memory.byArguments)) blocks arrays inputs
      let bool := mkConst ``Bool
      let yes := mkConst ``true
      let type := mkApp3 (mkConst ``Eq [1]) bool test yes
      let value := mkApp2 (mkConst ``Eq.refl [1]) bool yes
      unless (env.addDeclCore 0 0 (.thmDecl { name := `OpenDoorArguments, levelParams := [], type, value }) none).toBool do
        fail s!"{what}: for a file that is loaded at any address, `inputs`, `blocks` and `arrays` may name only the registers x0 to x7, at most 64 blocks and arrays are allowed, the `parts` of a block must lie inside it, in order and without overlap, each at a multiple of its size (1, 2, 4 or 8 bytes), and every pointer or length in memory must be one of the `parts` of a declared block that is read, or the length may be the first element of its own array (Claim.Memory.byArguments)"
      let small := mkApp4 (mkConst (claimNs ++ `Memory.Small)) blocks arrays allowed stack
      let some place := names.idxOf? `allowed | fail form
      return (head, mkAppN body.getAppFn (args.set! place small) |>.instantiate1 exampleBase)
    return (head, body.instantiate1 exampleBase)
  else
    -- File at any address WITH constants: directly behind `Claim.Anywhere` only `Memory.WorksWith`.
    let memory (n : Name) := mkConst (claimNs ++ `Memory ++ n)
    for req in [anywhere, worksWith, claimNs ++ `Memory.Constant, claimNs ++ `Memory.Constant.mk, claimNs ++ `Memory.Constant.at_,
        claimNs ++ `Memory.Assumed, claimNs ++ `Memory.constantsSound, claimNs ++ `Memory.outsideInFile,
        claimNs ++ `Memory.Works.headerSound, claimNs ++ `Memory.alignedFor, claimNs ++ `Memory.ArrayArg.anyAddress,
        claimNs ++ `Memory.byArguments, claimNs ++ `Memory.SmallWith] do
      unless library req do fail s!"the library has no {req}. Import CertiFFI.Card.Entry.CallSafety.AnywhereConstants"
    let form := s!"Linux may load this file at any address, and --constant was given. So {what} must be written as `Claim.Anywhere fun base => {worksWith} [] base [...] ({code} base) [] ...`, with `Memory.WorksWith` directly behind `Claim.Anywhere`"
    let .app (.const outer _) inner := stmt.consumeMData | fail form
    let .lam _ _ body _ := inner.consumeMData | fail form
    unless outer == anywhere do fail form
    let body := body.consumeMData
    let some head := body.getAppFn.constName? | fail form
    unless head == worksWith && library head do fail form
    let names := params env worksWith
    let args := body.getAppArgs
    unless names.extract 0 5 == #[`assumed, `base, `data, `f, `reaches] && names.size == args.size do
      fail s!"judge.lean does not know this form of {worksWith}"
    let arg (n : Name) : Option Expr := (names.idxOf? n).bind (args[·]?)
    unless (listItems args[0]!).any (·.isEmpty) do
      fail s!"the statement of {what} assumes something about called functions. Its first argument must be the empty list, written []"
    unless args[1]!.consumeMData == .bvar 0 do
      fail s!"in {what}, the second argument of WorksWith must be the bound load address `base` itself"
    unless args[3]!.consumeMData == .app (mkConst code) (.bvar 0) do
      fail s!"in {what}, the code argument of WorksWith must be `{code} base`"
    unless (listItems args[4]!).any (·.isEmpty) do
      fail s!"in {what}, the list of called codes must be `[]` for a file that is loaded at any address"
    unless wanted.length ≤ 16 do
      fail s!"{what}: {wanted.length} constants were given with --constant. For a file that is loaded at any address at most 16 constants are allowed (Claim.Memory.SmallWith)"
    if args[2]!.hasLooseBVars then
      fail s!"in {what}, the load address `base` may not stand in the list of constants `data`"
    let some items := listItems args[2]! | fail s!"in {what}, write the list of constants out in place: [A, B]"
    unless items.length == wanted.length do
      fail s!"{what} names {items.length} constants, and {wanted.length} are given with --constant. Give each one that the statement names, once and in its order"
    let bits (w n : Nat) := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit w) (mkRawNatLit n)
    let list (type : Expr) (es : List Expr) := es.foldr (fun e l => mkApp3 (mkConst ``List.cons [0]) type e l) (mkApp (mkConst ``List.nil [0]) type)
    let built := wanted.map fun (at', raw) =>
      mkApp2 (memory `Constant.mk) (mkRawNatLit at') (list (mkApp (mkConst ``BitVec) (mkRawNatLit 8)) (raw.map (bits 8)))
    for ((item, own), (at', raw)) in (items.zip built).zip wanted do
      unless sameType env (mkApp (memory `Constant.at_) item) (mkRawNatLit at') do
        fail s!"a constant in {what} has another distance than the one given with --constant, {hexadecimal at'} (the address that `readelf -sW` prints, without the load address). Give them in the order of the statement"
      unless sameType env item own do
        fail s!"the {raw.length} bytes at {hexadecimal at'} in {what} and in the program file differ"
    let dataBuilt := list (memory `Constant) built
    -- Check no `base`, no code, and none of `aboutConstants` or `Claim.Library` in any other argument (nor in `data`).
    for (n, x) in names.zip args do
      if [`assumed, `base, `f, `reaches].contains n then continue
      if x.hasLooseBVars then
        fail s!"in {what}, the load address may stand only as the second argument of WorksWith and in `{code} base`. It stands in `{n}`, too"
      let mut used := x.getUsedConstants
      for c in reached new x do
        if let some ci := new[c]? then used := used ++ ci.type.getUsedConstants ++ (ci.value? (allowOpaque := true)).elim #[] (·.getUsedConstants)
      for m in used do
        let some ci := env.find? m | fail s!"unknown constant {m}"
        if m == code || (claimNs ++ `Code).isPrefixOf m || !new.contains m && (← isCode env ci.type) then
          fail s!"in {what}, `{n}` speaks of a code ({m}). For a file that is loaded at any address only the claim itself may"
      if let (some bad, _) := reaches env (fun m => aboutConstants.contains m || m == libraryEnd || libraryNs.isPrefixOf m) x then
        fail s!"in {what}, `{n}` uses {bad} beside the list of constants. Only the bytes in that list are compared"
    let some [blocks, arrays, inputs, meet, kept, answer, results, allowed, stack, steps, value] :=
      [`blocks, `arrays, `inputs, `meet, `kept, `answer, `results, `allowed, `stack, `steps, `value].mapM arg | fail form
    -- `allowed`, `value`, `steps` may inspect `s` only through `Claim.arg bits s r` with r ≤ 7; `stack` must be a constant number.
    let .lam _ _ b _ ← lambdas env new s!"`allowed` in {what}" 1 allowed | fail form
    let sA : FVarId := ⟨`state⟩
    argumentsOnly env new s!"`allowed` in {what}" sA (b.instantiate1 (.fvar sA))
    let .lam _ _ (.lam _ _ (.lam _ _ room _) _) _ ← lambdas env new s!"`stack` in {what}" 3 stack | fail form
    let some stackNum := number env room | fail s!"`stack` in {what} must be a number for a file that is loaded at any address"
    let .lam _ _ vb _ ← lambdas env new s!"`value` in {what}" 1 value | fail form
    let sV : FVarId := ⟨`stateValue⟩
    argumentsOnly env new s!"`value` in {what}" sV (vb.instantiate1 (.fvar sV))
    let mut st := bare steps
    for _ in [0:1000] do
      let some h := st.getAppFn.constName? | break
      unless new.contains h do break
      let some more := unfoldOnce env st | break
      st := bare more
    match st.getAppFnArgs with
    | (``Option.none, #[_]) => pure ()
    | (``Option.some, #[_, k]) =>
      let .lam _ _ sb _ ← lambdas env new s!"`steps` in {what}" 1 k | fail form
      let sK : FVarId := ⟨`stateSteps⟩
      argumentsOnly env new s!"`steps` in {what}" sK (sb.instantiate1 (.fvar sK))
    | _ => fail s!"`steps` in {what} must be `none` or `some (fun ...)` for a file that is loaded at any address"
    -- Kernel checks matching CertifiedWith and Anywhere: constantsSound, outsideInFile, dataAligned, byArguments, headerSound, alignedFor.
    checkKernelBool env `OpenDoorConstantsSound (mkApp (memory `constantsSound) dataBuilt)
      s!"{what}: the constants fail Claim.Memory.constantsSound (empty, at distance 0, ending above 2^54, or disagreeing where they overlap)"
    let nat := mkConst ``Nat
    let pairTy := mkApp2 (mkConst ``Prod [0, 0]) nat nat
    let codeList := list pairTy [mkApp4 (mkConst ``Prod.mk [0, 0]) nat nat (mkRawNatLit address) (mkRawNatLit count)]
    checkKernelBool env `OpenDoorOutsideInFile (mkApp2 (memory `outsideInFile) dataBuilt codeList)
      s!"{what}: a constant shares bytes with the code of {code} (Claim.Memory.outsideInFile)"
    let isEmp := mkApp2 (mkConst ``List.isEmpty [0]) (memory `Constant) dataBuilt
    let anyAddr := mkApp3 (mkConst ``List.any [0]) (memory `ArrayArg) arrays (mkConst (claimNs ++ `Memory.ArrayArg.anyAddress))
    checkKernelBool env `OpenDoorDataAligned (mkApp2 (mkConst ``or) isEmp (mkApp (mkConst ``not) anyAddr))
      s!"{what}: an array at any address (ArrayArg.anyAddress) is not allowed beside a constant (dataAligned)"
    checkKernelBool env `OpenDoorArguments (mkApp3 (memory `byArguments) blocks arrays inputs)
      s!"{what}: for a file that is loaded at any address, `inputs`, `blocks` and `arrays` may name only the registers x0 to x7, at most 64 blocks and arrays are allowed, the `parts` of a block must lie inside it, in order and without overlap, each at a multiple of its size (1, 2, 4 or 8 bytes), and every pointer or length in memory must be one of the `parts` of a declared block that is read, or the length may be the first element of its own array (Claim.Memory.byArguments)"
    checkKernelBool env `OpenDoorHeaderSound (mkAppN (memory `Works.headerSound) #[blocks, arrays, inputs, meet, kept, answer, results, mkRawNatLit stackNum])
      s!"{what}: the header fails Claim.Memory.Works.headerSound (check blocks, arrays, inputs, meet, stack alignment/bound, kept, answer, results)"
    checkKernelBoolBase env `OpenDoorAligned (mkApp2 (memory `alignedFor) arrays (.app (mkConst code) (.bvar 0)))
      s!"{what}: the alignments of {code} fail Claim.Memory.alignedFor (with --constant, every access must have its natural alignment; do not use --any-address)"
    -- Verify whole statement equals the canonical statement built from the program file.
    let canonArgs := #[mkApp (mkConst ``List.nil [0]) (memory `Assumed), .bvar 0, dataBuilt, .app (mkConst code) (.bvar 0),
      mkApp (mkConst ``List.nil [0]) (mkConst (claimNs ++ `Code))] ++ args.extract 5 args.size
    let canonStmt := mkApp (mkConst anywhere) (mkLambda `base .default (mkApp (mkConst ``BitVec) (mkRawNatLit 64)) (mkAppN (mkConst worksWith) canonArgs))
    unless sameType env stmt canonStmt do
      fail s!"the statement of {what} is not the claim that judge.lean builds from the program file"
    let smallWith := mkAppN (memory `SmallWith) #[args[2]!, .app (mkConst code) (.bvar 0), blocks, arrays, allowed, stack]
    let some place := names.idxOf? `allowed | fail form
    return (worksWith, (mkAppN body.getAppFn (args.set! place smallWith)).instantiate1 exampleBase)

/-- For tests: what `sameCode` and `behindAnywhere` say about the definitions `names`, which need no proof. A name with the type of a code or a
function to it is compared with the words given, any other is a statement about `code`. `STATEMENT+THEOREM`: the theorem shows a call that meets the
conditions. `check` never calls this. -/
unsafe def anywhereForms (dir : System.FilePath) (mods : List Name) (address : Nat) (words widths : List Nat) (code : Name)
    (names : List String) (constants : List Bytes := []) (callees : List (Name × Option Name) := []) : IO Json := do
  let (library, env, new, _) ← load dir mods fun m i => s!"{m} imports {i}, which is not of the library and not in the list"
  let codes := callees.map (·.1)
  let mut out := #[]
  for asked in names do
    let n := (asked.splitOn "+").head!.toName
    let some ci := new[n]? | fail s!"{n} is missing"
    let isStatement := ci.type == .sort 0
    let said ← try
        if isStatement then
          for (own, stmt) in callees do
            if let some c := stmt then
              let some e := new[c]?.bind (·.value?) | fail s!"{c} is missing, or it has no value"
              _ ← behindAnywhere env new own 0 0 [] e c codes
          let some e := ci.value? | fail s!"{n} has no value"
          let (head, one) ← behindAnywhere env new code address words.length constants e n codes codes
          if let [_, example'] := asked.splitOn "+" then
            _ ← conditionsHold env new (withNames library new) code n example'.toName one false false {} exampleBase
          pure s!"accepted: {head}"
        else
          sameCode env n address words widths true
          pure "accepted"
      catch e => pure s!"refused: {e}"
    out := out.push (Json.mkObj [("name", toJson asked), ("said", toJson said)])
  return .arr out

unsafe def judge (name : String) (dir : System.FilePath) (address : Nat) (words widths : List Nat)
    (callees : List Callee) (library' : List Assumption := []) (followed : List Followed := []) (moved : Bool := false) (constants : List Bytes := []) (described : List Described := []) (further : List (String × List String) := []) : IO Json := do
  let ns := `OpenDoor ++ Name.mkSimple name
  let more (n : Name) := (further.filter fun (f, _) => `OpenDoor ++ Name.mkSimple f == n).flatMap fun (_, parts) => parts.map (n ++ Name.mkSimple ·)
  let four (n : Name) := [n, n ++ `Paths, n ++ `Memory] ++ more n ++ [n ++ `Proof, n ++ `Example]
  let others := callees.map fun c => `OpenDoor ++ Name.mkSimple c.1
  let two (n : Name) := [n, n ++ `Paths]
  -- Memory.lean is written by the command `memory` and need not be there.
  let mods ← (((callees.zip others).flatMap fun (c, o) => if c.2.2.2.2 then four o else two o) ++ four ns).filterM fun n => do
    if n.getString! == "Memory" then (modToFilePath dir n "olean").pathExists else return true
  let mods := (described.flatMap fun (n, _) => [`OpenDoor ++ Name.mkSimple n ++ `Memory, `OpenDoor ++ Name.mkSimple n ++ `Model]) ++ mods
  let (library, env, new, stated) ← load dir mods fun m i =>
    if !described.isEmpty then s!"{m} imports {i}. Allowed are the library, {ns}, its Paths, Memory, Proof and further files, and Memory and Model of each function given with --assumed" else
    if callees.isEmpty then s!"{m} imports {i}. Allowed are the library, {ns}, and its Paths, Memory, Proof and further files" else
      s!"{m} imports {i}. Allowed are the library, {ns}, its Paths, Memory, Proof, Example and further files, and the same of each callee given"
  let code := ns ++ `code
  unless callees.isEmpty do
    if let some n := (unsorted env)[0]? then
      fail s!"judge.lean does not know {n}, a proposition of the library about a code f: sort it into withCallees or notWithCallees"
  sameCode env code address words widths moved
  for (c, other) in callees.zip others do
    sameCode env (other ++ `code) c.2.1 c.2.2.1 c.2.2.2.1 moved
  let compared := code :: others.map (· ++ `code)
  let theoremAt (n : Name) : IO TheoremVal := do
    let some (.thmInfo v) := (if new.contains n then env.find? n else none) | fail s!"{n} is missing, or it is not a theorem"
    return v
  let mut full := withNames library new
  -- `runs` must have no condition (also behind a definition of the user, and also `¬ P`), and must use `result`.
  let checkOne (n : Name) : IO (TheoremVal × TheoremVal × Array Name × NameSet) := do
    let result ← theoremAt (n ++ `result)
    let runs ← theoremAt (n ++ `Example.runs)
    let some plain := (Kernel.whnf (.ofKernelEnv env) {} runs.type).toOption | fail s!"the kernel can't read the type of {runs.name}"
    if plain.isForall then fail s!"{runs.name} still has a condition"
    let (seen, axioms) ← below env [runs.name]
    unless seen.contains result.name do fail s!"{runs.name} does not use {result.name}"
    let extra := axioms.filter fun a => !standard.contains a
    unless extra.isEmpty do
      fail (if n == ns then s!"axioms beyond the standard ones: {extra.toList}" else s!"axioms beyond the standard ones in {runs.name}: {extra.toList}")
    return (result, runs, axioms, seen)
  let printing := full
  let holds (n : Name) (stmt : Expr) (own free : Bool) (known : NameSet) := conditionsHold env new printing (n ++ `code) (n ++ `result) (n ++ `Example.can_hold) stmt own free known none (!described.isEmpty)
  -- Memory.lean states `Within` if the function stores a position. The claim counts positions modulo 2^64 only, so without
  -- this second statement a model with a position 2^64 / size too far would do. check.py has compared Memory.lean with what
  -- `memory` writes, so its `Claim M` and `Within M` have the same model and the same conditions. `result` must be, as written,
  -- `Works ... (value M')`, so that the reader sees M'. The kernel compares M' with the M of `position`, and `result` with
  -- `Claim M'`. It must never compare `Claim M'` with `Claim M` instead: `value` counts modulo 2^64, too, so for a model that
  -- stores a fixed position the kernel computes that 2^61 elements of 8 bytes are 0 bytes, and the two are the same for it.
  let position (n : Name) (stmt : Expr) : IO (Option TheoremVal) := do
    unless stated.contains n do return none
    -- `memory` writes `Claim` with `Memory.Works` only, so no claim for vector registers can be compared with it. Said here by name.
    if let some head := (behindUser env new stmt).getAppFn.constName? then
      if vectorNames.contains head then
        fail s!"{n ++ `result} states {head}, a claim for functions with vector registers, and the description of this function has a field with `position`. Positions can be checked only with Memory.Works so far. This is a limit of the check and says nothing about your proof"
    let some (.thmInfo p) := new[n ++ `position]?
      | fail s!"{n ++ `position} is missing, or it is not a theorem. The function stores a position, and the claim in `result` counts positions modulo 2^64 only. Prove beside it: theorem position : Within model := within ..."
    let .app within model := p.type.consumeMData | fail s!"{p.name} must be `Within model`, about the model of {n ++ `result}. It is {p.type}"
    unless within.consumeMData == mkConst (n ++ `Within) do
      fail s!"{p.name} must be `Within model`, about the model of {n ++ `result}. It is {p.type}"
    let written := bare stmt
    let same := written.getAppFn.isConstOf (claimNs ++ `Memory.Works) && match written.getAppArgs.back?.map bare with
      | some (.app value own) =>
        value.consumeMData == mkConst (n ++ `value) && sameType env own model && sameType env stmt (mkApp (mkConst (n ++ `Claim)) own)
      | _ => false
    unless same do
      fail s!"{n ++ `result} must be the statement that `memory` printed, for the model of {n ++ `position}. The function stores a position, so the two theorems must speak of the same model and the same calls. Write `value M` in `result` and `Within M` in `position`, with the same M, and change nothing else in the printed statement. If the call needs one more condition, write it in the description with `requires` and run `memory` again"
    let (_, more) ← below env [p.name]
    let extra := more.filter fun a => !standard.contains a
    unless extra.isEmpty do fail s!"axioms beyond the standard ones in {p.name}: {extra.toList}"
    return some p
  -- With callees a statement must have one form: premises that are propositions, then a claim of the library whose
  -- code `f` is the function's own and whose `reaches` is a list, written out, of compared codes. Anything else
  -- (a wrapper of Init such as Implies, a let, a code of other origin) is refused, not guessed at.
  -- For the function itself the claim must have a list of called codes, and every callee must be in it.
  let shape (stmt : Expr) (own : Name) (what : Name) (need : List Name := []) : IO (Array Expr × Expr × Name) := do
    let (assumed, body) ← premises env new stmt
    let some head := body.getAppFn.constName? | fail s!"the statement of {what} is not a claim of the library, after its premises"
    -- With an assumed callee the example is the library's `Satisfiable` of the claim in `result`, and only these three have it.
    let few := !need.isEmpty && callees.any (!·.2.2.2.2)
    if few && !([`Scalar, `Calls, `ArrayCalls].map (claimNs ++ ·)).contains head then
      fail s!"with --assumed, the statement of {what} must be one of Scalar, Calls and ArrayCalls, after its premises. Here it is {head}. This is a limit of the check and says nothing about your proof. If you can prove the called function, use --callee: there nine claims are possible, see chapter 11 of the handbook."
    unless withCallees.contains head && !new.contains head && (env.find? head).isSome do
      let beside := if head == claimNs ++ `Memory.EveryRun || head == claimNs ++ `Memory.WhenInterrupted then
        " Make Memory.Works the statement of `result`, and prove this one from it as a second theorem."
        else if head == claimNs ++ `Memory.EveryRunVector then
          " Make Memory.WorksVector the statement of `result`, and prove this one from it as a second theorem." else ""
      fail s!"with --callee, the statement of {what} must be one of Scalar, Calls, ArrayCalls, Memory.Works, Memory.WorksSigned, Memory.Chained, Memory.Certified, Memory.WorksVector and Memory.CertifiedVector. It is {head}.{beside}"
    let names := params env head
    let args := body.getAppArgs
    let arg (n : Name) : Option Expr := (names.idxOf? n).bind (args[·]?)
    unless (arg `f).map (·.consumeMData) == some (mkConst own) do
      fail s!"the claim in {what} must be about {own} itself, written as that name"
    if !need.isEmpty && !names.contains `reaches then
      fail s!"{head} has no list of called codes, so the statement of {what} can't name the functions that it calls"
    if names.contains `reaches then
      let some items := (arg `reaches).bind listItems | fail s!"in {what}, write the list of called codes out in place: [A.code, B.code]"
      for x in items do
        unless compared.any (mkConst · == x.consumeMData) && x.consumeMData != mkConst own do
          fail s!"in {what}, the called code {x} is not one compared with the program file"
      for c in need do
        unless items.any (·.consumeMData == mkConst c) do
          fail s!"the list of called codes in {what} leaves out {c}, which the function reaches"
    return (assumed, body, head)
  let codesOK := codesOK env new compared
  -- Each callee is checked as a function of its own first.
  let mut calleeStatements := #[]
  let mut calleeHolds : Array (String × String × Array String) := #[]
  let mut owns : Array (Name × LocalContext × Array (Expr × Bool)) := #[]
  let mut positions : Array TheoremVal := #[]
  let codes := others.map (· ++ `code)
  for (c, other) in callees.zip others do
    unless c.2.2.2.2 do continue
    let (r, _, _, known) ← checkOne other
    if moved && stated.contains other then
      fail s!"{other} stores a position. That is not supported yet for a file that is loaded at any address"
    if !constants.isEmpty then
      let (pre, _) ← premises env new r.type
      unless pre.isEmpty do fail s!"the statement of {r.name} has premises. A callee given with --callee must be proved without them; give it with --assumed"
    let (head, calleeTarget) ← if moved then
        behindAnywhere env new (other ++ `code) c.2.1 c.2.2.1.length [] r.type r.name codes
      else if !constants.isEmpty && (behindUser env new r.type).getAppFn.constName? == some certifiedWith then do
        constantsShape env new (other ++ `code) constants r.type r.name (compared := compared) (exact := false)
        pure (certifiedWith, r.type)
      else do
        let (assumed, _, head) ← shape r.type (other ++ `code) r.name
        unless assumed.isEmpty do fail s!"the statement of {r.name} has premises. A callee given with --callee must be proved without them; give it with --assumed"
        pure (head, r.type)
    if head != certifiedWith then
      codesOK r.type r.name
      noConstants env r.type r.name
    let (lctx, own) ← ownAssumptions env new r.type r.name
    if moved && !own.isEmpty then
      fail s!"{r.name} assumes what some code does. That is not supported yet for a file that is loaded at any address"
    owns := owns.push (r.name, lctx, own)
    calleeHolds := calleeHolds.push (← if moved then
        conditionsHold env new printing (other ++ `code) r.name (other ++ `Example.can_hold) calleeTarget false false known exampleBase
      else
        holds other r.type (!own.isEmpty) false known)
    if let some p ← position other r.type then positions := positions.push p
    calleeStatements := calleeStatements.push (r.name, r.type, head)
  let result ← theoremAt (ns ++ `result)
  if callees.all (·.2.2.2.2) then
    let _ ← theoremAt (ns ++ `Example.runs)
  if moved && stated.contains ns then fail s!"{ns} stores a position. That is not supported yet for a file that is loaded at any address"
  let behind ← if moved then some <$> behindAnywhere env new code address words.length constants result.type result.name codes codes else pure none
  if let some p ← position ns result.type then positions := positions.push p
  if constants.isEmpty && described.isEmpty then noConstants env result.type result.name else if !moved then constantsShape env new code constants result.type result.name described compared (others.map (· ++ `code)) true
  -- An assumed library function never goes unnoticed. `CertifiedWith` itself uses `EndedLibrary`; its arguments were read above.
  if library'.isEmpty && constants.isEmpty && described.isEmpty then
    if let (some n, _) := reaches env (fun n => n == libraryEnd || libraryNs.isPrefixOf n) result.type then
      fail s!"the statement of {result.name} uses names from Claim.Library ({n}). If it assumes something about memcpy, memset or memcmp, give each one, for example: --library memcpy. If the function calls none of them, write the statement without these names"
  unless result.type.getUsedConstants.contains code || !library'.isEmpty || !constants.isEmpty || !described.isEmpty do fail s!"the statement of {result.name} does not mention {code}"
  codesOK result.type result.name
  let part ← if library'.isEmpty then pure { lctx := {}, found := #[], machine := #[] } else libraryShape env new code library' result.type result.name
  -- Without callees the form of the statement is free.
  let (assumed, body) ← if callees.isEmpty || !constants.isEmpty || moved then pure (#[], result.type) else do
    let (a, b, _) ← shape result.type code result.name (others.map (· ++ `code))
    pure (a, b)
  -- A premise is allowed only for an assumed callee: each assumed callee has one that speaks of its code, and each
  -- premise speaks of the code of an assumed callee. With --callee alone there are none. One premise for each: two
  -- about the same code could contradict each other.
  let assumedCodes := (callees.zip others).filterMap fun (c, o) => if c.2.2.2.2 then none else some (o ++ `code)
  let mut spoken : Array Name := #[]
  for d in assumed do
    let d := d.consumeMData
    let some head := d.getAppFn.constName? | fail s!"the statement of {result.name} has a premise that is not a claim of the library"
    unless assumable.contains head && !new.contains head && (env.find? head).isSome do
      fail s!"the statement of {result.name} has the premise {head} ... . Only a claim of the library about a callee given with --assumed may be assumed: one of {assumable}, written out in place"
    let about := (((params env head).idxOf? `f).bind (d.getAppArgs[·]?)).map (·.consumeMData)
    let some own := assumedCodes.find? fun c => about == some (mkConst c)
      | fail s!"the statement of {result.name} has a premise that is not about the code of a callee given with --assumed. Only those may be assumed"
    let (more, _, _) ← shape d own result.name
    unless more.isEmpty do fail s!"the premise about {own} has premises of its own"
    let codeOf (n : String) : Name := `OpenDoor ++ Name.mkSimple n ++ `code
    let some (_, reach, writes, data) := followed.find? (codeOf ·.1 == own) | fail s!"nothing is known of what {own} reaches and writes"
    let arg (n : Name) : Option Expr := ((params env head).idxOf? n).bind (d.getAppArgs[·]?)
    let some items := (arg `reaches).bind listItems | fail s!"the premise about {own} has no list of called codes"
    for c in reach do
      unless items.any (·.consumeMData == mkConst (codeOf c)) do
        fail s!"the premise about {own} leaves out {codeOf c} in its list of called codes, and the function reaches it. So the premise also covers memories in which this code is missing, and is false. If an assumption is false, the statement says nothing"
    let some kept := (arg `kept).bind fun e => match (Kernel.whnf (.ofKernelEnv env) {} e).toOption with
        | some (.lit (.natVal n)) => some n
        | some (.const ``Nat.zero _) => some 0
        | _ => none
      | fail s!"in the premise about {own}, write `kept` as a number"
    let free18 := (arg `free18).any (sameType env · (mkConst ``Bool.true))
    if let some r := writes.find? fun r => kept ≤ r && !(r == 18 && free18) then
      fail s!"the premise about {own} says that the registers from x{kept} on are as before, but the function, or one that it reaches, writes x{r}. If an assumption is false, the statement says nothing"
    if data && head == claimNs ++ `Scalar then
      fail s!"the premise about {own} is a Scalar, which says that the function touches no data, not even the stack. But it, or one that it reaches, does. If an assumption is false, the statement says nothing"
    if spoken.contains own then fail s!"the statement of {result.name} has two premises about {own}. Only one is allowed for each function given with --assumed"
    spoken := spoken.push own
  for c in assumedCodes do
    unless spoken.contains c do fail s!"{c} is given with --assumed, but no premise of {result.name} is a claim about it"
  -- `runs` is the example unless a callee is assumed: it shows that all conditions can hold together. With an assumed
  -- callee it could not be proved, so the library's own form of "the claim is not empty" stands in: its arguments
  -- must all be arguments of the claim in `result`.
  let (shownEx, axioms, known) ← if assumed.isEmpty || callees.all (·.2.2.2.2) then do
      let (_, runs, axioms, known) ← checkOne ns
      pure (runs, axioms, known)
    else do
      let sat ← theoremAt (ns ++ `Example.satisfiable)
      let some head := (match body.getAppFn with | .const n _ => some n | _ => none) | fail s!"{result.name} is not a claim of the library"
      unless claimNs.isPrefixOf head && !new.contains head do fail s!"{result.name} is not a claim of the library"
      let form := head ++ `Satisfiable
      unless (env.find? form).isSome && !new.contains form do fail s!"the library has no {form}, so a claim with an assumed callee can't be checked this way"
      unless sat.type.consumeMData.getAppFn.constName? == some form do
        fail s!"{sat.name} must be {form}"
      -- Each argument of Satisfiable is the argument of the same name in the claim.
      let claimNames := params env head
      let satArgs := sat.type.consumeMData.getAppArgs
      for (n, x) in (params env form).zip satArgs do
        let some j := claimNames.idxOf? n | fail s!"{form} has a parameter {n} that {head} does not have"
        unless body.getAppArgs[j]? == some x do
          fail s!"{sat.name} is not about the same {n} as {result.name}"
      unless satArgs.size == (params env form).size do fail s!"{sat.name} must give {form} all its arguments"
      let (known, axioms) ← below env [sat.name, result.name]
      let extra := axioms.filter fun a => !standard.contains a
      unless extra.isEmpty do fail s!"axioms beyond the standard ones: {extra.toList}"
      pure (sat, axioms, known)
  -- With --library `libraryShape` has refused every other premise about a run. The premises in `assumed` are printed already.
  if library'.isEmpty then
    let (lctx, own) ← ownAssumptions env new (if callees.isEmpty || moved then result.type else body) result.name
    owns := #[(result.name, lctx, own)] ++ owns
  -- A premise is a closed claim about a compared code, so `can_hold` proves that it is true. With an assumed callee nobody has to:
  -- there `Example.satisfiable` above shows it for the claim, which has no other conditions.
  let assumes := owns.any fun (n, _, own) => n == result.name && !own.isEmpty
  if !constants.isEmpty && owns.any (!·.2.2.isEmpty) then fail s!"a statement assumes what some code does. That is not supported together with --constant"
  if !described.isEmpty && assumes then fail s!"{result.name} assumes what some code does beside its list of assumed functions. Only what stands in that list can be assumed"
  if moved && assumes then fail s!"{result.name} assumes what some code does. That is not supported yet for a file that is loaded at any address"
  let (shownBy, wanted, left) ← match behind with
    | some (_, example') => conditionsHold env new printing code result.name (ns ++ `Example.can_hold) example' false false known exampleBase
    | none => holds ns result.type assumes (!assumed.isEmpty) known
  -- Everything of the user that the statement uses, or that of a callee: both are printed. All that `code` consists of was compared above.
  let ofCode := reached new (mkConst code)
  let ofCode := others.foldl (fun acc o => acc ++ reached new (mkConst (o ++ `code))) ofCode
  let printedCallees := calleeStatements.map fun (n, type, _) => (n, type)
  let used := printedCallees.foldl (fun acc (_, type) => acc ++ (reached new type).filter (!acc.contains ·)) (reached new result.type)
  let defs ← (used.filter (!ofCode.contains ·)).mapM fun n => do
    let some ci := new[n]? | fail s!"{n} is missing"
    let type ← shown full ci.type
    match ci with
      | .defnInfo d => return s!"def {n} : {type} :=\n  {← shown full d.value}"
      | .inductInfo _ => return s!"inductive or structure {n} : {type}"
      | .ctorInfo _ => return s!"constructor {n} : {type}"
      | .thmInfo _ => return s!"theorem {n} : {type}"
      | _ => return s!"other constant {n} : {type}"
  -- Everything that is printed, and what it reaches.
  let printed := #[(result.name, result.type)] ++ printedCallees ++ positions.map (fun p => (p.name, p.type)) ++
    owns.flatMap fun (n, _, own) => own.map fun (e, _) => (n, e)
  let withReached (printed : Array (Name × Expr)) : Array (Name × Expr) := Id.run do
    let mut parts := printed
    for n in printed.foldl (fun acc e => acc ++ reached new e.2) #[] do
      if !ofCode.contains n then if let some ci := new[n]? then
        parts := parts.push (n, ci.type)
        if let .defnInfo d := ci then parts := parts.push (n, d.value)
    return parts
  -- The library keeps the registers and the memory at the start of an example in a class. In the example they are data, in a statement they would be hidden.
  let inExample := ownMeanings library env (withReached #[(shownEx.name, shownEx.type)]) [`CertiFFI.Card.Rules.Release.Export.SynCore.Input]
  let meanings := ownMeanings library env (withReached printed)
  let meanings := meanings ++ inExample.filter (!meanings.contains ·)
  -- The claim text of the library that the statement applies to `code` itself, if it is one.
  let target := if callees.isEmpty then result.type.consumeMData else body
  let claim := if let some (head, _) := behind then head.toString else if !constants.isEmpty || !described.isEmpty then certifiedWith.toString else match target.getAppFn with
    | .const n _ => if claimNs.isPrefixOf n && !new.contains n && target.getAppArgs.contains (mkConst code) then n.toString else ""
    | _ => ""
  -- Its conditions that can leave out inputs, each opened, for the line behind the verdict. For a form of its own there is another line.
  let (lctx, applied) := match behind, target.getAppArgs.back? with
    | some _, some (.lam n t b bi) => (({} : LocalContext).mkLocalDecl ⟨`base⟩ n t bi, (b.instantiate1 (.fvar ⟨`base⟩)).consumeMData)
    | _, _ => (({} : LocalContext), behindUser env new target)
  let leaves ← if applied.getAppFn.constName?.any (·.toString == claim) then mayLeaveOut env new full lctx applied else pure (.mkObj [])
  let shownCallees ← (calleeStatements.zip calleeHolds).mapM fun ((n, ty, head), by', _, left) => do
    return Json.mkObj [("theorem", toJson n.toString), ("claim", toJson head.toString), ("statement", toJson (← shown full ty)), ("shown_by", toJson by'), ("left_out", toJson left)]
  let shownPositions ← positions.mapM fun p => do
    return Json.mkObj [("theorem", toJson p.name.toString), ("statement", toJson (← shown full p.type))]
  let shownAssumed ← assumed.mapM (shown full)
  let mut shownOwn := #[]
  for (n, lctx, own) in owns do
    for (d, recorded) in own do
      shownOwn := shownOwn.push (Json.mkObj [("theorem", toJson n.toString), ("premise", toJson (← shown full d lctx)), ("recorded", toJson recorded)])
  let shownLibrary ← part.found.mapM fun ((c, a, sites), d, room, about) => do
    return Json.mkObj [("contract", toJson c), ("address", toJson a), ("sites", toJson sites), ("premise", toJson (← shown full d part.lctx)),
      ("room", toJson (← shown full room part.lctx)), ("about_room", toJson (← about.mapM (shown full · part.lctx)))]
  let shownDescribed ← described.mapM fun (n, at', stack, _, sites) => do
    let model := `OpenDoor ++ Name.mkSimple n ++ `model
    let some (.defnInfo d) := new[model]? | fail s!"{model} is missing, or it is not a definition"
    return Json.mkObj [("function", toJson n), ("address", toJson at'), ("stack", toJson stack), ("sites", toJson sites),
      ("model", toJson s!"def {model} : {← shown full d.type} :=\n  {← shown full d.value}")]
  let functions := (name, address, true) :: callees.map fun c => (c.1, c.2.1, c.2.2.2.2)
  return .mkObj [("claim", toJson claim), ("may_leave_out", leaves), ("statement", toJson (← shown full result.type)), ("example", toJson (← shown full shownEx.type)),
    ("example_name", toJson shownEx.name.toString), ("assumed", toJson shownAssumed), ("own", toJson shownOwn), ("can_hold", toJson (shownBy == "can_hold")), ("shown_by", toJson shownBy), ("wanted", toJson wanted), ("left_out", toJson left), ("library", toJson shownLibrary), ("described", toJson shownDescribed),
    ("machine", toJson (← part.machine.mapM (shown full · part.lctx))),
    ("callees", toJson shownCallees), ("positions", toJson shownPositions),
    ("compared", toJson (functions.map fun (n, a, p) => Json.mkObj [("function", toJson n), ("address", toJson a),
      ("proved", toJson p)])),
    ("definitions", toJson defs), ("meanings", toJson meanings), ("axioms", toJson (axioms.map toString)), ("replayed", toJson new.size)]

/-- `constant:ADDRESS:BYTE,...` -/
def bytesOf (s : String) : IO Bytes := do
  let ["constant", at', bytes] := s.splitOn ":" | fail s!"a constant is constant:ADDRESS:BYTE,..., not {s}"
  let some at' := at'.toNat? | fail s!"{at'} is not an address"
  let some bytes := (bytes.splitOn ",").mapM String.toNat? | fail s!"the constant at {at'} has something that is not a number"
  unless bytes.all (· < 256) do fail s!"the constant at {at'} has a number that is not a byte"
  return (at', bytes)

/-- `described:NAME:ADDRESS:STACK:RESULT:SITE,...` -/
def describedOf (s : String) : IO Described := do
  let bad {α : Type} : IO α := fail s!"an assumed function is described:NAME:ADDRESS:STACK:RESULT:SITE,..., not {s}"
  let ["described", n, at', stack, result, sites] := s.splitOn ":" | bad
  let (some at', some stack, some sites) := (at'.toNat?, stack.toNat?, (sites.splitOn ",").mapM String.toNat?) | bad
  if result == "void" then return (n, at', stack, none, sites)
  let [r, w] := result.splitOn "." | bad
  let (some r, some w) := (r.toNat?, w.toNat?) | bad
  return (n, at', stack, some (r, w), sites)

/-- The question of `constantsShape`, or without constants of `noConstants`, alone, for tests: `stmt` is a proposition, proved or not. `check` never calls this. -/
unsafe def constantsOnly (dir : System.FilePath) (mods : List Name) (code stmt : Name) (constants : List Bytes) : IO Json := do
  let (_, env, new, _) ← load dir mods fun m i => s!"{m} imports {i}, which is not of the library and not in the list"
  unless new.contains stmt do fail s!"{stmt} is missing"
  if constants.isEmpty then noConstants env (mkConst stmt) stmt else constantsShape env new code constants (mkConst stmt) stmt
  return .mkObj [("constants", toJson constants.length)]

/-- The further files of a function, `files:NAME:A,B,C`. Their names are checked here once more: letters, digits and _, none of the fixed names and none
twice, also not with other capitals. -/
def furtherOf (s : String) : IO (String × List String) := do
  let [_, f, parts] := s.splitOn ":" | fail s!"further files are files:NAME:FILE,..., not {s}"
  let parts := parts.splitOn ","
  let mut seen := ["paths", "memory", "model", "proof", "example"]
  for p in parts do
    unless !p.isEmpty && p.all (fun c => c.isAlphanum || c == '_') do fail s!"{p} is no name for a further file of {f}: letters, digits and _ only"
    if seen.contains p.toLower then fail s!"the further file {p} of {f} has the name of another file, perhaps with other capitals"
    seen := p.toLower :: seen
  return (f, parts)

unsafe def main (args : List String) : IO UInt32 := do
  -- The folder of the Lean that runs this. Not `findSysroot`: it starts the `lean` of the search path in DIR, where no lean-toolchain says which version.
  initSearchPath (← getBuildDir)
  try
    match args with
    | ["--can-hold", dir, mods, code, result, canHold] =>
      IO.println (← question dir ((mods.splitOn ",").map (·.toName)) code.toName result.toName canHold.toName).compress
      return 0
    | ["--assumptions", dir, mods, result] =>
      IO.println (← assumptionsOf dir ((mods.splitOn ",").map (·.toName)) result.toName).compress
      return 0
    | "--constants" :: dir :: mods :: code :: stmt :: constants =>
      IO.println (← constantsOnly dir ((mods.splitOn ",").map (·.toName)) code.toName stmt.toName (← constants.mapM bytesOf)).compress
      return 0
    | "--anywhere" :: dir :: mods :: address :: words :: widths :: code :: rest =>
      let list (s : String) := (s.splitOn ",").map (·.toNat!)
      let (constArgs, rest) := rest.partition (·.startsWith "constant:")
      let (calleeArgs, names) := rest.partition (·.startsWith "callee:")
      let constants ← constArgs.mapM bytesOf
      let callees ← calleeArgs.mapM fun s => match s.splitOn ":" with
        | [_, c] => pure (c.toName, none)
        | [_, c, stmt] => pure (c.toName, some stmt.toName)
        | _ => fail s!"a callee is callee:CODE or callee:CODE:STATEMENT, not {s}"
      IO.println (← anywhereForms dir ((mods.splitOn ",").map (·.toName)) address.toNat! (list words) (list widths) code.toName names constants callees).compress
      return 0
    | name :: dir :: address :: words :: widths :: more =>
      let list (s : String) := (s.splitOn ",").map (·.toNat!)
      let (anywhere, more) := more.partition (· == "anywhere")
      let (alone, more) := more.partition (·.startsWith "--alone:")
      for a in alone do match a.splitOn ":" with
        | _ :: fn :: part :: own => do
          sameDescription dir (":".intercalate own) fn part
          if part == "Memory" then beforeMemory dir (`OpenDoor ++ .str (.str .anonymous fn) part)
        | _ => fail "a description is --alone:NAME:FILE:PLACE"
      let (files, more) := more.partition (·.startsWith "files:")
      let further ← files.mapM furtherOf
      let (constants, more) := more.partition (·.startsWith "constant:")
      let (described, more) := more.partition (·.startsWith "described:")
      let (assumptions, more) := more.partition (·.startsWith "library:")
      unless described.isEmpty || more.isEmpty && assumptions.isEmpty && anywhere.isEmpty && constants.isEmpty do
        fail "described: together with callees, library:, constant: or anywhere is not supported"
      let described ← described.mapM describedOf
      for (n, _) in described do
        if (described.filter (·.1 == n)).length > 1 then fail s!"{n} is given twice as an assumed function"
      unless constants.isEmpty || assumptions.isEmpty && (anywhere.isEmpty || more.isEmpty) do
        fail "constant: together with library:, or with callees and anywhere, is not supported"
      let constants ← constants.mapM bytesOf
      unless anywhere.isEmpty || assumptions.isEmpty do fail "anywhere together with library: is not supported"
      let assumptions ← assumptions.mapM fun c => match c.splitOn ":" with
        | [_, c, a, s] => pure (c, a.toNat!, list s)
        | _ => fail s!"an assumed library function is library:CONTRACT:ADDRESS:SITE,..., not {c}"
      unless assumptions.isEmpty || more.isEmpty do fail "library: and callees together are not supported"
      let callees ← more.mapM fun c => match c.splitOn ":" with
        | [n, a, w, x, "proved"] => pure (n, a.toNat!, list w, list x, true)
        | [n, a, w, x, "assumed", _, _, _] => pure (n, a.toNat!, list w, list x, false)
        | _ => fail s!"a callee is NAME:ADDRESS:WORD,...:WIDTH,...:proved or :assumed:CALLEE,...:REGISTER,...:data or no-data, not {c}"
      unless constants.isEmpty || callees.all (·.2.2.2.2) do
        fail "constant: together with an assumed callee is not supported"
      unless anywhere.isEmpty || callees.all (·.2.2.2.2) do fail "anywhere together with assumed callees is not supported"
      let full := name :: (callees.filter (·.2.2.2.2)).map (·.1)
      for (f, _) in further do
        unless full.contains f && (further.filter (·.1 == f)).length == 1 do fail s!"files: names {f}, which has no proof here, or names it twice"
      let some followed := (more.map (·.splitOn ":")).filterMapM fun
          | [n, _, _, _, "assumed", r, w, d] => do
            guard (d == "data" || d == "no-data")
            let writes ← ((w.splitOn ",").filter (· != "")).mapM (·.toNat?)
            return some (n, (r.splitOn ",").filter (· != ""), writes, d == "data")
          | _ => some none
        | fail "what an assumed callee reaches and writes can't be read"
      IO.println (← judge name dir address.toNat! (list words) (list widths) callees assumptions followed (!anywhere.isEmpty) constants described further).compress
      return 0
    | _ => fail "usage: NAME DIR ADDRESS WORD,... WIDTH,... [CALLEE:ADDRESS:WORD,...:WIDTH,...:KIND ...]"
  catch e =>
    IO.println (Json.mkObj [("failed", toJson e.toString)]).compress
    return 1

end OpenDoor.Judge

unsafe def main := OpenDoor.Judge.main
