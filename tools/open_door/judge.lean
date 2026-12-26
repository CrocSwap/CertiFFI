/- SPDX-License-Identifier: Apache-2.0 -/
import Lean

/-! The last step of `check.py`, run as a program:
`lean --run judge.lean NAME DIR ADDRESS WORD,... WIDTH,... [CALLEE:ADDRESS:WORD,...:WIDTH,...:proved ...]`

It reads the four compiled modules of a proof by hand from DIR and sends each of their constants to a new kernel, on top
of the library only. None of their macros, notations or commands is in force here. Then it asks that kernel whether
`OpenDoor.NAME.code` holds the given words at the given address, whether each word is decoded as the library decodes it,
and whether each access has the given alignment. It reads the axioms off the constants themselves.

Without the question about decoding, a listing with the right words and one wrong instruction would do: nothing in memory
fits it, so every claim about it would hold for no reason.

It prints one JSON object. A nonzero exit means that nothing was accepted.

Each CALLEE (a function that NAME reaches by BL) brings its own four modules. They are replayed into the same kernel,
its `code` is compared in the same way, and its `result` and `Example.runs` must hold as for NAME. With callees each
statement must apply one of the six claims of the library that take a list of called codes (`withCallees`) to its
own code, with no premises, and its list of called codes must be written out and hold only compared codes. NAME's
list must hold every callee. A code of the statement that was not compared, or one written out with
`Claim.Code.mk`, ends the check. Every proposition of the library's namespace Claim about a code `f` must stand in
`withCallees` or `notWithCallees`. Without callees nothing of this is asked: the rule is the old one.

It doesn't judge what the statement says. The library itself is taken as built, it is not checked again. -/
open Lean

namespace OpenDoor.Judge

def fail {α : Type} (why : String) : IO α := throw <| .userError why

/-- Only modules of these packages may be imported besides the four. -/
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
def below (env : Kernel.Environment) (start : List Name) : IO (NameSet × Array Name) := do
  let mut todo := start
  let mut seen : NameSet := {}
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
their successors (`rowsOK`), and the alignments. -/
def sameCode (env : Kernel.Environment) (code : Name) (address : Nat) (words widths : List Nat) : IO Unit := do
  let bits (w n : Nat) := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit w) (mkRawNatLit n)
  let word := mkApp (mkConst ``BitVec) (mkRawNatLit 32)
  let field (n : Name) := mkApp (mkConst (`CertiFFI.Card.Entry.CallSafety.Claim.Code ++ n)) (mkConst code)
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
  for (what, type, value) in [
      ("address", equal long (field `pc) (bits 64 address), refl long (field `pc)),
      ("entry", equal long pc (bits 64 address), refl long pc),
      ("instructions", equal lists all list32,
        mkApp3 (mkConst ``of_decide_eq_true) (equal lists all list32) test (refl (mkConst ``Bool) (mkConst ``true))),
      ("alignments", equal nats (each (mkConst ``Nat) (field `width)) (list (mkConst ``Nat) (widths.map mkRawNatLit)),
        refl nats (each (mkConst ``Nat) (field `width)))] do
    match env.addDeclCore 0 0 (.thmDecl { name := `OpenDoorCode, levelParams := [], type, value }) none with
    | .ok _ => pure ()
    | .error _ => fail s!"the {what} in {code} and in the program file differ"
  let yes := mkConst ``true
  let value := refl (mkConst ``Bool) yes
  unless (env.addDeclCore 0 0 (.thmDecl { name := `OpenDoorCode, levelParams := [], type := equal (mkConst ``Bool) rows yes, value }) none).toBool do
    fail s!"an instruction in {code} is not the one that its word stands for"

def shown (env : Environment) (e : Expr) : IO String := do
  let options := ({} : Options).set `pp.proofs false
  let ctx : Core.Context := { fileName := "", fileMap := default, maxHeartbeats := 0, options }
  let (text, _) ← ((Meta.ppExpr e).run' {}).toIO ctx { env }
  return text.pretty 110

/-- One called function: name, address, words, alignments, and whether it brings a proof. -/
abbrev Callee := String × Nat × List Nat × List Nat × Bool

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

/-- The claims of the library that take a list of called codes. With callees every statement must apply one of
them (ct2, r1). -/
def withCallees : List Name :=
  [`Scalar, `Calls, `ArrayCalls, `Memory.Works, `Memory.Chained, `Memory.Certified].map (claimNs ++ ·)

/-- Every other constant of the library's namespace Claim that takes a code `f` and is a proposition: claim texts
without a list of called codes, statements that follow from `Memory.Works` and are proved beside it (EveryRun,
WhenInterrupted), and helpers that say nothing about what a function does. Not with callees. -/
def notWithCallees : List Name :=
  [`Array, `ArrayLoop, `Exact, `Frame, `Guarded, `InPlace, `NumberLoop, `Overlap, `ReadsBlocks, `Records, `Search, `SearchTwo,
    `Tables, `TwoArrays, `Updates, `Writes,
    `Called, `ArrayCalls.Satisfiable, `Calls.Satisfiable, `Memory.EveryRun, `Memory.Satisfiable, `Memory.WhenInterrupted,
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

unsafe def judge (name : String) (dir : System.FilePath) (address : Nat) (words widths : List Nat)
    (callees : List Callee) : IO Json := do
  let ns := `OpenDoor ++ Name.mkSimple name
  let four (n : Name) := [n, n ++ `Paths, n ++ `Proof, n ++ `Example]
  let others := callees.map fun c => `OpenDoor ++ Name.mkSimple c.1
  let mods := others.flatMap four ++ four ns
  let dir ← IO.FS.realPath dir
  let mut imports : Array Import := #[{ module := `CertiFFI.Card.Entry.CallSafety.Claim }, { module := `CertiFFI.Card.Entry.CallSafety.LayoutPlan }]
  let mut new : Std.HashMap Name ConstantInfo := {}
  for m in mods do
    let (imps, consts) ← constantsIn (modToFilePath dir m "olean")
    for i in imps do
      if mods.contains i.module then continue
      unless roots.contains i.module.getRoot do
        fail (if callees.isEmpty then s!"{m} imports {i.module}. Allowed are the library, {ns}, and its Paths and Proof" else
          s!"{m} imports {i.module}. Allowed are the library, {ns}, its Paths, Proof and Example, and the same of each callee given")
      if ((← IO.FS.realPath (← findOLean i.module)).toString.startsWith (dir.toString ++ "/")) then
        fail s!"{i.module} is not the one of the library"
      unless imports.any (·.module == i.module) do imports := imports.push { module := i.module }
    for (n, ci) in consts do
      if new.contains n then fail s!"{n} is declared twice"
      new := new.insert n ci
  -- The notations of the library, for printing. The user's modules are not among the imports.
  enableInitializersExecution
  let library ← importModules imports {} (loadExts := true)
  let env ← library.toKernelEnv.replay new
  let code := ns ++ `code
  unless callees.isEmpty do
    if let some n := (unsorted env)[0]? then
      fail s!"judge.lean does not know {n}, a proposition of the library about a code f: sort it into withCallees or notWithCallees"
  sameCode env code address words widths
  for (c, other) in callees.zip others do
    sameCode env (other ++ `code) c.2.1 c.2.2.1 c.2.2.2.1
  let compared := code :: others.map (· ++ `code)
  let theoremAt (n : Name) : IO TheoremVal := do
    let some (.thmInfo v) := (if new.contains n then env.find? n else none) | fail s!"{n} is missing, or it is not a theorem"
    return v
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  -- `runs` must have no condition (also behind a definition of the user, and also `¬ P`), and must use `result`.
  let checkOne (n : Name) : IO (TheoremVal × TheoremVal × Array Name) := do
    let result ← theoremAt (n ++ `result)
    let runs ← theoremAt (n ++ `Example.runs)
    let some plain := (Kernel.whnf (.ofKernelEnv env) {} runs.type).toOption | fail s!"the kernel can't read the type of {runs.name}"
    if plain.isForall then fail s!"{runs.name} still has a condition"
    let (seen, axioms) ← below env [runs.name]
    unless seen.contains result.name do fail s!"{runs.name} does not use {result.name}"
    let extra := axioms.filter fun a => !standard.contains a
    unless extra.isEmpty do
      fail (if n == ns then s!"axioms beyond the standard ones: {extra.toList}" else s!"axioms beyond the standard ones in {runs.name}: {extra.toList}")
    return (result, runs, axioms)
  -- With callees a statement must have one form: premises that are propositions, then a claim of the library whose
  -- code `f` is the function's own and whose `reaches` is a list, written out, of compared codes. Anything else
  -- (a wrapper of Init such as Implies, a let, a code of other origin) is refused, not guessed at.
  -- For the function itself the claim must have a list of called codes, and every callee must be in it.
  let shape (stmt : Expr) (own : Name) (what : Name) (need : List Name := []) : IO (Array Expr × Expr × Name) := do
    let (assumed, body) ← premises env new stmt
    let some head := body.getAppFn.constName? | fail s!"the statement of {what} is not a claim of the library, after its premises"
    unless withCallees.contains head && !new.contains head && (env.find? head).isSome do
      let beside := if head == claimNs ++ `Memory.EveryRun || head == claimNs ++ `Memory.WhenInterrupted then
        " Make Memory.Works the statement of `result`, and prove this one from it as a second theorem." else ""
      fail s!"with --callee, the statement of {what} must be one of Scalar, Calls, ArrayCalls, Memory.Works, Memory.Chained and Memory.Certified. It is {head}.{beside}"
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
  -- With callees: every code that a statement reaches must be one of the compared ones, and none may be built in place.
  -- Without callees this is left to the old rule, so that nothing changes there.
  let codesOK (stmt : Expr) (what : Name) : IO Unit := do
    for n in reached new stmt compared do
      let some ci := new[n]? | continue
      if !compared.contains n && (← isCode env ci.type) then
        fail s!"the statement of {what} uses the code {n}, which was not compared with the program file. Give its function with --callee"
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
  -- Each callee is checked as a function of its own first.
  let mut calleeStatements := #[]
  for (c, other) in callees.zip others do
    let (r, _, _) ← checkOne other
    let (assumed, _, _) ← shape r.type (other ++ `code) r.name
    unless assumed.isEmpty do fail s!"the statement of {r.name} has premises. A callee given with --callee must be proved without them"
    codesOK r.type r.name
    calleeStatements := calleeStatements.push (r.name, r.type)
  let result ← theoremAt (ns ++ `result)
  let _ ← theoremAt (ns ++ `Example.runs)
  unless result.type.getUsedConstants.contains code do fail s!"the statement of {result.name} does not mention {code}"
  unless callees.isEmpty do codesOK result.type result.name
  -- Without callees nothing here is new: the old rule, the old output.
  let (assumed, body) ← if callees.isEmpty then pure (#[], result.type) else do
    let (a, b, _) ← shape result.type code result.name (others.map (· ++ `code))
    pure (a, b)
  unless assumed.isEmpty do
    fail s!"the statement of {result.name} has premises. With --callee it must have none: each callee is proved"
  let (_, shownEx, axioms) ← checkOne ns
  -- For printing only: the library with its notations, and the user's names with their types.
  let mut full := library
  for (n, ci) in new do
    let decl := Declaration.axiomDecl { name := n, levelParams := ci.levelParams, type := ci.type, isUnsafe := false }
    if let .ok more := full.addDeclCore 0 0 decl none (doCheck := false) then full := more
  -- Everything of the user that the statement uses. All that `code` consists of was compared above.
  let ofCode := reached new (mkConst code)
  let ofCode := others.foldl (fun acc o => acc ++ reached new (mkConst (o ++ `code))) ofCode
  let defs ← ((reached new result.type).filter (!ofCode.contains ·)).mapM fun n => do
    let some ci := new[n]? | fail s!"{n} is missing"
    let type ← shown full ci.type
    match ci with
      | .defnInfo d => return s!"def {n} : {type} :=\n  {← shown full d.value}"
      | .inductInfo _ => return s!"inductive or structure {n} : {type}"
      | .ctorInfo _ => return s!"constructor {n} : {type}"
      | .thmInfo _ => return s!"theorem {n} : {type}"
      | _ => return s!"other constant {n} : {type}"
  -- The claim text of the library that the statement applies to `code` itself, if it is one.
  let target := if callees.isEmpty then result.type.consumeMData else body
  let claim := match target.getAppFn with
    | .const n _ => if claimNs.isPrefixOf n && !new.contains n && target.getAppArgs.contains (mkConst code) then n.toString else ""
    | _ => ""
  let shownCallees ← calleeStatements.mapM fun (n, ty) => do
    return Json.mkObj [("theorem", toJson n.toString), ("statement", toJson (← shown full ty))]
  let functions := (name, address) :: callees.map fun c => (c.1, c.2.1)
  return .mkObj [("claim", toJson claim), ("statement", toJson (← shown full result.type)), ("example", toJson (← shown full shownEx.type)),
    ("example_name", toJson shownEx.name.toString), ("callees", toJson shownCallees),
    ("compared", toJson (functions.map fun (n, a) => Json.mkObj [("function", toJson n), ("address", toJson a)])),
    ("definitions", toJson defs), ("axioms", toJson (axioms.map toString)), ("replayed", toJson new.size)]

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  try
    match args with
    | name :: dir :: address :: words :: widths :: more =>
      let list (s : String) := (s.splitOn ",").map (·.toNat!)
      let callees ← more.mapM fun c => match c.splitOn ":" with
        | [n, a, w, x, "proved"] => pure (n, a.toNat!, list w, list x, true)
        | _ => fail s!"a callee is NAME:ADDRESS:WORD,...:WIDTH,...:proved, not {c}"
      IO.println (← judge name dir address.toNat! (list words) (list widths) callees).compress
      return 0
    | _ => fail "usage: NAME DIR ADDRESS WORD,... WIDTH,... [CALLEE:ADDRESS:WORD,...:WIDTH,...:proved ...]"
  catch e =>
    IO.println (Json.mkObj [("failed", toJson e.toString)]).compress
    return 1

end OpenDoor.Judge

unsafe def main := OpenDoor.Judge.main
