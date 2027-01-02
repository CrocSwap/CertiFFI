/- SPDX-License-Identifier: Apache-2.0 -/
module
public import Lean.Replay
public import Lean.Data.Json
public import Lean.PrettyPrinter
public import Lean.PrettyPrinter.Delaborator.Builtins
public import Lean.Meta.Transform
public import Lean.Util.CollectFVars
public import Lean.Meta.Basic
import LeanExport.Parse
meta import LeanExport.Parse

/-! The last step of `check.py`, run as a program:
`lean --run judge.lean NAME DIR ADDRESS WORD,... WIDTH,... [CALLEE:ADDRESS:WORD,...:WIDTH,...:KIND ...]`
KIND is `proved` (the callee brings its four modules), `code` (only its listing and Paths, and only with the joint claim: the proof of `result` covers its code) or `assumed` (only its listing and Paths: its claim must be a
premise of NAME's `result`). In place of the callees: `library:CONTRACT:ADDRESS:SITE,...` for each function whose
contract `Claim.Library.CONTRACT` the statement assumes; SITE is the address of each BL of NAME to it.
Beside proved callees or alone: `constant:ADDRESS:BYTE,...` for each constant of the program file that the statement names, in its order.
Alone or beside `constant:`: `variable:NAME:ADDRESS:SIZE:rw` (`ro` where the program can't write) for each variable that the statement names, in its order.
Or: `described:NAME:ADDRESS:STACK:RESULT:SITE,...` for each called function that the statement assumes by its description and model. RESULT is
`void` or REGISTER.BITS, SITE as above. It brings only OpenDoor.NAME.Memory and OpenDoor.NAME.Model.

With `anywhere`, for a file that Linux may load at any address: `guard:SLOT` if NAME or a function that it reaches reads the stack guard. SLOT is the place in
the file into which the loader writes the address of the guard. With callees also `guard-reads:FUNCTION,...`, those of them and of NAME that read the guard
themselves, and `callee-reaches:CALLEE:FUNCTION,...` for each callee, all functions that it reaches. Then the statement of each function that reads the guard, or
reaches one that does, must be `Memory.CertifiedGuarded` with this slot (`guardedShape`). check.py reads all three from the program file.

`--shared:X:FILE` for each file OpenDoor/Shared/X.lean, only with the joint claim: descriptions that several statements use. check.py has compiled these files alone, before any
other file of the author, and FILE holds the constants of this one as text (`sharedIn`).

DIR is a folder that check.py has made for this program. `text` in it holds the constants of all modules of the proof as text (as_text.lean writes it), and `imports`
one line for each module: its name, and what it imports. This program never loads a compiled file of the author, for that could run the author's code. It believes
nothing in the text: it sends each constant to a new kernel, on top of the library only. A name that the library has always means the library's constant.
None of the author's macros, notations or commands is in force here. Then it asks that kernel whether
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

With `variable:` the statement must be the library's `Memory.CertifiedVars` (`variablesShape`). Without it a statement that speaks of variables is refused.

With `joint:` the statement must be `Joint.CertifiedJoint` (`jointShape`), the one claim for a file at any address that takes a guard, variables, called functions and functions of other
libraries together. It has its own way through this file, `judgeJoint`. Every other way refuses it.

With `described:` the statement must be `Memory.CertifiedWith`, too, and its first argument is built here: for each function the address, the BLs to it, the
stack and the result as given, and the names that `memory` writes into OpenDoor.NAME.Memory. Only `OpenDoor.NAME.model` is the author's, and nobody can check it:
it is printed. The certificate shows that all conditions but these assumptions hold in one call.

`lean --run judge.lean --constants DIR MODULE,... CODE STATEMENT constant:ADDRESS:BYTE,... ...` asks only this about the proposition STATEMENT, for tests.
`lean --run judge.lean --can-hold DIR MODULE,... CODE STATEMENT CAN_HOLD` asks only whether the conditions of the theorem STATEMENT about
CODE can hold together (`question`), and `--assumptions DIR MODULE,... STATEMENT` only what the statement assumes about code. `--every-slot DIR MODULE,... NAMESPACE ...` asks only whether
each `NAMESPACE.result` holds for every slot of a table (`everySlot`), and `--left-out DIR MODULE,... NAMESPACE` only what `NAMESPACE.statement` leaves out. `--registers DIR MODULE,... NAMESPACE ...`
names every claim with the places of `kept` and of its results, and says what each `NAMESPACE.statement` makes of them (`registersNamed`). All for tests.

It doesn't judge what the statement says. The library itself is taken as built, it is not checked again. -/
public section
open Lean

namespace OpenDoor.Judge

def fail {α : Type} (why : String) : IO α := throw <| .userError why

/-- What it means if Lean's kernel stops before it has an answer; none if it has one. -/
def givenUp : Kernel.Exception → Option String
  | .excessiveMemory => some "ran out of memory"
  | .deterministicTimeout => some "ran out of time"
  | .deepRecursion => some "ran out of depth (deep recursion)"
  | .interrupted => some "was interrupted"
  | _ => none

/-- A refusal, but one that check.py knows by its first two words: it is no judgment on the proof. -/
def noAnswer {α : Type} (what place : String) : IO α :=
  fail s!"NO ANSWER: Lean's kernel {what} {place}, so there is no answer. This says nothing about the proof"

/-- Asks the kernel about one theorem, and gives back the kernel that has it. If the answer is no, the refusal says `why`. If the kernel gave up before it had an
answer, the refusal says only that: `why` could be false, and a trial that looks for `why` must not count. -/
def askKernel (env : Kernel.Environment) (name : Name) (type value : Expr) (why : String) : IO Kernel.Environment :=
  match env.addDeclCore 0 0 (.thmDecl { name, levelParams := [], type, value }) none with
  | .ok more => return more
  | .error e => match givenUp e with
    | some what => noAnswer what s!"at the question {name}"
    | none => fail why

/-- What the walk of `replayInParts` has done so far. `skipped`: theorems that the library has already. `parts`: the checks that have been started; each gives back the name of its theorem. -/
structure InParts where
  env : Kernel.Environment
  remaining : NameSet
  pending : NameSet := {}
  constructors : NameSet := {}
  recursors : NameSet := {}
  skipped : NameSet := {}
  parts : Array (Task (Except IO.Error Name)) := #[]

/-- What all parts share: the author's constants, the reason of the first failure, and the sign that stops the kernel in all of them. -/
structure Shared where
  new : Std.HashMap Name ConstantInfo
  first : IO.Promise IO.Error
  stop : IO.CancelToken

abbrev InPartsM := ReaderT Shared <| StateRefT InParts IO

/-- After any failure: stops all parts and names the reason. It is the one that came first: every later one may be only a check that was stopped. -/
def Shared.fail {α : Type} (shared : Shared) (e : IO.Error) : IO α := do
  shared.stop.set
  if ← IO.hasFinished shared.first.result? then
    if let some first := shared.first.result?.get then throw first
  throw e

/-- The kernel's answer to one declaration, with the words that `replay` has for a no. -/
def askedInPart (shared : Shared) (env : Kernel.Environment) (name : Name) (d : Declaration) : IO Kernel.Environment := do
  match env.addDeclCore 0 0 d (some shared.stop) with
  | .ok more => return more
  | .error e => fail s!"while replaying declaration '{name}':\n{← (e.toMessageData {}).toString}"

def addNow (name : Name) (d : Declaration) : InPartsM Unit := do
  let env ← askedInPart (← read) (← get).env name d
  modify fun s => { s with env }

/-- The kernel looks at the statement now. It checks the proof in a part of its own, with the environment as it is now: nothing that comes later can help the theorem, and it can't help itself.
Then the theorem goes into the environment, its proof not yet checked. -/
def addTheorem (info : TheoremVal) : InPartsM Unit := do
  let shared ← read
  let env := (← get).env
  -- As in `replay`: what the library has already, word for word.
  if let some (.thmInfo info') := env.find? info.name then
    if info.name == info'.name && info.type == info'.type && info.levelParams == info'.levelParams && info.all == info'.all then
      modify fun s => { s with skipped := s.skipped.insert info.name }
      return
  discard <| askedInPart shared env info.name (.axiomDecl { name := info.name, levelParams := info.levelParams, type := info.type, isUnsafe := false })
  let part ← IO.asTask do
    try
      discard <| askedInPart shared env info.name (.thmDecl info)
      return info.name
    catch e =>
      -- First the reason, then the sign. So a part that was stopped is never the reason.
      shared.first.resolve e
      shared.stop.set
      throw e
  match env.addDeclWithoutChecking (.thmDecl info) with
  | .ok env => modify fun s => { s with env, parts := s.parts.push part }
  | .error e => fail s!"while replaying declaration '{info.name}':\n{← (e.toMessageData {}).toString}"

mutual
/-- `replayConstant` of Lean's `replay`, with `addTheorem` for a theorem. -/
partial def walkConstant (name : Name) : InPartsM Unit := do
  unless (← get).remaining.contains name do return
  modify fun s => { s with remaining := s.remaining.erase name, pending := s.pending.insert name }
  let new := (← read).new
  let known (n : Name) : InPartsM ConstantInfo := match new[n]? with
    | some ci => return ci
    | none => fail s!"while replaying declaration '{name}':\n{n} is missing"
  let ci ← known name
  walkConstants ci.getUsedConstantsAsSet
  -- An inductive type of the same block may have taken care of it.
  unless (← get).pending.contains name do return
  match ci with
  | .defnInfo info => addNow name (.defnDecl info)
  | .thmInfo info => addTheorem info
  | .axiomInfo info => addNow name (.axiomDecl info)
  | .opaqueInfo info => addNow name (.opaqueDecl info)
  | .inductInfo info =>
    for n in info.all do modify fun s => { s with remaining := s.remaining.erase n, pending := s.pending.erase n }
    let types ← info.all.mapM fun n => do
      let .inductInfo one ← known n | fail s!"while replaying declaration '{name}':\n{n} is no inductive type"
      return (one, ← one.ctors.mapM known)
    for (_, ctors) in types do
      for ctor in ctors do walkConstants ctor.getUsedConstantsAsSet
    addNow name (.inductDecl info.levelParams info.numParams
      (types.map fun (one, ctors) => { name := one.name, type := one.type, ctors := ctors.map fun c => { name := c.name, type := c.type } }) false)
  | .ctorInfo info => modify fun s => { s with constructors := s.constructors.insert info.name }
  | .recInfo info => modify fun s => { s with recursors := s.recursors.insert info.name }
  | .quotInfo _ =>
    walkConstant `Eq
    addNow name .quotDecl
  modify fun s => { s with pending := s.pending.erase name }

partial def walkConstants (names : NameSet) : InPartsM Unit := do
  for n in names do walkConstant n
end

/-- `env.replay new`, but the kernel checks the proofs of the theorems in parts, on as many cores as Lean may use (`-j`). The order and the environment for each question are the same as there.
A yes waits for every part, and `new` itself says which theorems must have one. After the first no, nobody waits for the others. -/
def replayInParts (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) : IO Kernel.Environment := do
  let shared : Shared := { new, first := ← IO.Promise.new, stop := ← IO.CancelToken.new }
  let mut remaining : NameSet := {}
  for (n, ci) in new.toList do
    unless ci.isUnsafe || ci.isPartial do remaining := remaining.insert n
  let (_, s) ← try ((for n in remaining do walkConstant n : InPartsM Unit).run shared).run { env, remaining } catch e => shared.fail e
  let all ← IO.mapTasks (fun answers => answers.mapM IO.ofExcept) s.parts.toList
  let failure : Task (Option IO.Error) := all.map fun | .ok _ => none | .error e => some e
  if let some e ← IO.waitAny [shared.first.result?, failure] then shared.fail e
  let checked ← match all.get with
    | .ok names => pure (names.foldl (·.insert ·) ({} : NameSet))
    | .error e => shared.fail e
  for (n, ci) in new.toList do
    if ci matches .thmInfo _ then
      unless checked.contains n || s.skipped.contains n do fail s!"while replaying declaration '{n}':\nnobody has checked its proof"
  for n in s.constructors do
    match s.env.find? n, new[n]? with
    | some (.ctorInfo a), some (.ctorInfo b) => unless a == b do fail s!"Invalid constructor {n}"
    | _, _ => fail s!"No such constructor {n}"
  for n in s.recursors do
    match s.env.find? n, new[n]? with
    | some (.recInfo a), some (.recInfo b) => unless a == b do fail s!"Invalid recursor {n}"
    | _, _ => fail s!"No such recursor {n}"
  return s.env

/-- Sends all constants of the author through the new kernel, `inParts` only if check.py was asked for it. Lean tells only in words why that failed. The kernel gave up if the LAST LINE is one of its own sentences for that,
whole and alone: names and terms of the author can stand before it. The line in front of it names the declaration. Every other failure is passed on as it is. -/
def checkAgain (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (inParts : Bool := false) : IO Kernel.Environment := do
  try if inParts then replayInParts env new else env.replay new
  catch e =>
    let last :: before := (e.toString.splitOn "\n").reverse | throw e
    for stop in [Kernel.Exception.excessiveMemory, .deterministicTimeout, .deepRecursion, .interrupted] do
      if let some what := givenUp stop then
        if last == (← (stop.toMessageData {}).toString) then
          noAnswer what s!"when it checked the proof again ({(before.head?.getD "").dropEndWhile (· == ':')})"
    throw e

/-- Only modules of these packages may be imported besides those of the proof. -/
def roots : List Name := [`Init, `Std, `CertiFFI, `IsaWitness, `OSWitness]

/-- The constants in a text that as_text.lean has written, with proofs. The reader of Lean refuses a name that comes twice. -/
def constantsIn (file : System.FilePath) : IO (Std.HashMap Name ConstantInfo) := do
  let found := (← LeanExport.parseStream (.ofHandle (← IO.FS.Handle.mk file .read))).constMap
  for (n, ci) in found do
    unless ci.name == n do fail s!"the text gives {n} the name {ci.name}"
  return found

/-- What each module of the proof imports, from the file `imports`. -/
def importsIn (file : System.FilePath) : IO (List (Name × List Name)) := do
  (← IO.FS.lines file).toList.mapM fun line => match line.splitOn " " with
    | m :: names => return (m.toName, (names.filter (· != "")).map (·.toName))
    | [] => fail s!"an empty line in {file}"

/-- Everything below some constants, and the axioms among it. `known`: only a set that `below` has given back for the same `env`, and whose axioms were checked. -/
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
    discard <| askKernel env `OpenDoorCode (every type) (any value) s!"the {what} in {code} and in the program file differ"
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
  discard <| askKernel env `OpenDoorCode (every (equal (mkConst ``Bool) rows yes)) rowsProof s!"an instruction in {code} is not the one that its word stands for"

/-- Whether `e`, which stands for an instance, has something of the author's in it: an instance of theirs, or one that is put together in place. Not `Decidable`, where all instances say the same,
and not the class in which the library keeps the start of an example. `number`: `e` gives a number its value. Then `NeZero` doesn't count either: Lean puts a small proof of `NeZero 8` into
an ordinary `(0 : Fin 8)`, and in a definition of the author's it has the author's name. Two proofs can't give two values. Other propositions count: out of an own `Nonempty` a value can be chosen. -/
def ownInstance (env : Environment) (e : Expr) (number : Bool := false) : Bool := e.getUsedConstants.any fun m =>
  -- Each type of the author's counts, class or not. So this does not depend on the brackets in the text (`classesIn`).
  let counts (c : Name) : Bool := (isClass env c || (env.getModuleIdxFor? c).isNone) && c != ``Decidable && c != `CertiFFI.Card.Rules.Release.Export.SynCore.Input && !(number && c == ``NeZero)
  match env.toKernelEnv.find? m with      -- See `withHidden`.
  | some (.ctorInfo v) => counts v.induct
  | some ci => (env.getModuleIdxFor? m).isNone && ci.type.getForallBody.getAppFn.constName?.any counts
  | none => false

/-- The first arguments of a function of the library, as its type has them. Numbers are their places. -/
structure Params where
  /-- Which arguments the type of each one mentions. -/
  mentions : Array (Array Nat)
  /-- Arguments in ( ) that are no proofs. Lean prints them. -/
  printed : Array Bool
  /-- Arguments in {} that are no proofs. Lean leaves them out. -/
  hidden : Array Bool
  /-- What a class finds from its other arguments (`outParam`): these places from those. -/
  finds : Array (Array Nat × Array Nat)
  /-- Which arguments the type of the result mentions. -/
  result : Array Nat

def Params.of (type : Expr) (count : Nat) : MetaM Params := Meta.forallBoundedTelescope type (some count) fun xs result => do
  let decls ← xs.mapM (·.fvarId!.getDecl)
  let proofs ← decls.mapM fun d => Meta.isProp d.type
  let places (e : Expr) : Array Nat := (Array.range xs.size).filter fun j => e.containsFVar xs[j]!.fvarId!
  let finds ← decls.filterMapM fun d => do
    let some out := d.type.getAppFn.constName?.bind (getOutParamPositions? (← getEnv)) | return none
    let parts := d.type.getAppArgs.zipIdx
    return some ((parts.filter (!out.contains ·.2)).flatMap (places ·.1), (parts.filter (out.contains ·.2)).flatMap (places ·.1))
  return { mentions := decls.map (places ·.type), finds, result := places result,
           printed := (decls.zip proofs).map fun (d, proof) => d.binderInfo.isExplicit && !proof,
           hidden := (decls.zip proofs).map fun (d, proof) => (d.binderInfo.isImplicit || d.binderInfo.isStrictImplicit) && !proof }

/-- Which arguments a reader of the print knows. `tells i`: the print of argument `i` says its type. `said`: what stands around the whole says the type of the result. -/
def Params.known (p : Params) (tells : Nat → Bool) (said : Bool) : Array Bool := Id.run do
  let mut known := p.printed
  if said then for j in p.result do known := known.set! j true
  for _ in p.mentions do      -- Each round but the last finds one more.
    for i in [0:p.mentions.size] do
      if known[i]! && (!p.printed[i]! || tells i) then for j in p.mentions[i]! do known := known.set! j true
    for (these, those) in p.finds do
      if these.all (known[·]!) then for j in those do known := known.set! j true
  return known

structure SaidState where
  params : Std.HashMap (Name × Nat) Params := {}
  tells : Std.HashMap ExprStructEq Bool := {}
  done : Std.HashMap (ExprStructEq × Bool) Expr := {}

abbrev SaidM := StateRefT SaidState MetaM

/-- The function at the head of `e`, if it is one of the library's with arguments, and what its type says of them. Numbers aside: `withHidden` has a rule for them. -/
def libraryHead (env : Environment) (e : Expr) : SaidM (Option Params) := do
  let .const c _ := e.getAppFn.consumeMData | return none
  if e.getAppNumArgs == 0 || (env.getModuleIdxFor? c).isNone || [``OfNat.ofNat, ``Nat.cast, ``Int.cast].contains c then return none
  if let some p := (← get).params[(c, e.getAppNumArgs)]? then return some p
  let some known := env.toKernelEnv.find? c | return none
  let p ← Params.of known.type e.getAppNumArgs
  modify fun s => { s with params := s.params.insert (c, e.getAppNumArgs) p }
  return some p

/-- Whether the print of `e` says the type of `e`. `[]` and `none` don't, and `⟨1, _⟩ : Fin 7` doesn't. The types of variables and of the author's definitions are printed where these are. -/
partial def tellsType (env : Environment) (e : Expr) : SaidM Bool := Meta.withIncRecDepth do
  match e with
  | .mdata _ b | .lam _ _ b _ | .letE _ _ _ b _ => tellsType env b
  | .app .. =>
    if let some yes := (← get).tells[(⟨e⟩ : ExprStructEq)]? then return yes
    let yes ← match ← libraryHead env e with
      | none => if e.getAppFn.consumeMData.isConst then pure true else tellsType env e.getAppFn
      | some p => do
        let args ← e.getAppArgs.mapM (tellsType env)
        let known := p.known (fun i => args[i]!) false
        pure (p.result.all (known[·]!))
    modify fun s => { s with tells := s.tells.insert ⟨e⟩ yes }
    return yes
  | _ => return true

/-- `e` with marks, so that each argument of a function of the library that Lean leaves out follows from what is printed: if one doesn't, Lean prints all of that function. `Fin.castLE {n m} (h : n ≤ m) (i : Fin n)` is
printed as `i.castLE ⋯`, and nothing says what `m` is. An argument follows if the type of one that is printed mentions it and the print says that type, or if the type of one that follows mentions it, or the type of the whole (`said`).
And each `fun` gets a mark, so that Lean prints the types of its variables: `fun x => ...` doesn't say them. -/
partial def sayAll (env : Environment) (said : Bool) (e : Expr) : SaidM Expr := Meta.withIncRecDepth do
  if let some new := (← get).done[((⟨e⟩ : ExprStructEq), said)]? then return new
  let alone (e : Expr) : SaidM Expr := do sayAll env (← tellsType env e) e
  let new ← match e with
    | .mdata m b => return .mdata m (← sayAll env said b)
    | .forallE n t b i => return .forallE n (← sayAll env true t) (← sayAll env true b) i
    | .lam n t b i => return .mdata (KVMap.empty.setBool `pp.funBinderTypes true) (.lam n (← sayAll env true t) (← sayAll env said b) i)
    | .letE n t v b nondep => return .letE n (← sayAll env true t) (← alone v) (← sayAll env said b) nondep
    | .proj n i b => return .proj n i (← alone b)
    | .app .. => do
      let new := mkAppN (← if e.getAppFn.isConst then pure e.getAppFn else alone e.getAppFn) (← e.getAppArgs.mapM (sayAll env true))
      let some p ← libraryHead env e | pure new
      let args ← e.getAppArgs.mapM (tellsType env)
      let known := p.known (fun i => args[i]!) said
      pure (if (Array.range known.size).all fun i => known[i]! || !p.hidden[i]! then new else .mdata (KVMap.empty.setBool `pp.explicit true) new)
    | _ => return e
  modify fun s => { s with done := s.done.insert (⟨e⟩, said) new }
  return new

/-- The same for a whole text. `beside`: it is the value of a definition, and its type is printed beside it. So the variables in front need no mark. -/
partial def sayWhole (env : Environment) (beside : Bool) (e : Expr) : SaidM Expr := do
  if let (true, .lam n t b i) := (beside, e) then return .lam n (← sayAll env true t) (← sayWhole env beside b) i
  sayAll env (← pure beside <||> tellsType env e) e

/-- Whether Lean itself would put the instance `e` in a place for `type`. Only then may it be left out: who reads `x ≤ y` thinks of the order that belongs to the type.
An instance that is a variable, or has one in it, may be left out only if the variable is bound in [ ]. Two proofs can't differ. -/
def usualInstance (type e : Expr) : MetaM Bool := do
  if ← Meta.isProp type then return true
  let named ← (collectFVars {} e).fvarIds.anyM fun v => do
    let d ← v.getDecl
    return !d.binderInfo.isInstImplicit && (← Meta.isClass? d.type).isSome
  if named then return false
  tryCatchRuntimeEx (Meta.withNewMCtxDepth do
    let some found ← Meta.synthInstance? type | return false
    Meta.withReducibleAndInstances (Meta.isDefEq found e)) fun _ => return false

/-- `e` without marks. -/
partial def unmarked (e : Expr) : Expr := e.replace fun | .mdata _ b => some (unmarked b) | _ => none

/-- Whether an argument in [ ] of the constant `c` is one that Lean would not put there itself. `seen`: the answers so far, for instances without variables, with the same variables in [ ] around them. -/
def unusualInstance (env : Environment) (seen : IO.Ref (Std.HashMap (ExprStructEq × ExprStructEq) Bool)) (c : Name) (levels : List Level) (args : Array Expr) : MetaM Bool := do
  let some ci := env.toKernelEnv.find? c | return false
  let mut type := ci.type
  for i in [0:args.size] do
    let .forallE _ t b kind := type | break
    type := b
    unless kind.isInstImplicit do continue
    let (wanted, given) := (unmarked ((t.instantiateLevelParams ci.levelParams levels).instantiateRevRange 0 i args), unmarked args[i]!)
    let closed := !wanted.hasFVar && !given.hasFVar
    if closed then if let some usual := (← seen.get)[((⟨wanted⟩ : ExprStructEq), (⟨given⟩ : ExprStructEq))]? then if usual then continue else return true
    let usual ← usualInstance wanted given
    if closed then seen.modify (·.insert (⟨wanted⟩, ⟨given⟩) usual)
    unless usual do return true
  return false

/-- Whether one of the variables in front of `e` is bound in [ ]. -/
def bindsInstance : Expr → Bool
  | .lam _ _ b i | .forallE _ _ b i => i.isInstImplicit || bindsInstance b
  | _ => false

/-- `Meta.transform e post`, with a new memory behind each variable in [ ]: what Lean would take there itself can be another instance than outside. `post` gets a memory of its own, too. -/
partial def transformApart (post : IO.Ref (Std.HashMap (ExprStructEq × ExprStructEq) Bool) → Expr → MetaM TransformStep) (e : Expr) : MetaM Expr := do
  let inside (n : Name) (t b : Expr) (i : BinderInfo) : MetaM Expr := Meta.withLocalDecl n i t fun x => return (← transformApart post (b.instantiate1 x)).abstract #[x]
  let seen ← IO.mkRef {}
  Meta.transform e (post := post seen) (pre := fun e => do
    unless bindsInstance e do return .continue
    match e with
    | .lam n t b i => return .done (.lam n (← transformApart post t) (← inside n t b i) i)
    | .forallE n t b i => return .done (.forallE n (← transformApart post t) (← inside n t b i) i)
    | _ => return .continue)

/-- `e` with marks, so that Lean prints what it leaves out otherwise, for a number can stand there:
the arguments in {} and [] of the author's constants, and of the library's if an instance is among them that is the author's (`ownInstance`) or that Lean would not take itself (`unusualInstance`), or if one of them doesn't follow from what is printed (`sayAll`);
those of everything else that is applied: a variable, or what a function gives back. Lean sees such brackets also behind a name for the type, so its own list is asked here (`getParamKinds`);
the type of a number, if it isn't `Nat`: `(9 : BitVec 3)` is 1, and Lean prints 9; `(2 - 3 : Int)` is below 0, and `2 - 3` isn't;
all of a cast, if it isn't from `Nat` into `Int`: `↑n` is that one;
all of a number that gets its value from such an instance;
the types of the variables of each `fun` that isn't at the head of a definition, so also behind `∃` and in `{x // p x}`: `∃ k : Fin 8, n = k` says that n is below 8, and Lean prints `∃ k, n = ↑k`.
Names are looked up in the kernel's environment: if two files have a private one with the same short name, Lean's own table for printing has only one of them.
`beside`: `e` is the value of a definition, and its type is printed, too. `onlyApplied`: only the marks for what is applied and isn't a constant, and for the variable of `∃`. -/
def withHidden (env : Environment) (e : Expr) (beside onlyApplied : Bool := false) : MetaM Expr := do
  let e ← if onlyApplied then pure e else (sayWhole env beside e).run' {}
  e |> transformApart fun seen e => do
  if e.getAppNumArgs == 0 then return .done e
  let head := e.getAppFn.consumeMData
  -- So many arguments have their brackets in the type of the constant as it is written. The rules for them are below.
  let written := (head.constName?.bind env.toKernelEnv.find?).elim 0 (·.type.getForallBinderNames.length)
  if written < e.getAppNumArgs then
    let kinds ← PrettyPrinter.Delaborator.getParamKinds head e.getAppArgs
    if kinds.size < e.getAppNumArgs || (kinds.extract written e.getAppNumArgs).any (!·.isRegularExplicit) then return .done (.mdata (KVMap.empty.setBool `pp.explicit true) e)
  if onlyApplied then
    -- The author copies this text into a file, and Lean can't find the type of `c` in `∃ c, p` if `p` doesn't use it.
    return .done (if head.isConstOf ``Exists && e.getAppNumArgs == 2 then .app e.appFn! (.mdata (KVMap.empty.setBool `pp.funBinderTypes true) e.appArg!) else e)
  let .const c levels := head | return .done e
  let whole := Expr.mdata (KVMap.empty.setBool `pp.explicit true) e
  if (env.getModuleIdxFor? c).isSome then if ← unusualInstance env seen c levels e.getAppArgs then return .done whole
  if [``OfNat.ofNat, ``Nat.cast, ``Int.cast].contains c && e.getAppNumArgs ≥ 3 then
    -- An instance of the author's gives the number another value, also in `Nat`.
    if ownInstance env e.getAppArgs[if c == ``OfNat.ofNat then 2 else 1]! (number := true) then return .done whole
    if e.getAppArgs[0]!.isConstOf (if c == ``OfNat.ofNat then ``Nat else if c == ``Nat.cast then ``Int else .anonymous) then return .done e
    return .done (if c == ``OfNat.ofNat then .mdata (KVMap.empty.setBool `pp.numericTypes true) e else whole)
  let rec hidden (own : Bool) : Expr → List Expr → Bool
    | .forallE _ _ b i, args => (if own then !i.isExplicit else i.isInstImplicit && args.head?.any (ownInstance env)) || hidden own b args.tail
    | _, _ => false
  return .done (if (env.toKernelEnv.find? c).any (hidden (env.getModuleIdxFor? c).isNone ·.type e.getAppArgs.toList) then whole else e)

/-- So many parts of one term are printed at most. A longer one is refused. -/
def longestPrint : Nat := 1000000

/-- `hide`: as Lean prints it, without the arguments in {} and [] of the author's constants. A private name is printed whole, with its file: two files may use one name, and a public one may be the same.
`beside`: `e` is the value of a definition whose type is printed, too. `what`: the name of what is printed, for a refusal.

The reader must get the whole term, so nothing but a proof may be left out. Lean writes `⋯` for a part that it leaves out, and has three reasons (`omission` in Lean.PrettyPrinter.Delaborator.Basic):
the part is nested deeper than 50, which `pp.deepTerms` turns off; the term has more parts than `pp.maxSteps`, and then this function refuses; or the part is a proof.
Two variables where one stands inside the scope of the other get two names (`pp.safeShadowing`).
It also refuses what Lean can't print at all. `Meta.ppExpr` would give a sentence about that in the place of the term. -/
def shown (env : Environment) (e : Expr) (lctx : LocalContext := {}) (inside : Name := .anonymous) (hide beside : Bool := false) (what : String := "A part of your statement") : IO String := do
  let options := ((((({} : Options).set `pp.proofs false).set `pp.privateNames true).set `pp.deepTerms true).set `pp.maxSteps longestPrint).set `pp.safeShadowing false
  let ctx : Core.Context := { fileName := "", fileMap := default, maxHeartbeats := 0, maxRecDepth := 10000, options, currNamespace := inside }
  let whole : PrettyPrinter.Delaborator.Delab := do
    let text ← PrettyPrinter.Delaborator.delab
    if (← get).steps ≥ longestPrint then throwError "it is too long"
    return text
  let print : MetaM FormatWithInfos := do PrettyPrinter.ppExprWithInfos (← withHidden env e beside (onlyApplied := hide)) (delab := whole)
  let (text, _) ← try (print.run' { lctx }).toIO ctx { env } catch why =>
    let said := (why.toString.splitOn "\n").headD ""
    let reason := if said == "it is too long" then said else if why.toString.startsWith maxRecDepthErrorMessage then "it is nested too deep" else s!"Lean says: {said}"
    fail s!"{what} can't be printed whole ({reason}), and a statement that nobody can read whole gets no verdict. Cut it into smaller definitions, each with a name of its own"
  return text.fmt.pretty 110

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
def certifiedGuarded : Name := claimNs ++ `Memory.CertifiedGuarded
def certifiedVars : Name := claimNs ++ `Memory.CertifiedVars
def certifiedNames : List Name := [claimNs ++ `Memory.Certified, claimNs ++ `Memory.CertifiedVector, certifiedWith, certifiedGuarded, certifiedVars, claimNs ++ `Memory.ShapeCertified]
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

def number (env : Kernel.Environment) (e : Expr) : Option Nat := do
  guard (!e.hasLooseBVars && !e.hasFVar)
  match (Kernel.whnf (.ofKernelEnv env) {} e).toOption with
  | some (.lit (.natVal n)) => some n
  | some (.const ``Nat.zero _) => some 0
  | _ => none

/-- `+ n` behind a place in words, and nothing for 0. -/
def plus (n : Nat) : String := if n == 0 then "" else s!" + {n}"

/-- A `Place` in words, to stand behind "the memory at". What isn't plain is printed as it is. -/
partial def placeInWords (env : Kernel.Environment) (full : Environment) (lctx : LocalContext) (place : Expr) : IO String := do
  let place := ((Kernel.whnf (.ofKernelEnv env) lctx place).toOption).getD place
  let args := place.getAppArgs
  let ns := claimNs ++ `Memory.Place
  if place.isAppOfArity (ns ++ `reg) 1 then return match number env args[0]! with | some r => s!"x{r}" | none => "a register"
  if place.isAppOfArity (ns ++ `belowSP) 1 then if let some n := number env args[0]! then return s!"the stack pointer - {n}"
  if place.isAppOfArity (ns ++ `start) 1 then if let some n := number env args[0]! then return s!"(first instruction + {n})"
  if place.isAppOfArity (ns ++ `thread) 1 then if let some n := number env args[0]! then return s!"(thread register + {n})"
  if args.size == 2 then if let some n := number env args[1]! then
    if place.isAppOfArity (ns ++ `stored) 2 then return s!"the address that stands in memory at {← placeInWords env full lctx args[0]!}{plus n}"
    if place.isAppOfArity (ns ++ `before) 2 then return s!"{← placeInWords env full lctx args[0]!} - {n}"
    if place.isAppOfArity (ns ++ `after) 2 then return s!"{← placeInWords env full lctx args[0]!}{plus n}"
  if place.isAppOfArity (ns ++ `plus) 4 then if let (some o, some z) := (number env args[2]!, number env args[3]!) then
    return s!"{← placeInWords env full lctx args[0]!} + the {z}-byte number without a sign that stands in memory at {← placeInWords env full lctx args[1]!}{plus o}"
  shown full place lctx `CertiFFI.Card.Entry.CallSafety

/-- The areas of memory in the claim `head` of the library, for its condition that they lie apart (`ApartAll`): name, and whether the function writes it.
`meet`: the pairs that need not lie apart, by position from 1 on; 0 is the stack, as in the library. `same`: they may only be one and the same area. `null`: not a claim of this form. `Writes` and `Updates` have such a condition in words of their own, which nobody reads here. -/
def areasOf (env : Kernel.Environment) (full : Environment) (lctx : LocalContext) (head : Name) (arg : Name → Option Expr) : IO Json := do
  let whnf (e : Expr) : Expr := ((Kernel.whnf (.ofKernelEnv env) lctx e).toOption).getD e
  let area (name : String) (writes : Bool) : Json := .mkObj [("name", toJson name), ("writes", toJson writes)]
  let answer (stack tables : Bool) (areas : List Json) (meet : List (Nat × Nat × Bool)) : Json :=
    .mkObj [("stack", toJson stack), ("tables", toJson tables), ("areas", toJson areas), ("meet", toJson (meet.map fun (i, j, same) => Json.mkObj [("first", toJson i), ("second", toJson j), ("same", toJson same)]))]
  let some blocks := arg `blocks | return .null
  let chained := head == claimNs ++ `Memory.Chained
  unless chained || (arg `meet).isSome do return .null
  let some blocks := itemsOf env lctx blocks | return toJson "unknown"
  let some arrays := (arg `arrays).elim (some []) (itemsOf env lctx) | return toJson "unknown"
  let node := if chained then (arg `b).toList else []
  let mut areas := []
  for (x, form, use, node) in blocks.map (·, `Block, 4, false) ++ arrays.map (·, `ArrayArg, 3, false) ++ node.map (·, `Block, 4, true) do
    let x := whnf x
    unless x.getAppFn.isConstOf (claimNs ++ `Memory ++ form ++ `mk) do return toJson "unknown"
    let some use := x.getAppArgs[use]? | return toJson "unknown"
    let some use := (whnf use).constName? | return toJson "unknown"
    let place := whnf x.getAppArgs[if form == `Block then 0 else 1]!
    let name ← if node then pure "each node of the list" else placeInWords env full lctx place
    areas := areas ++ [area name (use != claimNs ++ `Memory.Use.read)]
    if node then areas := areas ++ [area "another node" (use != claimNs ++ `Memory.Use.read)]
  -- `meet` names none of these: they stand behind the others.
  let named (place : Expr) : IO String := placeInWords env full lctx place
  let some coded := (arg `coded).elim (some []) (itemsOf env lctx) | return toJson "unknown"
  for x in coded do
    let some place := (whnf x).getAppArgs[0]? | return toJson "unknown"
    areas := areas ++ [area (← named place) false]
  let some structs := (arg `structs).elim (some []) (itemsOf env lctx) | return toJson "unknown"
  for x in structs do
    let #[first, _, texts, _, buffers] := (whnf x).getAppArgs | return toJson "unknown"
    let some buffers := itemsOf env lctx buffers | return toJson "unknown"
    let first := whnf first
    unless first.isAppOfArity (claimNs ++ `Memory.Block.mk) 7 do return toJson "unknown"
    let some use := (whnf first.getAppArgs[4]!).constName? | return toJson "unknown"
    let name ← named first.getAppArgs[0]!
    areas := areas ++ [area s!"the array of structs at {name}" (use != claimNs ++ `Memory.Use.read)]
    unless (itemsOf env lctx texts).any (·.isEmpty) do areas := areas ++ [area s!"the texts behind the array of structs at {name}" false]
    unless buffers.isEmpty do areas := areas ++ [area s!"the buffers behind the array of structs at {name}" false]
  -- The nodes of a list: how many there are depends on the call.
  let some lists := (arg `lists).elim (some []) (itemsOf env lctx) | return toJson "unknown"
  for x in lists do
    let #[_, node] := (whnf x).getAppArgs | return toJson "unknown"
    let node := whnf node
    unless node.isAppOfArity (claimNs ++ `Memory.Block.mk) 7 do return toJson "unknown"
    let some use := (whnf node.getAppArgs[4]!).constName? | return toJson "unknown"
    areas := areas ++ ["each node of the list", "another node"].map (area · (use != claimNs ++ `Memory.Use.read))
  -- `errnoArea` of the claim: the function may write it, so it must lie apart from all others.
  if let some e := arg `errno then
    if (whnf e).isConstOf ``Bool.true then areas := areas ++ [area "the 4 bytes of `errno`" true]
    else unless (whnf e).isConstOf ``Bool.false do return toJson "unknown"
  let mut meet := []
  if let some pairs := arg `meet then
    let some pairs := itemsOf env lctx pairs | return toJson "unknown"
    for p in pairs do
      let (``Prod.mk, #[_, _, i, rest]) := (whnf p).getAppFnArgs | return toJson "unknown"
      let (``Prod.mk, #[_, _, j, how]) := (whnf rest).getAppFnArgs | return toJson "unknown"
      let (some i, some j) := (number env i, number env j) | return toJson "unknown"
      let how := whnf how
      unless how.isConstOf (claimNs ++ `Memory.Meet.same) || how.isConstOf (claimNs ++ `Memory.Meet.any) do return toJson "unknown"
      meet := meet ++ [(i, j, how.isConstOf (claimNs ++ `Memory.Meet.same))]
  -- `stack` is a number behind the variables for the arguments. What isn't plainly 0 counts as some.
  let mut stack := arg `stack
  for _ in [0:10] do
    if let some e := stack then if let .lam _ _ b _ := whnf e then stack := some b
  let some' (n : Name) : Bool := (arg n).any fun e => (itemsOf env lctx e).all (!·.isEmpty)
  return answer (stack.any fun e => number env e != some 0) (some' `data || some' `vars) areas meet

/-- Pointers of the caller that must not be NULL: `never`, and `empty`: at most if nothing stands there (an array of 0 elements). `buffers`: at most if this struct has no buffer behind the field, or one of 0 bytes. The structs in `blocks` and `structs` say it themselves (`null`), and for the arrays `nullable` names those that may be. `unknown`: the judge can't read it. -/
def notNull (env : Kernel.Environment) (full : Environment) (lctx : LocalContext) (arg : Name → Option Expr) : IO Json := do
  let whnf (e : Expr) : Expr := ((Kernel.whnf (.ofKernelEnv env) lctx e).toOption).getD e
  let items (n : Name) := (arg n).elim (some []) (itemsOf env lctx)
  let memory (n : Name) := claimNs ++ `Memory ++ n
  let (some blocks, some arrays, some structs, some nullable, some coded) := (items `blocks, items `arrays, items `structs, items `nullable, items `coded) | return toJson "unknown"
  let some nullable := nullable.mapM (number env) | return toJson "unknown"
  -- The pointers on the way to a place: `before` and `after` only count from one, and a pointer that is read out of memory at NULL counts as NULL, so that one must not be NULL either.
  -- A place on our own stack is no pointer of the caller, and a place in the table of the program file isn't either.
  let rec way (place : Expr) : Nat → List Expr
    | 0 => [place]
    | n + 1 =>
      let p := whnf place
      if p.isAppOfArity (memory `Place.before) 2 || p.isAppOfArity (memory `Place.after) 2 then way p.appFn!.appArg! n
      else if p.isAppOfArity (memory `Place.stored) 2 then way p.appFn!.appArg! n ++ [p]
      -- The pointer that is moved, and the one behind which the number stands.
      else if p.isAppOfArity (memory `Place.plus) 4 then way p.getAppArgs[0]! n ++ way p.getAppArgs[1]! n
      else if p.isAppOf (memory `Place.belowSP) || p.isAppOf (memory `Place.start) || p.isAppOf (memory `Place.thread) then [] else [p]
  let pointers (place : Expr) : IO (List String) := (way place 100).mapM (placeInWords env full lctx)
  let mut never := []
  let mut empty := []
  let mut buffers := []
  for (b, whole) in blocks.map (·, true) ++ structs.map (fun t => ((whnf t).getAppArgs[0]?.getD t, false)) do
    let b := whnf b
    unless b.isAppOfArity (memory `Block.mk) 7 do return toJson "unknown"
    let null := whnf b.getAppArgs[5]!
    unless null.isConstOf ``Bool.true || null.isConstOf ``Bool.false do return toJson "unknown"
    if null.isConstOf ``Bool.false then
      let names ← pointers b.getAppArgs[0]!
      if whole then never := never ++ names else empty := empty ++ names
  for (a, i) in arrays.zip (List.range arrays.length) do
    let a := whnf a
    unless a.isAppOfArity (memory `ArrayArg.mk) 4 do return toJson "unknown"
    if !nullable.contains i then
      let names ← pointers a.getAppArgs[1]!
      let length := whnf a.getAppArgs[2]!
      -- A text without a limit has its end at least.
      if length.isAppOfArity (memory `Length.upTo) 2 && (whnf length.appArg!).isAppOf ``Option.none then never := never ++ names else empty := empty ++ names
  -- Bytes with a code: the claim says itself that the address is not 0 (`CodedGiven.there`).
  for c in coded do
    let c := whnf c
    unless c.isAppOfArity (claimNs ++ `Joint.CodedArg.mk) 2 do return toJson "unknown"
    never := never ++ (← pointers c.getAppArgs[0]!)
  -- In each struct of an array the pointer to a text (`StructArray.text`).
  for t in structs do
    let t := whnf t
    unless t.isAppOfArity (memory `StructArray.mk) 5 do return toJson "unknown"
    let some behind := itemsOf env lctx t.getAppArgs[4]! | return toJson "unknown"
    let some texts := (itemsOf env lctx t.getAppArgs[2]!).bind (·.mapM (number env)) | return toJson "unknown"
    let first := whnf t.getAppArgs[0]!
    unless first.isAppOfArity (memory `Block.mk) 7 do return toJson "unknown"
    let place ← placeInWords env full lctx first.getAppArgs[0]!
    never := never ++ texts.map fun o => s!"the pointer at offset {o} of a struct of the array at {place}"
    -- Never among `never`: where its struct says 0 bytes, or has no buffer, such a pointer may be NULL.
    for b in behind do
      let b := whnf b
      unless b.isAppOfArity (memory `Buffered.mk) 3 do return toJson "unknown"
      let some o := number env b.getAppArgs[0]! | return toJson "unknown"
      buffers := buffers ++ [s!"the pointer at offset {o} of a struct of the array at {place}"]
  return .mkObj [("never", toJson never.eraseDups), ("empty", toJson empty.eraseDups), ("buffers", toJson buffers.eraseDups)]

/-- The registers of which all 64 bits count in a `Length`: those that give the number of elements, and the one that gives only the greatest number, the limit of a text. A text without an
end mark has exactly as many elements as its limit says, so there it is the number. `none`: a form that is not here, or one that the kernel can't compute. Not in it: addresses, such as an end pointer or the two of
`Limit.minus`. -/
def wholeRegisters (env : Kernel.Environment) (lctx : LocalContext) (length : Expr) : Option (List Nat × List Nat) := do
  let form (type : Name) (e : Expr) : Option (String × Array Expr) := do
    let e ← (Kernel.whnf (.ofKernelEnv env) lctx e).toOption
    let .str before last ← e.getAppFn.constName? | none
    guard (before == claimNs ++ `Memory ++ type)
    return (last, e.getAppArgs)
  match ← form `Length length with
  | ("reg", #[r]) => return ([← number env r], [])
  | ("sum", #[_, terms]) =>
    return (← (← itemsOf env lctx terms).mapM fun t => do
      let (``Prod.mk, #[_, _, _, r]) := (← (Kernel.whnf (.ofKernelEnv env) lctx t).toOption).getAppFnArgs | none
      number env r, [])
  | ("computed", #[amount, _, _, _]) => match ← form `Amount amount with
    | ("reg", #[r, bits, _]) =>
      let (r, bits) := (← number env r, ← number env bits)
      return (if bits < 64 then [] else [r], [])
    | ("stored", #[_, _, _, _]) => return ([], [])
    | _ => none
  | ("upTo", #[stop, limit]) =>
    let limit ← (Kernel.whnf (.ofKernelEnv env) lctx limit).toOption
    if limit.isAppOfArity ``Option.none 1 then return ([], [])
    guard (limit.isAppOfArity ``Option.some 2)
    match ← form `Limit limit.appArg! with
    | ("reg", #[r]) => let r ← number env r; return if (← itemsOf env lctx stop).isEmpty then ([r], []) else ([], [r])
    | ("minus", #[_, _]) => return ([], [])
    | _ => none
  | ("fixed", #[_]) | ("endAt", #[_]) | ("stored", #[_, _, _]) | ("given", #[]) | ("asMany", #[_, _, _]) | ("anywhere", #[_]) => return ([], [])
  | _ => none

/-- The arrays of a claim, not the joint one, whose length (`counts`) or limit (`limits`) is counted with all 64 bits of registers: each in words, and these registers. A caller with a shorter C type
may leave anything in the upper half. `counts` is "unknown" if one of them can't be read. -/
def wholeCounts (env : Kernel.Environment) (full : Environment) (lctx : LocalContext) (arg : Name → Option Expr) : IO (Json × Json) := do
  let unknown : Json × Json := (toJson "unknown", toJson ([] : List String))
  let mut counts : List (String × List Nat) := []
  let mut limits : List (String × List Nat) := []
  -- The claims with one array in registers: with `ends` x`bound` holds the end address. A second array has as many elements.
  if let (some ptr, some bound) := (arg `ptr, arg `bound) then
    let ends := (arg `ends).map fun e => ((Kernel.whnf (.ofKernelEnv env) lctx e).toOption).getD e
    unless ends.all fun e => e.isConstOf ``Bool.true || e.isConstOf ``Bool.false do return unknown
    unless ends.any (·.isConstOf ``Bool.true) do
      let some r := number env bound | return unknown
      for p in [some ptr, arg (.mkSimple "ptr'"), arg `src].filterMap id do
        let some p := number env p | return unknown
        counts := counts ++ [(s!"the array at x{p}", [r])]
  let some arrays := (arg `arrays).elim (some []) (itemsOf env lctx) | return unknown
  for a in arrays do
    let a := ((Kernel.whnf (.ofKernelEnv env) lctx a).toOption).getD a
    unless a.isAppOfArity (claimNs ++ `Memory.ArrayArg.mk) 4 do return unknown
    let some (count, limit) := wholeRegisters env lctx a.getAppArgs[2]! | return unknown
    if count.isEmpty && limit.isEmpty then continue
    let name := s!"the array at {← placeInWords env full lctx a.getAppArgs[1]!}"
    unless count.isEmpty do counts := counts ++ [(name, count)]
    unless limit.isEmpty do limits := limits ++ [(name, limit)]
  return (toJson counts, toJson limits)

/-- The conditions by which a claim of the library, `body`, can leave out inputs: `allowed` with what it stands for, the limits in `inputs`, those of
fields in `blocks`, in `structs` and in the nodes of `lists`, the areas that must lie apart (`areasOf`), and the lengths and limits that are counted with whole registers (`wholeCounts`; the joint claim has its own lists of them). `taken`: where these stand, if not among the arguments of `body`. Not in it: that memory can be read, and the stack. What the judge can't take apart is given back whole. -/
def mayLeaveOut (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (full : Environment) (lctx : LocalContext) (body : Expr) (taken : Option (Name → Expr) := none) : IO Json := do
  let some head := body.getAppFn.constName? | return .mkObj []
  let arg (n : Name) : Option Expr := match taken with
    | some part => if [`allowed, `inputs, `blocks, `arrays, `meet, `stack, `data, `vars, `structs, `lists, `coded, `nullable, `errno].contains n then some (part n) else none
    | none => ((params env head).idxOf? n).bind (body.getAppArgs[·]?)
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
  if taken.isSome then blocks := blocks ++ (arg `structs).toList ++ (arg `lists).toList
  for whole in blocks do
    let each := if [`blocks, `structs, `lists].any (fun n => (arg n).any (· == whole)) then itemsOf env lctx whole else some [whole]
    let parts := each.bind fun bs => bs.mapM fun b => do
      let b ← (Kernel.whnf (.ofKernelEnv env) lctx b).toOption
      let b ← if b.isAppOfArity (claimNs ++ `Memory.StructArray.mk) 5 then (Kernel.whnf (.ofKernelEnv env) lctx b.getAppArgs[0]!).toOption else
        if b.isAppOfArity (claimNs ++ `Memory.ListArg.mk) 2 then (Kernel.whnf (.ofKernelEnv env) lctx b.getAppArgs[1]!).toOption else some b
      guard (b.isAppOfArity (claimNs ++ `Memory.Block.mk) 7)
      itemsOf env lctx b.getAppArgs[3]!
    let more ← some' "fields" whole (parts.map (·.flatten))
    if let [(_, new')] := more then
      out := match out.find? (·.1 == "fields") with
        | some (_, .str old) => out.filter (·.1 != "fields") ++ [("fields", toJson (old ++ ", " ++ (new'.getStr?.toOption.getD "")))]
        | _ => out ++ more
  let null ← if (arg `blocks).isSome || (arg `arrays).isSome then notNull env full lctx arg else pure .null
  let (counts, limits) ← if taken.isNone then wholeCounts env full lctx arg else pure (.null, .null)
  return .mkObj (out ++ [("areas", ← areasOf env full lctx head arg), ("not_null", null), ("counts", counts), ("limits", limits)])

/-- Whether two closed terms, mostly types, are the same for the kernel. -/
def sameType (env : Kernel.Environment) (a b : Expr) : Bool := (Kernel.isDefEq (.ofKernelEnv env) {} a b).toOption == some true

/-- The claims of the library that take a list of called codes. With callees every statement must apply one of
them. -/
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
    `Memory.WorksGuarded,
    `Memory.WorksWith, `Memory.SatisfiableWith, `Memory.CertifiedWith, `Memory.SmallWith, `Memory.WorksVars, `Memory.SatisfiableVars, `Memory.CertifiedVars,
    `Through.WorksBehind, `Through.Witnessed, `Through.CertifiedBehind,
    `Memory.Shaped, `Memory.ShapeSatisfiable, `Memory.ShapeCertified,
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

/-! ### The registers that a claim names

`Claim.reg` gives 0 for a register above x30, and `Claim.Kept 20` says nothing about x18 and x19. Such a theorem isn't false, but its reader may take it for more than it says. So `check` lets the
kernel compute these numbers in every claim of the library that a statement uses, in its premises and in the statements of its callees, too. -/

/-- Where a claim of the library takes such numbers: the position of `kept`, and of each argument that names result registers. `others`: the names of all its other numbers, for the test.
`bits`: the position of the number of bits of its result, if it takes one. In the claims with an `Answer` the widths stand there: the Certified forms check them themselves, for the others it is done in `registersNamed`.
`code`: it is about a code. Without one it is no claim but a part of claims, such as `Kept` itself, which an author can use in words of their own. -/
structure RegisterPlaces where
  code : Bool := false
  kept : Option Nat := none
  bits : Option Nat := none
  results : List (Nat × Name) := []
  others : List Name := []

/-- For a proposition of the library's namespace Claim about a code, or one with a `kept`: where it takes `kept` and results, found by the names and types of its parameters. For everything else `none`.
A new claim that calls them otherwise would be missed here. So `--registers` gives the whole list with all other numbers of each claim, and a test holds it against one written out. -/
def registerPlaces (env : Kernel.Environment) (n : Name) : Option RegisterPlaces := do
  guard (claimNs.isPrefixOf n)
  let mut e := (← env.find? n).type
  let mut out : RegisterPlaces := {}
  let isOption (d : Expr) := d.isAppOfArity ``Option 1 && d.appArg!.isConstOf ``Nat
  for i in [0:300] do
    let .forallE b d body _ := e | break
    if (match d with | .forallE _ _ to _ => to | _ => d).isConstOf (claimNs ++ `Code) then out := { out with code := true }
    if b == `bits && d.isConstOf ``Nat then out := { out with bits := some i }
    if b == `kept && d.isConstOf ``Nat then out := { out with kept := some i }
    else if (b == `result && d.isConstOf ``Nat) || (b == `answer && d.isConstOf (claimNs ++ `Memory.Answer)) || (b == `node && (isOption d || d.isAppOfArity ``Option 1 && d.appArg!.isAppOf ``Prod)) ||
        (b == `results && d.isAppOfArity ``List 1 && d.appArg!.isConstOf (claimNs ++ `Memory.RegBits)) then
      out := { out with results := out.results ++ [(i, b)] }
    else if d.isConstOf ``Nat || isOption d then out := { out with others := out.others ++ [b] }
    e := body
  guard ((out.code || out.kept.isSome) && e == .sort 0)
  return out

/-- What `usesOf` has found: each use of a claim or of a part with `kept`, with its arguments and the variables around it. -/
structure Uses where
  seen : Std.HashSet Expr := {}
  next : Nat := 0
  found : Array (LocalContext × Name × Array Expr) := #[]

/-- Whether a type ends in `Prop`, also behind a definition. -/
partial def endsInProp (env : Kernel.Environment) (lctx : LocalContext) (type : Expr) (depth : Nat := 0) : Bool :=
  match (Kernel.whnf (.ofKernelEnv env) lctx type).toOption with
  | some (.forallE n d b bi) =>
    let x : FVarId := ⟨.num `endsIn depth⟩
    endsInProp env (lctx.mkLocalDecl x n d bi) (b.instantiate1 (.fvar x)) (depth + 1)
  | some e => e == .sort 0
  | none => false

/-- Every use of a claim of the library in `e`, also behind the author's definitions. A proposition of the author's is unfolded with its arguments; of any other definition the body is read once,
as it stands. `codes`: the instructions, which are only numbers. The library's own definitions stay closed. -/
partial def usesOf (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (codes : List Name) (lctx : LocalContext) (e : Expr) : StateM Uses Unit := do
  let e := e.consumeMData.headBeta
  if (← get).seen.contains e then return
  modify fun s => { s with seen := s.seen.insert e }
  let under (n : Name) (d b : Expr) (bi : BinderInfo) : StateM Uses Unit := do
    let x : FVarId := ⟨.num `uses (← get).next⟩
    modify fun s => { s with next := s.next + 1 }
    usesOf env new codes (lctx.mkLocalDecl x n d bi) (b.instantiate1 (.fvar x))
  let args := e.getAppArgs
  match e.getAppFn with
  -- A mark around the head would hide the claim from the arguments behind it.
  | .mdata _ x => return ← usesOf env new codes lctx (mkAppN x args)
  | .const n us =>
    if let some info := new[n]? then
      unless codes.contains n do
        match info with
        | .defnInfo d =>
          if endsInProp env {} d.type then
            if let some more := unfoldOnce env e then return ← usesOf env new codes lctx more
          usesOf env new codes {} d.value
        | .inductInfo v =>
          let mine := mkAppN (.const n us) (args.extract 0 v.numParams)
          unless (← get).seen.contains (.mdata {} mine) do
            modify fun s => { s with seen := s.seen.insert (.mdata {} mine) }
            for c in v.ctors do
              if let some made := env.find? c then
                let mut type := made.type.instantiateLevelParams made.levelParams us
                for a in args.extract 0 v.numParams do
                  if let .forallE _ _ b _ := type then type := b.instantiate1 a
                usesOf env new codes lctx type
        | _ => pure ()
    else if (registerPlaces env n).isSome then
      modify fun s => { s with found := s.found.push (lctx, n, args) }
  | .lam n d b bi | .forallE n d b bi => usesOf env new codes lctx d; under n d b bi
  | .letE _ d v b _ => usesOf env new codes lctx d; usesOf env new codes lctx v; usesOf env new codes lctx (b.instantiate1 v)
  | .proj _ _ x => usesOf env new codes lctx x
  | _ => pure ()
  for a in args do usesOf env new codes lctx a

/-- The number that the kernel computes from `e`. -/
partial def numberIn (env : Kernel.Environment) (lctx : LocalContext) (e : Expr) : Option Nat := do
  guard !e.hasLooseBVars
  match ← (Kernel.whnf (.ofKernelEnv env) lctx e).toOption with
  | .lit (.natVal n) => some n
  | .const ``Nat.zero _ => some 0
  | .app (.const ``Nat.succ _) x => (numberIn env lctx x).map (· + 1)
  | _ => none

/-- The result registers in an `Answer`, each with the bits that the answer speaks of: the lowest one, and how many. A tag counts, too. -/
partial def answerRegisters (env : Kernel.Environment) (lctx : LocalContext) (e : Expr) : Option (List (Nat × Nat × Nat)) := do
  guard !e.hasLooseBVars
  let e ← (Kernel.whnf (.ofKernelEnv env) lctx e).toOption
  let .const n _ := e.getAppFn | none
  let args := e.getAppArgs
  let at_ (i : Nat) : Option Nat := args[i]?.bind (numberIn env lctx)
  let ofAnswer (i : Nat) : Option (List (Nat × Nat × Nat)) := args[i]?.bind (answerRegisters env lctx)
  guard (n.getPrefix == claimNs ++ `Memory.Answer)
  match n.getString!, args.size with
  | "void", 0 => some []
  | "bits", 3 => return [(← at_ 0, ← at_ 1, ← at_ 2)]
  | "wide", 2 => return [(← at_ 0, 0, 64), (← at_ 1, 0, 64)]
  | "input", 2 => return [(← at_ 1, 0, 64)]
  | "elementAt", 3 | "found", 3 => return [(← at_ 2, 0, 64)]
  | "both", 2 => return (← ofAnswer 0) ++ (← ofAnswer 1)
  | "either", 7 => return [(← at_ 0, ← at_ 1, ← at_ 2)] ++ (← ofAnswer 5) ++ (← ofAnswer 6)
  | _, _ => none

/-- The registers that the argument `name` of a claim stands for: a number, an `Answer`, a number or none (`node`), or a list of `RegBits`. Each with the
bits that count, the lowest one and how many; for `result` the claim says how many in its `bits`, so all 64 stand here. -/
def resultRegisters (env : Kernel.Environment) (lctx : LocalContext) (name : Name) (e : Expr) : Option (List (Nat × Nat × Nat)) := do
  if name == `result then return [(← numberIn env lctx e, 0, 64)]
  if name == `answer then return ← answerRegisters env lctx e
  guard !e.hasLooseBVars
  if name == `node then
    match (← (Kernel.whnf (.ofKernelEnv env) lctx e).toOption).getAppFnArgs with
    | (``Option.none, _) => return []
    | (``Option.some, #[_, x]) =>
      -- With linked memory: the register, the kind of the node and the byte in it.
      let x ← (Kernel.whnf (.ofKernelEnv env) lctx x).toOption
      return [(← numberIn env lctx (if x.isAppOfArity ``Prod.mk 4 then x.getAppArgs[2]! else x), 0, 64)]
    | _ => none
  (← itemsOf env lctx e).mapM fun x => do
    let x ← (Kernel.whnf (.ofKernelEnv env) lctx x).toOption
    guard (x.isAppOfArity (claimNs ++ `Memory.RegBits.mk) 4)
    return (← numberIn env lctx x.getAppArgs[0]!, ← numberIn env lctx x.getAppArgs[1]!, ← numberIn env lctx x.getAppArgs[2]!)

/-- Refuses, in every claim of the library that the statement of `what` uses, a `kept` above 18, a result register above x30, a result of 0 bits, and bits above the 64 of a register. Gives back what `check` says in a line below the verdict: the
result registers from x2 on, and the numbers from 20 on behind `Kept`, or behind another part of claims, in the author's own words; `unread`: what stands there and is no number. -/
def registersNamed (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (full : Environment) (codes : List Name) (type : Expr) (what : Name) : IO Json := do
  let ((), uses) := (usesOf env new codes {} type).run {}
  let mut results : List Nat := []
  let mut own : List Nat := []
  let mut unreadOwn : List String := []
  for (lctx, n, args) in uses.found do
    let short := (n.replacePrefix claimNs .anonymous).toString
    let text (e : Option Expr) : IO String := do
      let some e := e | return "missing"
      return (← shown full e lctx `CertiFFI.Card.Entry.CallSafety).replace "\n" " "
    let unread (part : String) (e : Option Expr) : IO Unit := do
      fail s!"{what} uses the claim {short}, and its `{part}` can't be read as a number here: {← text e}. Write the number itself, or a name that stands for one number"
    let some places := registerPlaces env n | continue
    unless places.code do
      let k := places.kept.bind (args[·]?)
      match k.bind (numberIn env lctx) with
      | some k => if k ≥ 20 then own := own ++ [k]
      | none => unreadOwn := unreadOwn ++ [← text k]
      continue
    if let some i := places.kept then
      match args[i]?.bind (numberIn env lctx) with
      | none => unread "kept" args[i]?
      | some k =>
        if k > 18 then
          let written ← text args[i]?
          let written := if written == toString k then "" else s!" (written as {written})"
          let lost := if k == 19 then "x18, which belongs to the system" else if k == 20 then "x18 and x19" else s!"x18 to x{min k 31 - 1}"
          fail (s!"{what} uses the claim {short} with `kept` = {k}{written}. `check` takes at most 18. With {k} the statement doesn't say that the function keeps {lost}" ++
            (if k ≥ 20 then ". C protects x19 to x29 for the caller" else "") ++ ". This says nothing about your proof")
    let nothing (at_ : String) : IO Unit := do
      fail s!"{what} uses the claim {short} for a result of 0 bits{at_}. Any two such results are equal, so the statement says nothing about what the function returns there. Write how many bits of the register count, for example 32 or 64. If the function returns nothing, use a claim with an `Answer`, such as `Memory.Works`, `Memory.WorksSigned` or the joint claim, and write `.void` there. This says nothing about your proof"
    if let some i := places.bits then
      match args[i]?.bind (numberIn env lctx) with
      | none => unread "bits" args[i]?
      | some 0 => nothing ""
      | some _ => pure ()
    for (i, name) in places.results do
      match args[i]?.bind (resultRegisters env lctx name) with
      | none => unread name.toString args[i]?
      | some rs =>
        if let some (r, _) := rs.find? (·.1 > 30) then
          fail s!"{what} uses the claim {short}, and its `{name}` names x{r}. There is no such register: they are x0 to x30. The statement would speak of the number 0 there, not of the function. This says nothing about your proof"
        if let some (r, _) := rs.find? (·.2.2 == 0) then nothing s!" (x{r} in its `{name}`)"
        if let some (r, low, w) := rs.find? (fun x => x.2.1 + x.2.2 > 64) then
          fail s!"{what} uses the claim {short}, and its `{name}` names bits {low} to {low + w - 1} of x{r}. A register has the bits 0 to 63. What lies above them is 0 in the model, whatever the function does. This says nothing about your proof"
        results := results ++ (rs.map (·.1)).filter (· ≥ 2)
  let sorted (l : List Nat) := l.eraseDups.mergeSort (· ≤ ·)
  return .mkObj [("results", toJson (sorted results)), ("kept", toJson (sorted own)), ("unread", toJson unreadOwn.eraseDups)]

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

/-- Whether the type `t` of a constant speaks of the class `slot` anywhere but as the type of one of its own arguments. Then the constant could make a slot. -/
partial def makesSlot (slot : Name) (t : Expr) : Bool :=
  match t with
  | .mdata _ b => makesSlot slot b
  | .forallE _ d b _ => (d.consumeMData != mkConst slot && d.getUsedConstants.contains slot) || makesSlot slot b
  | t => t.getUsedConstants.contains slot

/-- Memory.lean has the class NAME.Selection if the description takes a pointer out of a table by an index. Its claim speaks of the slot that the class
names, so `result` must hold for every one: `∀ [Selection], CLAIM`. A proof for one slot has the same words behind the colon, because Lean's printer leaves out
the slot that it is about. So nothing below the statement may make a slot: then each slot in it is the variable in front. -/
def everySlot (_env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (n : Name) (type : Expr) : IO Unit := do
  let slot := n ++ `Selection
  unless new.contains slot do return
  let .forallE _ d body _ := type.consumeMData | fail s!"{n ++ `result} speaks of one slot of the table only. Prove it for every slot: theorem result [Selection] : ..."
  unless d.consumeMData == mkConst slot do fail s!"{n ++ `result} must begin with [Selection], so that it holds for every slot of the table: theorem result [Selection] : ..."
  if body.consumeMData.isForall then fail s!"{n ++ `result} has a condition behind [Selection]. It must be directly the claim that `memory` printed"
  let mut todo := body.getUsedConstants.toList
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail
    if seen.contains c then continue
    seen := seen.insert c
    let some ci := new[c]? | continue      -- The library is older than this class and can't name it.
    if c == slot || makesSlot slot ci.type then
      fail s!"the statement of {n ++ `result} uses {c}, which can name a slot of the table by itself. The only slot in it may be the one of [Selection] in front"
    let parts := match ci with
      | .defnInfo d => usedBelow slot d.value
      | .opaqueInfo d => d.value.getUsedConstants.toList
      | .inductInfo d => d.ctors      -- What a structure of the author says stands in the type of its constructor.
      | _ => []
    todo := parts ++ ci.type.getUsedConstants.toList.filter (· != slot) ++ todo
where
  /-- The constants of a definition, without the types of its variables that are slots. A field of the slot is exactly `fun x => x.i`; it only reads. -/
  usedBelow (slot : Name) (v : Expr) : List Name := Id.run do
    if let .lam _ d (.proj c _ (.bvar 0)) _ := v then
      if c == slot && d == mkConst slot then return []
    let mut v := v
    let mut out := []
    while v.consumeMData.isLambda do
      let .lam _ d b _ := v.consumeMData | break
      unless d.consumeMData == mkConst slot do out := out ++ d.getUsedConstants.toList
      v := b
    return out ++ v.getUsedConstants.toList

/-- What stands behind [Selection] in a statement about `n` that `everySlot` has compared: the claim for whichever slot. Any other statement stays as it is. -/
def behindSlot (new : Std.HashMap Name ConstantInfo) (n : Name) (target : Expr) : LocalContext × Expr :=
  match target with
  | .forallE x t b bi => if new.contains (n ++ `Selection) && t.consumeMData == mkConst (n ++ `Selection) then
      (({} : LocalContext).mkLocalDecl ⟨`slot⟩ x t bi, (b.instantiate1 (.fvar ⟨`slot⟩)).consumeMData) else ({}, target)
  | _ => ({}, target)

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

/-- For a form that is read before there is a proof: nothing that the statement says may be missing, only proofs. The author's definitions below the statement are searched with their types, the theorems among them by their types alone. -/
def noGap (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (stmt : Expr) (what : Name) : IO Unit := do
  let gap (e : Expr) : Bool := e.getUsedConstants.contains ``sorryAx
  if gap stmt then fail s!"`sorry` stands in the statement of {what} itself. With --form-only only the proof may be missing"
  let holds (n : Name) : Bool := match new[n]? with
    | none => false
    | some (.thmInfo t) => gap t.type
    | some ci => gap ci.type || (ci.value? (allowOpaque := true)).any gap
  if let some n := (reaches env holds stmt).1 then
    fail s!"the statement of {what} uses {n}, and `sorry` stands in it. With --form-only only proofs may be missing: write out what the statement says"

/-- A number as in `0x400780`. -/
def hexadecimal (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- A constant of the program file: its address and its bytes, as check.py read them. -/
abbrev Bytes := Nat × List Nat

/-- A called function that is assumed by its description: name, address, bytes of stack, register and bits of its result, and the addresses of all BLs to it. -/
abbrev Described := String × Nat × Nat × Option (Nat × Nat) × List Nat

/-- The names that make a statement depend on bytes of the program file, or on what a called function is assumed to do. -/
def aboutConstants : List Name := [`FileData, `WorksWith, `SatisfiableWith, `CertifiedWith, `Assumed, `WorksGuarded, `SatisfiableGuarded, `CertifiedGuarded].map (claimNs ++ `Memory ++ ·)

/-- The names that make a statement speak of variables of the program at their place in memory. -/
def aboutVariables : List Name := [`VariableGiven, `VariablesGiven, `VariablesAfter, `WorksVars, `SatisfiableVars, `CertifiedVars].map (claimNs ++ `Memory ++ ·)

/-- Without --constant: bytes of the program file never stand in a statement of the library's words without being compared. -/
def noConstants (env : Kernel.Environment) (stmt : Expr) (what : Name) : IO Unit := do
  if let (some n, _) := reaches env aboutVariables.contains stmt then
    fail s!"the statement of {what} uses {n}, so it speaks of variables of the program. Give each one with --variable. Not together with --callee, --assumed or --library yet"
  if let (some n, _) := reaches env aboutConstants.contains stmt then
    if [`WorksGuarded, `SatisfiableGuarded, `CertifiedGuarded].any (claimNs ++ `Memory ++ · == n) then
      fail s!"the statement of {what} uses {n}. That claim is only for a function that reads the stack guard, or calls one that does, in a file that Linux may load at any address. check.py found no such function here. For a program with fixed addresses the claim for the stack guard is {claimNs ++ `Guarded}"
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
    if let (some n, _) := reaches env (fun n => aboutConstants.contains n || aboutVariables.contains n || n == libraryEnd || libraryNs.isPrefixOf n) a then
      fail s!"the statement of {what} uses {n} beside the lists of assumed functions and constants. Only what stands in these lists is compared"

/-- A variable of the program file: its name, address and size, and whether the file lets the program write there, as check.py read them. -/
abbrev VariableOf := String × Nat × Nat × Bool

/-- One variable of a statement, compared with the program file: name, address, size, and that it lies where the program can write if it may change.
Whether it may change, and the variable built from the file, with the author's division into fields. -/
def compareVariable (env : Kernel.Environment) (what : Name) (item : Expr) (wanted : VariableOf) : IO (Bool × Expr) := do
  let (n, at', size, canWrite) := wanted
  let memory (n : Name) := mkConst (claimNs ++ `Memory ++ n)
  let part (x : Name) := mkApp (memory (`Variable ++ x)) item
  unless sameType env (part `name) (mkStrLit n) do fail s!"a variable in {what} has another name than {n}, given with --variable. Give them in the order of the statement"
  unless sameType env (part `at_) (mkRawNatLit at') do fail s!"in {what}, the variable {n} has another address than in the program file, {hexadecimal at'}"
  unless sameType env (part `size) (mkRawNatLit size) do fail s!"in {what}, the variable {n} has another size than in the program file, {size} bytes"
  let changes := sameType env (part `written) (mkConst ``Bool.true)
  unless changes || sameType env (part `written) (mkConst ``Bool.false) do fail s!"in {what}, the variable {n} must say with true or false whether it may change"
  if changes && !canWrite then fail s!"in {what}, the variable {n} may change, and in the program file it lies in memory that can't be written"
  return (changes, mkAppN (memory `Variable.mk) #[mkStrLit n, mkRawNatLit at', mkRawNatLit size, part `parts, mkConst (if changes then ``Bool.true else ``Bool.false)])

/-- With `variable:` the statement must be `Memory.CertifiedVars` without signed return addresses and without called codes, at load address 0, with exactly these
constants, exactly these variables in this order, and this code. These arguments are built here, and the kernel compares. Two things of a variable come from the
statement: how it is divided into fields, and whether it may change; the second is refused if the file doesn't let the program write there. The rest of the statement may not speak of
constants or variables in memory again. The answer: for each variable, whether it may change. -/
def variablesShape (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (code : Name) (constants : List Bytes) (wanted : List VariableOf) (stmt : Expr) (what : Name) :
    IO (List Bool) := do
  let e := behindUser env new stmt
  unless e.getAppFn.constName? == some certifiedVars && !new.contains certifiedVars && (env.find? certifiedVars).isSome do
    fail s!"with --variable, the statement of {what} must be {certifiedVars}, with nothing in front of it"
  let args := e.getAppArgs
  let names := params env certifiedVars
  unless names.extract 0 6 == #[`signs, `base, `data, `vars, `f, `reaches] && args.size == names.size do
    fail s!"judge.lean does not know this form of {certifiedVars}"
  let bits (w n : Nat) := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit w) (mkRawNatLit n)
  let list (type : Expr) (es : List Expr) := es.foldr (fun e l => mkApp3 (mkConst ``List.cons [0]) type e l) (mkApp (mkConst ``List.nil [0]) type)
  let memory (n : Name) := mkConst (claimNs ++ `Memory ++ n)
  unless sameType env args[0]! (mkConst ``Bool.false) do
    fail s!"the statement of {what} is about a function that signs its return address. With --variable that is not supported yet"
  unless sameType env args[1]! (bits 64 0) do fail s!"the load address in {what} must be 0: this program file has fixed addresses"
  unless args[4]!.consumeMData == mkConst code do fail s!"the claim in {what} must be about {code} itself, written as that name"
  unless (listItems args[5]!).any (·.isEmpty) do
    fail s!"the statement of {what} names called codes. With --variable that is not supported yet: write the empty list, []"
  codesOK env new [code] stmt what
  let some tables := listItems args[2]! | fail s!"in {what}, write the list of constants out in place: [A, B]"
  unless tables.length == constants.length do
    fail s!"{what} names {tables.length} constants, and {constants.length} are given with --constant. Give each one that the statement names, once and in its order"
  let builtTables := constants.map fun (at', raw) =>
    mkApp2 (memory `Constant.mk) (mkRawNatLit at') (list (mkApp (mkConst ``BitVec) (mkRawNatLit 8)) (raw.map (bits 8)))
  for ((item, own), (at', raw)) in (tables.zip builtTables).zip constants do
    unless sameType env item own do
      fail s!"a constant in {what} is not the one given with --constant at this place in the list, {raw.length} bytes at {hexadecimal at'}"
  let some items := listItems args[3]! | fail s!"in {what}, write the list of variables out in place: [A, B]"
  unless items.length == wanted.length do
    fail s!"{what} names {items.length} variables, and {wanted.length} are given with --variable. Give each one that the statement names, once and in its order"
  let mut built : List Expr := []
  let mut written : List Bool := []
  for (item, one) in items.zip wanted do
    let (changes, own) ← compareVariable env what item one
    built := built ++ [own]
    written := written ++ [changes]
  let whole := mkAppN (mkConst certifiedVars) (#[mkConst ``Bool.false, bits 64 0, list (memory `Constant) builtTables, list (memory `Variable) built, mkConst code] ++ args.extract 5 args.size)
  unless sameType env stmt whole do fail s!"the statement of {what} is not the claim that judge.lean builds from the program file"
  for a in args.extract 5 args.size do
    if let (some n, _) := reaches env (fun n => aboutConstants.contains n || aboutVariables.contains n || n == libraryEnd || libraryNs.isPrefixOf n) a then
      fail s!"the statement of {what} uses {n} beside the lists of constants and variables. Only what stands in these lists is compared"
  return written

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

/-- What `check` compiled alone, `wanted`, against the constants of the author: each name must say the same in both. For Memory.lean this is the description
of the memory of `fn`, for Model.lean of an assumed function the type of its model. Lean reads these files behind others of the author, and they could give the
text another meaning. What the author adds and nothing uses is not looked for: it changes no constant. -/
def sameDescription (wanted there : Std.HashMap Name ConstantInfo) (fn part : String) : IO Unit := do
  let needed := if part == "Memory" then "Mem" else "model"
  unless wanted.contains (`OpenDoor ++ .str (.str .anonymous fn) needed) do fail s!"the description of the memory of {fn} declares nothing"
  for (n, ci) in wanted.toArray.qsort fun a b => Name.lt a.1 b.1 do
    let some ci' := there[n]? | fail s!"OpenDoor/{fn}/{part}.lean does not declare {n}, which belongs to its description. Run `memory` again"
    unless sameConstant ci ci' do
      if part == "Model" then fail s!"{n} in OpenDoor/{fn}/Model.lean must be a definition with the type that `memory --assumed` printed"
      fail s!"{n} in OpenDoor/{fn}/Memory.lean does not say what the description says. Something in a file that it imports, such as OpenDoor/{fn}/Paths.lean, changes how Lean reads it. Take it out, or run `paths` again"

/-- The classes of the author: their types that stand in [] somewhere, for Lean gives each field of a class such an argument. The text has no list of classes, and
nobody would have to believe one. A class matters here only because Lean does not print what stands in [].
The kernel does not look at the kind of brackets. If somebody has changed it in the text, the line ATTENTION about this class is missing, but `shown` prints the instance all the same. -/
def classesIn (new : Std.HashMap Name ConstantInfo) : NameSet := Id.run do
  let mut found : NameSet := {}
  for (_, ci) in new do
    let mut type := ci.type
    while type.isForall do
      if type.bindingInfo!.isInstImplicit then
        if let some c := type.bindingDomain!.getForallBody.getAppFn.constName? then
          if new[c]?.any (· matches .inductInfo _) then found := found.insert c
      type := type.bindingBody!
  return found

/-- The front of all names in shared files, and of their modules. -/
def sharedNs : Name := `OpenDoor.Shared

/-- The definitions of each shared file, by the name of the file. `shared`: what `check` compiled alone, before any other file of the author. So where a definition comes from is read there, and
never from its name. Refused: a shared file that imports a file of a function; a definition in OpenDoor/Shared/X.lean that is not under OpenDoor.Shared.X; one that says something else among the
constants of the proof; one under OpenDoor.Shared that no shared file declares; an axiom below anything in such a file, beyond the standard ones. Theorems may have any name: Lean itself
writes some about the library's definitions into the file that first needs them, and what a statement says never rests on one. -/
def sharedIn (dir : System.FilePath) (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (shared : List (String × System.FilePath)) : IO (List (String × NameSet)) := do
  if shared.isEmpty then return []
  let spoken (n : Name) : Name := (privateToUserName? n).getD n
  let modules := shared.map fun (x, _) => sharedNs ++ .mkSimple x
  for (m, names) in ← importsIn (dir / "imports") do
    if modules.contains m then
      if let some i := names.find? fun i => i.getRoot == `OpenDoor && !modules.contains i then
        fail s!"{m} imports {i}. A shared file may import only the library and other shared files"
  let mut found : List (String × NameSet) := []
  for (x, file) in shared do
    let ns := sharedNs ++ .mkSimple x
    let place := s!"OpenDoor/Shared/{x}.lean"
    let mut own : NameSet := {}
    let mut every : List Name := []
    for (n, ci) in (← constantsIn file).toArray.qsort fun a b => Name.lt a.1 b.1 do
      if new.contains n then every := n :: every
      if ci matches .thmInfo _ then continue
      if ci matches .axiomInfo _ then fail s!"{place} declares {spoken n} without a proof or a value"
      if ci matches .opaqueInfo _ then fail s!"{place} declares {spoken n} in a form that nobody can open (`opaque` or `partial`). Write an ordinary definition"
      unless ns.isPrefixOf (spoken n) do fail s!"{place} declares {spoken n}. Everything in this file must stand in the namespace {ns}, so that its name says where it comes from"
      let some there := new[n]? | fail s!"{spoken n} of {place} is not among the constants of the proof, or the library has a constant of this name"
      unless sameConstant ci there do fail s!"{spoken n} says something else in the proof than in {place}"
      own := own.insert n
    let (_, axioms) ← below env every
    let extra := axioms.filter fun a => ![``propext, ``Classical.choice, ``Quot.sound].contains a
    unless extra.isEmpty do fail s!"axioms beyond the standard ones in {place}: {extra.toList}"
    found := found ++ [(x, own)]
  for (n, ci) in new.toArray.qsort fun a b => Name.lt a.1 b.1 do
    if !(ci matches .thmInfo _) && sharedNs.isPrefixOf (spoken n) && !found.any (·.2.contains n) then
      fail s!"your files declare {spoken n}, and no shared file does. Names under {sharedNs} belong to the files in OpenDoor/Shared alone"
  return found

/-- The library, the library with every constant of the author sent through a new kernel, and these constants. `dir` holds the text and the list of imports.
`refusal`: the words for a module that imports another one than `mods` and the library. `alone`: the descriptions that check.py has compiled alone. Last: the functions
whose description declares `Within`. The text can't say this: if `Within` is missing there, that must not mean that nobody has to prove it. -/
unsafe def load (dir : System.FilePath) (mods : List Name) (refusal : Name → Name → String) (alone : List (String × String × System.FilePath) := []) (inParts : Bool := false) :
    IO (Environment × Kernel.Environment × Std.HashMap Name ConstantInfo × List Name) := do
  let mut imports : Array Import := #[{ module := `CertiFFI.Card.Entry.CallSafety.Claim }, { module := `CertiFFI.Card.Entry.CallSafety.LayoutPlan }]
  let given ← importsIn (dir / "imports")
  for m in mods do
    unless (given.filter (·.1 == m)).length == 1 do fail s!"nobody has said what {m} imports"
  for (m, names) in given do
    unless mods.contains m do fail s!"{m} is not a module of this check"
    for i in names do
      if mods.contains i then continue
      unless roots.contains i.getRoot do
        fail (refusal m i)
      unless imports.any (·.module == i) do imports := imports.push { module := i }
  -- The notations of the library, for printing. The user's modules are not among the imports.
  enableInitializersExecution
  let library ← importModules imports {} (loadExts := true)
  let new := (← constantsIn (dir / "text")).filter fun n _ => !library.contains n
  let mut stated : List Name := []
  for (fn, part, file) in alone do
    let wanted ← constantsIn file
    sameDescription wanted new fn part
    let ns := `OpenDoor ++ .mkSimple fn
    if part == "Memory" && wanted.contains (ns ++ `Within) then stated := ns :: stated
  let replayed ← checkAgain library.toKernelEnv new inParts
  -- `ownMeanings` and `shown` must know the classes of the author, too. Nothing else of theirs gets into this environment.
  let known := (classesIn new).foldl (fun env c => classExtension.addEntry env { name := c, outParams := #[], outLevelParams := #[] }) library
  return (known, replayed, new, stated)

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
def canDiffer (env : Kernel.Environment) (c : Name) : Bool :=
  c != ``Decidable && (env.find? c).any fun ci => !ci.type.getForallBody.isProp

/-- What gives a sign, a number or another part of a class a meaning of the author's: an instance that is not one of the library's own instances, also of a class of the author's. Lean
prints such a sign like the ordinary one. `parts`: what is printed or reached, with the name of the constant that it belongs to. An instance of the
author is given by its name, and everything else with the place where it stands. Instances of the classes in `data` are not counted. -/
def ownMeanings (library : Environment) (env : Kernel.Environment) (parts : Array (Name × Expr)) (data : List Name := []) : Array String := Id.run do
  let known := (Meta.instanceExtension.getState library).instanceNames
  let isMeaning (n : Name) : Bool := (env.find? n).any fun ci => (classOf library env ci.type).any fun c => canDiffer env c && !data.contains c
  let mut found := #[]
  for (place, e) in parts do
    for n in e.getUsedConstants do
      if library.contains n then
        -- One of the library's that the author made an instance is not among `known`, and a constructor isn't either.
        unless known.contains n || isMeaning place || !isMeaning n do found := found.push s!"{n} in {place}"
      else if isMeaning n && !(isMeaning place && (env.find? n).any (· matches .ctorInfo _)) then
        -- A value of an own class made in place: its constructor stands there, and the reader knows the class.
        found := found.push (match env.find? n with | some (.ctorInfo c) => s!"{c.induct} (a value made in place)" | _ => s!"{n}")
      -- An instance can also come out of a proof that there is one, or be bound. Then only its class is named.
      if !isMeaning place && !data.contains n && library.contains n && canDiffer env n && isClass library n then found := found.push s!"{n} in {place}"
  return found.foldl (fun acc x => if acc.contains x then acc else acc.push x) #[]

/-- For printing only: everything that the kernel has checked, with the notations of the library and the classes of the author (see `load`). To print `(g x).1` Lean needs the type of `g x`.
If the type of `g` is a definition of the author's, Lean must be able to open it. -/
def withNames (library : Environment) (env : Kernel.Environment) : Environment := Id.run do
  -- `ofKernelEnv` would be shorter, but there Lean can't look for instances (`usualInstance`). Nothing is checked here: what can't be added is missing, and then `shown` refuses.
  let add (full : Environment) (d : Declaration) : Option Environment := (full.addDeclCore 0 10000 d none (doCheck := false)).toOption
  let mut full := library
  let mut types : List InductiveVal := []
  for ci in env.constants.foldStage2 (fun l _ ci => ci :: l) [] do
    match ci with
    | .defnInfo v => full := (add full (.defnDecl v)).getD full
    | .thmInfo v => full := (add full (.thmDecl v)).getD full
    | .opaqueInfo v => full := (add full (.opaqueDecl v)).getD full
    | .axiomInfo v => full := (add full (.axiomDecl v)).getD full
    | .inductInfo v => if v.all.head? == some v.name then types := v :: types
    | _ => pure ()      -- Lean makes constructors and recursors with their type.
  -- A type can mention another one, which must be there first.
  for _ in [0:types.length] do
    let mut later := []
    for v in types do
      let all := v.all.filterMap fun n => match env.find? n with | some (.inductInfo one) => some one | _ => none
      let parts : List InductiveType := all.map fun one => { name := one.name, type := one.type, ctors := one.ctors.filterMap fun c => (env.find? c).map fun ci => { name := c, type := ci.type } }
      match add full (.inductDecl v.levelParams v.numParams parts v.isUnsafe) with
      | some more => full := more
      | none => later := v :: later
    if later.length == types.length then break
    types := later
  return full

def standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The type for `Example.can_hold` as an author can paste it: `(fun x => a) b` reduced, and `++` in the place of the model's own `+++`,
which stands for the same operation and is known only after an `open`. -/
def pasted (env : Environment) (e : Expr) : IO String := do
  let (e, _) ← (Core.betaReduce e).toIO { fileName := "", fileMap := default } { env }
  return (← shown env e (hide := true)).replace " +++" " ++"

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
  let (by', want, left) ← conditionsHold env new (withNames library env) code result canHold v.type (!own.isEmpty) false known
  return .mkObj [("shown_by", toJson by'), ("wanted", toJson want), ("left_out", toJson left), ("own", toJson own.size)]

/-- What the statement `N.statement`, a proposition, leaves out, in the words that `check` gets, for tests. `check` never calls this. -/
unsafe def leftOutOnly (dir : System.FilePath) (mods : List Name) (n : Name) : IO Json := do
  let (library, env, new, _) ← load dir mods fun m i => s!"{m} imports {i}, which is not of the library and not in the list"
  let some (.defnInfo d) := new[n ++ `statement]? | fail s!"{n}.statement is missing, or it is not a definition"
  everySlot env new n d.value
  let (slots, target) := behindSlot new n d.value.consumeMData
  mayLeaveOut env new (withNames library env) slots (behindUser env new target)

/-- For tests, `--registers DIR MODULE,... [NAMESPACE ...]`: every claim of the library about a code, and every part of claims with `kept`, with the names of `kept` and of its results, behind the
stroke those of its other numbers; and for each NAMESPACE what `registersNamed` says to the proposition `NAMESPACE.statement`, or if there is none to the theorem `NAMESPACE.result`. `check` never
calls this. -/
unsafe def registersOnly (dir : System.FilePath) (mods : List Name) (names : List Name) : IO Json := do
  let (library, env, new, _) ← load dir mods fun m i => s!"{m} imports {i}, which is not of the library and not in the list"
  let claims := env.constants.toList.filterMap fun (n, _) => do
    guard (!new.contains n && !(claimNs ++ `Memory.Tests).isPrefixOf n)
    let p ← registerPlaces env n
    let names := (if p.kept.isSome then [`kept] else []) ++ p.results.map (·.2)
    return ((n.replacePrefix claimNs .anonymous).toString, toJson s!"{if p.code then "" else "no claim: "}{" ".intercalate (names.map toString)} | {" ".intercalate (p.others.map toString)}")
  let answers ← names.mapM fun n => do
    let (what, type) ← match new[n ++ `statement]?, new[n ++ `result]? with
      | some (.defnInfo d), _ => pure (n ++ `statement, d.value)
      | _, some (.thmInfo t) => pure (n ++ `result, t.type)
      | _, _ => fail s!"{n} has neither a definition statement nor a theorem result"
    let said ← try registersNamed env new (withNames library env) [] type what catch e => pure (toJson e.toString)
    return (n.toString, said)
  return .mkObj [("claims", .mkObj claims), ("answers", .mkObj answers)]

/-- What `ownAssumptions` finds in the theorem `result` alone, for tests. `check` never calls this. -/
unsafe def assumptionsOf (dir : System.FilePath) (mods : List Name) (result : Name) : IO Json := do
  let (library, env, new, _) ← load dir mods fun m i => s!"{m} imports {i}, which is not of the library and not in the list"
  let some (.thmInfo v) := (if new.contains result then env.find? result else none) | fail s!"{result} is missing, or it is not a theorem"
  if v.type.getUsedConstants.contains (claimNs ++ `Anywhere) then fail s!"{result} speaks of every load address. This command does not know that form, `check` does"
  let (lctx, own) ← ownAssumptions env new v.type result
  let full := withNames library env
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
  discard <| askKernel env declName type value why

def checkKernelBoolBase (env : Kernel.Environment) (declName : Name) (test : Expr) (why : String) : IO Unit := do
  let bool := mkConst ``Bool
  let yes := mkConst ``true
  let long := mkApp (mkConst ``BitVec) (mkRawNatLit 64)
  let type := mkForall `base .default long (mkApp3 (mkConst ``Eq [1]) bool test yes)
  let value := mkLambda `base .default long (mkApp2 (mkConst ``Eq.refl [1]) bool yes)
  discard <| askKernel env declName type value why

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
      discard <| askKernel env `OpenDoorArguments type value s!"{what}: for a file that is loaded at any address, `inputs`, `blocks` and `arrays` may name only the registers x0 to x7, at most 64 blocks and arrays are allowed, the `parts` of a block must lie inside it, in order and without overlap, each at a multiple of its size (1, 2, 4 or 8 bytes), and every pointer or length in memory must be one of the `parts` of a declared block that is read, or the length may be the first element of its own array (Claim.Memory.byArguments)"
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
      if let (some bad, _) := reaches env (fun m => aboutConstants.contains m || aboutVariables.contains m || m == libraryEnd || libraryNs.isPrefixOf m) x then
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
    checkKernelBool env `OpenDoorHeaderSound (mkAppN (memory `Works.headerSound) #[blocks, arrays, inputs, meet, kept, answer, results, mkRawNatLit stackNum, mkConst ``Bool.false, mkConst ``Bool.false])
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

/-- AArch64 instructions that sign or authenticate the return address (paciasp, pacibsp, autiasp, autibsp, retaa, retab). -/
def signingWords : List Nat := [0xD503233F, 0xD503237F, 0xD50323BF, 0xD50323FF, 0xD65F0BFF, 0xD65F0FFF]
def signedClaims : List Name := [`FrameSigned, `Memory.WorksSigned].map (claimNs ++ ·)

/-- For a function that reads the stack guard (itself or through a function it calls). Refuse the statement `stmt` of `what` unless it is
`Memory.CertifiedGuarded` about `code`, with this `slot`, these tables, `expectedSigns`, and a list of called codes that is `callees`, each once,
each at the same load address. The certificate gives the load address to nothing but the functions. `slot` is the place that check.py read from
the relocation for the guard. True if the statement says that a return address is signed. -/
def guardedShape (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (code : Name) (slot : Nat) (constants : List Bytes) (callees : List Name)
    (expectedSigns : Bool) (stmt : Expr) (what : Name) (allCodes : List Name := callees) (readsOwn : Bool := true) : IO Bool := do
  let whyGuard := if readsOwn then s!"{code} reads the stack guard" else s!"{code} calls a function that reads the stack guard"
  unless (env.find? certifiedGuarded).isSome && !new.contains certifiedGuarded do
    fail s!"{whyGuard}. So the statement of {what} must be {certifiedGuarded}. Import CertiFFI.Card.Entry.CallSafety.GuardedAnywhere"
  let e := behindUser env new stmt
  unless e.getAppFn.constName? == some certifiedGuarded do
    fail s!"{whyGuard}, and Linux may load this file at any address. So the statement of {what} must be {certifiedGuarded}, with nothing in front of it"
  let args := e.getAppArgs
  let names := params env certifiedGuarded
  unless names.extract 0 5 == #[`signs, `slot, `data, `f, `reaches] && args.size == names.size do fail s!"judge.lean does not know this form of {certifiedGuarded}"
  let signs ← if sameType env args[0]! (mkConst ``true) then pure true else if sameType env args[0]! (mkConst ``false) then pure false else
    fail s!"in {what}, write `true` or `false` for `signs`"
  if signs && !expectedSigns then
    fail s!"in {what}, `signs` is `true`, but neither {code} nor any called function signs its return address (write `false`)"
  if !signs && expectedSigns then
    fail s!"in {what}, `signs` is `false`, but {code} or a called function signs its return address (write `true`)"
  unless sameType env args[1]! (mkRawNatLit slot) do
    fail s!"the slot in {what} is not the place that the program file names for the address of the stack guard, {hexadecimal slot}"
  unless args[3]!.consumeMData == mkConst code do fail s!"the claim in {what} must be about {code} itself, written as that name"
  let bits (w n : Nat) := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit w) (mkRawNatLit n)
  let list (type : Expr) (es : List Expr) := es.foldr (fun e l => mkApp3 (mkConst ``List.cons [0]) type e l) (mkApp (mkConst ``List.nil [0]) type)
  let memory (n : Name) := mkConst (claimNs ++ `Memory ++ n)
  let some items := listItems args[2]! | fail s!"in {what}, write the list of constants out in place: [A, B]"
  unless items.length == constants.length do
    fail s!"{what} names {items.length} constants, and {constants.length} are given with --constant. Give each one that the statement names, once and in its order"
  let built := constants.map fun (at', raw) => mkApp2 (memory `Constant.mk) (mkRawNatLit at') (list (mkApp (mkConst ``BitVec) (mkRawNatLit 8)) (raw.map (bits 8)))
  for ((item, own), (at', _)) in (items.zip built).zip constants do
    unless sameType env item own do fail s!"a constant in {what} is not what the program file has at {hexadecimal at'}. Give them in the order of the statement"
  let .lam _ _ called _ ← lambdas env new s!"the list of called codes in {what}" 1 args[4]! | fail s!"in {what}, write the list of called codes as fun base => [A.code base, B.code base]"
  let some reachedItems := listItemsPlain called | fail s!"in {what}, write the list of called codes out in place: fun base => [A.code base, B.code base]"
  let mut named : List Name := []
  for x in reachedItems do
    let some c := match x.consumeMData with
        | .app g b => if b.consumeMData == .bvar 0 then g.consumeMData.constName? else none
        | _ => none
      | fail s!"in {what}, write each called code as `NAME.code base`, with the bound load address itself. It is {x}"
    unless callees.contains c && c != code do
      fail s!"in {what}, the list of called codes names {c}. It may name only the code of a function that {code} reaches (given with --callee), and not {code} itself"
    if named.contains c then fail s!"in {what}, the list of called codes names {c} twice"
    named := c :: named
  for c in callees do
    unless named.contains c do fail s!"the list of called codes in {what} leaves out {c}, which the function reaches"
  let builtReached := named.reverse.map fun c => Expr.app (mkConst c) (.bvar 0)
  let long := mkApp (mkConst ``BitVec) (mkRawNatLit 64)
  let whole := mkAppN (mkConst certifiedGuarded) (#[mkConst (if signs then ``true else ``false), mkRawNatLit slot, list (memory `Constant) built, mkConst code,
    mkLambda `base .default long (list (mkConst (claimNs ++ `Code)) builtReached)] ++ args.extract 5 args.size)
  unless sameType env stmt whole do fail s!"the statement of {what} is not the claim that judge.lean builds from the program file"
  for (n, a) in (names.zip args).extract 5 args.size do
    let mut used := a.getUsedConstants
    for c in reached new a do
      if let some ci := new[c]? then used := used ++ ci.type.getUsedConstants ++ (ci.value? (allowOpaque := true)).elim #[] (·.getUsedConstants)
    for m in used do
      let some ci := env.find? m | fail s!"unknown constant {m}"
      if m == code || callees.contains m || allCodes.contains m || (claimNs ++ `Code).isPrefixOf m || !new.contains m && (← isCode env ci.type) then
        fail s!"in {what}, `{n}` speaks of a code ({m}). For a file that is loaded at any address only the claim itself may"
    if let (some bad, _) := reaches env (fun m => aboutConstants.contains m || aboutVariables.contains m || m == libraryEnd || libraryNs.isPrefixOf m) a then
      fail s!"in {what}, `{n}` uses {bad} beside its slot and its list of constants. Only what stands there is compared"
  return signs

/-! ## The joint claim: a file that is loaded at any address, with everything that such a function may need, in ONE statement -/

def jointNs : Name := claimNs ++ `Joint
def certifiedJoint : Name := jointNs ++ `CertifiedJoint

/-- A function of another library that the compared code calls through a stub, as check.py read it: its name, the name of the contract, the address of the stub,
and the places in the file of every BL to it, of every jump to it in a called function, and of every jump to it in the function itself. -/
structure Far where
  name : String
  contract : String
  start : Nat
  calls : List Nat
  inner : List Nat
  jumps : List Nat
  /-- The slot of its stub, if the loader fills it only at the first call (a file linked without -z now). -/
  late : Option Nat := none
  deriving Lean.FromJson

/-- Places in the program: calls, jumps with which a called function ends, and jumps with which the function itself ends. -/
structure Sites where
  calls : List Nat
  inner : List Nat
  jumps : List Nat
  deriving Lean.FromJson

/-- A function given with --exit and its address in the program file: at its first instruction the statement may end. `trap`: a BRK of the checked function itself, given with --trap. -/
structure Leaving where
  name : String
  start : Nat
  trap : Bool
  deriving Lean.FromJson

/-- What check.py has read from the program file for the joint claim. `moved`: Linux may load the file at any address. `links`: (place, address) for each place of 8 bytes where the loader writes its own start plus
this address, as far as the compared code loads them. `registers`: all instructions of the compared code that call (`blr`) or jump (`br`) to an address in a register. `exits`: the places where the statement may end, in the order of --exit.
`codes`: (address, number of instructions) of each compared function. `loose`: the addresses of those that no `bl` and no plain jump reaches, so only a pointer can lead there. `own`: the functions of `far` whose code stands in the file itself, if it is loaded at any address: no description of them is a reviewed one. `guarded`: the file has the mark for BTI. -/
structure JointFacts where
  moved : Bool
  slot : Option Nat
  signs : Bool
  links : List (Nat × Nat)
  far : List Far
  registers : Sites
  exits : List Leaving
  codes : List (Nat × Nat)
  loose : List Nat
  guarded : Bool
  own : List String
  /-- Each place of 8 bytes from which the compared code loads the address of a variable that the loader finds by its name (--outer, outer.py): its distance from the first instruction of the function, and the name. -/
  outer : List (Nat × String)
  /-- The distances in `outer` at which the address of a FUNCTION stands, or of a variable that this file has itself. For the statement it is a number, so the header names only the place: memory behind it may lie in this file and move with it. -/
  outerCode : List Nat
  /-- The variables of this file given with --variable that have exactly 8 bytes and lie behind the first instruction of the function: the distance from it, and the name. -/
  ownPlaces : List (Nat × String) := []
  /-- `check --form-only`: read the statement alone. The answer then carries another claim name, so nothing that asks for the claim takes it for a verdict. -/
  formOnly : Bool
  deriving Lean.FromJson

/-- A buffer behind a field of each struct (`Buffered`): the offset of the address, offset and size of the field with the number of bytes, and `only`: offset, size and values of the field that says which structs have it. -/
structure BufferText where
  pointer : Nat
  count : Nat
  size : Nat
  only : Option (Nat × Nat × List (Nat × Nat))
  deriving ToJson

/-- One array of structs in words, as the kernel computes it from the statement. Nobody has compared it with the C type. `whole`: registers of which all 64 bits count for the number of structs. -/
structure StructsText where
  start : String
  size : Nat
  align : Nat
  fields : List (Nat × Nat × Nat × List (Nat × Nat))
  written : Bool
  count : String
  whole : List Nat
  ends : Bool
  texts : List Nat
  gone : Bool
  buffers : List BufferText
  deriving ToJson

/-- A kind of node: offset, size, how many, and the covered values of each field. `written`: the function reads and changes these nodes, else it only reads them. -/
structure NodeText where
  size : Nat
  align : Nat
  fields : List (Nat × Nat × Nat × List (Nat × Nat))
  written : Bool
  deriving ToJson
/-- A pointer from a node (kind `source`, at `offset`) to a node (kind `target`, `into` bytes behind its start). -/
structure LinkText where
  source : Nat := 0
  offset : Nat
  target : Nat := 0
  into : Nat := 0
  deriving ToJson
/-- What hangs together by pointers, for joint.py: plain data, so that the words need not know in which form of the claim it was written. `first`: each first pointer, in a register or at an offset behind a pointer (`pointerAt`), and the kind of node to which it leads.
`orders`: for each condition `ListOrder.holds` that `listOrders` finds in `allowed`: the offset of the pointer back, and where the pointer to the last node stands. `ends`: at each call the way along the links ends with a 0 pointer. Today it is one list: one kind of node, one link, one first pointer. -/
structure ListText where
  nodes : List NodeText
  links : List LinkText
  first : List ((String × Option Nat) × Nat)
  orders : List (Nat × String × Option Nat) := []
  ends : Bool := true
  deriving ToJson

/-- What the answer says of an author's description beside the statement: the blocks and then the arrays that it names (the kind of `use`: `read`, `update` or `fill`; place and size in words), `deals` for a function that deals with blocks of memory (`.dealing`): the places where a block may stand that it takes back, the alignment of a new one, and its position in `assumed`; the program's variables with whether it may change them, and whether it gives a number in v0.
`reviewed`: name, description and model are those of the library's reviewed list, and what the model leaves open is free. `chosen`: its model depends on `Choice`. `follows`: the reviewed functions whose free answer this model uses, too. `keeps`: registers that the function leaves alone beyond the calling convention; check.py looks at its code for them. `format`: the bytes of the one format for which a reviewed description of `reviewedForms` stands. `saved`: for those of `reviewedSaved` how many of its arguments stand in saved registers.
`shared`, `adds`: see there. `position`: which entry of `assumed` it is. `calls`: the places of its calls, only if the function stands there several times; then each entry is told by itself, for one can be reviewed and another not. -/
structure DescribedFound where
  who : String
  position : Nat := 0
  calls : List Nat := []
  memory : List (String × String)
  deals : Option (List String × Nat × Nat) := none
  /-- Memory that the function lends (`lends`): where each piece begins, in words, its size and its alignment; and the position of the function in `assumed`. -/
  lends : Option (Nat × List (String × Nat × Nat)) := none
  vars : List (String × Bool) := []
  float : Bool
  library : Bool
  oneHeap : Bool := false
  reviewed : Bool := false
  chosen : Bool := true
  follows : List String := []
  keeps : List Nat := []
  /-- "Or it does not come back": the function may end the program. -/
  mayEnd : Bool := false
  format : Option (List Nat) := none
  saved : Option Nat := none
  /-- The shared file from which description and model are taken as they stand, and the names of both (`sharedOnes`). -/
  shared : Option (String × Name × Name) := none
  /-- What the header itself says of this function, beside description and model: every other field of its entry. -/
  adds : List (String × Expr) := []

/-- What the judge has read in the statement for check.py. `rooms`: for each assumed function, in the order of the statement, its name and the stack that the author gives it. `pointers`: the same for each function
behind a pointer: where its address stands, the stack, whether it may change the library's memory, and its places in the program. `anyChoice`: the claim holds for each choice of the models.
`system`: those of `rooms` and `pointers` that may make system calls. `errno`: our own function works with `errno`. `errnoOf`: for each described function what its description says of `errno`: `told` (its value afterwards), `any` (it may leave anything there), `same` (it changes nothing of the library's memory). `points`: (where the pointer stands, the address in the file that it holds). `lands`: the places of the compared code whose page is assumed not to be guarded.
`handed`: for each block that the caller hands over, where the pointer to it stands, and how many bytes the statement asks for. `buts`: (where such a pointer stands, a struct, n): it hands over nothing if it is the address of byte n of that struct. `takes`: the function that takes blocks back, and the number of the argument that names the block.
`entries`: the same for `handedFrom`, one for each entry in its order; then `handed` and `buts` are empty. `shown`: its entries that need an example of their own, each with its position.
`gives`: malloc and calloc, if the statement assumes them, each with its position in `assumed`; and the allocator of the program's own. `allocators`: what the author says of that one (`ownAllocator`). `named`: if there is one, the blocks, arrays, structs and coded bytes of the header in words, for of all of them it is assumed that it leaves them alone. `untold`: each array of the header whose length the caller chooses (`.given`): `read` or `update`, and its elements and place in words.
`moved`: each array of the header that begins at a pointer plus a number from memory (`.plus`): its elements and length, the pointer, and the number, in words.
`contracts`: those of `pointers` whose address stands in a variable of the program: the contract that the statement gives them (malloc, calloc or free), the name of the variable, and the position in `assumed`. `holders`: those of `pointers` that the author describes and whose address stands in a variable, with the name of the variable.
`loads`, `stores`: the entries of `unalignedLoads` and `unalignedStores` in the header, each with the code that its first number means, and the number of the instruction.
`begins`: each block, array and array of structs of the header, with the number of which its address must be a multiple (`BlockGiven.aligned`, `ArrayGiven.aligned`).
`counts`: each array of the header whose length is counted with all 64 bits of registers, and these registers. `limits`: the same for the limit of a text. `codes`: each entry of `coded`, and the author's rule for where its bytes end. `anything`: bytes of the caller that may hold anything afterwards (`loose`, `.scratch`).
`cases`: what `.either` in the result leaves open (`Answer.untold`): which bits of which register, and the values of which they hold one. `tells`: the registers of the result of which not all 64 bits are told, each with the bits that are, as (lowest bit, how many). `shifts`: a pointer that is never aligned, and by how many bytes it is more than a multiple of which number (`shifted`). `void`: the header names no result. -/
structure JointFound where
  errno : Bool
  errnoOf : List (String × String)
  system : List String
  written : List Bool
  vectors : String
  oneAnswer : Bool
  counted : Bool
  rooms : List (String × Nat)
  unlisted : List String
  pointers : List (String × Nat × Bool × Sites)
  described : List DescribedFound
  anyChoice : Bool
  structs : List StructsText
  lists : List ListText
  exits : List (String × List (Nat × Nat))
  /-- Numbers in `exits`: the traps at which the statement doesn't say what stands in the memory that it names (`Header.untold`). -/
  darkTraps : List Nat
  /-- The blocks at `.thread`: distance from the thread register, size, and whether the function may write there. -/
  threads : List (Nat × Nat × Bool)
  threadKept : Bool
  /-- No call comes back: `.never`. -/
  never : Bool
  points : List (String × Nat)
  lands : List Nat
  handed : List (String × Nat)
  buts : List (String × String × Nat)
  entries : List Json
  shown : List (Nat × Expr)
  takes : Option (String × Nat)
  /-- A second function that takes blocks back (see `twoTake`). -/
  alsoTakes : List (String × Nat)
  gives : List (String × Nat)
  allocators : List Json
  named : List String
  untold : List (String × String)
  moved : List (String × String × String) := []
  /-- For each entry of `JointFacts.outer`: the name, the distance, whether the header describes the variable itself, too, the assumed functions of which the claim assumes that they don't change it, and the structs behind it that the header names: of them the claim assumes the same. -/
  outer : List (String × Nat × Bool × List String × List String) := []
  /-- The variables of this file through which the address of an assumed function is found: the name, the distance from the first instruction, the assumed functions of which the claim assumes that they change neither it nor the structs behind it, and these structs. -/
  pointed : List (String × Nat × List String × List String) := []
  /-- The assumed functions whose address is found from this file on: the function, the name that the file has for the place, and `true` if the loader writes the address of the function itself there. -/
  reached : List (String × String × Bool × String) := []
  contracts : List (String × String × String × Nat)
  holders : List (String × String) := []
  loads : List (Name × Nat) := []
  stores : List (Name × Nat) := []
  begins : List (String × Nat) := []
  counts : List (String × List Nat) := []
  limits : List (String × List Nat) := []
  codes : List (String × Expr) := []
  anything : List String := []
  cases : List (String × List (Nat × Nat)) := []
  tells : List (Nat × List (Nat × Nat)) := []
  shifts : List (String × Nat × Nat) := []
  void : Bool := false
  free18 : Bool := false

/-- Claims of the library beside the joint one that this check supports only if they stand here: `CertifiedGuarded` (a stack guard, `guard:`) and `CertifiedVars` (`variable:`). check.py reads this list, too. -/
def claimsOpen : List Name := [`CertifiedGuarded, `CertifiedVars]

/-- THE OPEN PART of the joint claim. What is not named here is refused: a field must then have the library's own default value, compared by the kernel. joint.py reads this list, too.
Plain names are fields of `Header`. `assumed.X`: a field of `Assumption`; `assumed.behind`: a function behind a pointer; `assumed.behindVar`: one whose address stands in a variable of the program: malloc, calloc and free with the contract of the library, or a function that the author describes (`.described`); `assumed.described`: one at a known address without a contract of the library; `assumed.system`: such a described function may make system calls (`.system .none`); `described.X`: a field of the author's description of such a function. `written`: memory
of the caller that the function changes. `arrays.more`, `assumed.more`: more than one. `length.X`, `answer.X`: a kind of length or result. `choice`: models chosen from a type of the author's.
`handed`: blocks of memory that the caller hands over, and ONE assumed function that takes such blocks back (`.system (.takes r)`, as `free`). `handedPlaces` and `takesBack` look at both. `handed.X`: a kind of entry in `handedFrom`. `handed.node`: the node of the list that a search finds, alone and only for `free` of the C library. `gives`: new blocks, from malloc and calloc with the contract of the library (`.system (.gives ..)`). `gaveNew` asks for one more theorem for each of them. `gives.moves`: a function of the program's own that makes a block larger or smaller (`.allocator (.moves ..)`). `known.realloc`: the one of the C library, called at a fixed place, beside at most one that hands out blocks and one that takes them back. Closed: `.gives` and `.moves` for a function that the author describes; for such a one there is `assumed.dealing`.
`arrays.before`, `.after`, `.stored`, `.belowSP`: an array that does not start where a register points; `arrays.plus`: one that begins at a pointer plus a number from memory, only for an array of the header (`arrayForms`), and joint.py says what it means (`JointFound.moved`); `arrays.wide`: elements of more than one byte; `arrays.stop`: another end than the byte 0; `arrays.limit`: a greatest length. `length.given`: the caller chooses the length, and the function isn't told it. Only for an array of the header that is read or updated (`arrayForms`), and joint.py says what it means (`JointFound.untold`).
`assumed.dealing`: a function whose description says which blocks of memory it hands out and takes back (`.dealing`, `.system (.told ..)`). It is open together with `described.oneHeap`: with a second function that deals with blocks, each one that the author describes must say that all belong to one allocator. `dealtNew` asks for one more theorem for each.
`assumed.lends`: memory that a described function at a known address does not hand out, but shows: the caller may read it (`lentMemory`). `lentNew` asks for one more theorem for each. Closed for a function with several entries.
`described.vars`: variables of the program that the called function reads or changes, each one also in the header's `vars` (`describedVariables`).
`described.arrays`: in the forms that are open for the arrays of the header (`arrayForms` checks both). `use.X`: what a described function does with a block or an array; closed: `.scratch`, for then nothing says what is left there. `changed.X`: a kind of length for an array that it changes. Closed: `.upTo` and `.stored`, whose length stands in memory, where the function itself might overwrite it (`.stored` is open if the count lies in a block that it only reads, see `countStays`); `.endAt`, which hangs on another pointer; `.given` and `.anywhere`. `counted.X`: where the number behind `.computed` stands, for an array that it changes; closed for the same reason, with the same exception: `.stored`. `described.float`: a double in v0.
`assumed.twice`: two or more entries for one function that is named by its place, described, and only called (`Assumption.onlyCalled`): the place of a call tells which description counts.
`known.X`: a contract of the library. `structs.more`: more than one array of structs; `structs.X`: a way to count them, texts behind their fields, an array of which nothing is said afterwards, or buffers behind their fields. The last ones not beside blocks of the heap, see `jointShape`.
`lists`: ONE list linked by pointers (`listText`), with a link that points to the start of the next node, beside no new blocks. Closed: `lists.more`, and the header's `nodes` (a node as a result).
`coded`: with it, the claim lets a plain load state the alignment 1. Such a listing gets here only with --any-address for that load; joint.py names each of them in the answer, and `sameCode` compares the alignments with what `listing` writes.
`unalignedLoads`, `unalignedStores`: each load or store that states the alignment 1 is named in the header. Lean compares the two lists with the listings (`alignedBoth`); joint.py compares them with --any-address and prints each entry.
Whoever opens --any-address for the joint claim must first print each such load, also those of the called functions.
OPEN ON PURPOSE without a name here: a model may read the plain numbers in x0 to x7 (`Seen.x`). The theorem holds for every value of them. `inputs` would only leave calls out.
`moves.exits`: exits beside an allocator of the program's own that moves a block. `handed.exits`: exits beside a block of the caller that such a function gets, see `jointShape`; with a function that takes blocks back they stay closed. Both stay closed for `realloc` of the C library.
`outer`: a place of the program's own table, counted from the first instruction (`Place.start`), where the loader writes the address of a variable by its name, and that variable. Only as `Place.startOK` allows; `jointShape` compares the places with the file, both ways.
Whoever opens a name adds the trials for it (tricks_open.py has one for each closed name). -/
def jointOpen : List Name :=
  [`fixed, `anywhere, `outer, `code, `reaches, `signs, `data, `links, `points, `lands, `slots, `vars, `guard, `assumed, `exits, `traps, `untold, `threads, `threadKept, `never, `blocks, `arrays, `written, `nullable, `coded, `unalignedLoads, `unalignedStores, `inputs, `meet, `free18, `kept, `answer, `results, `vectors, `listed, `structs, `lists, `handed, `handed.unless, `handed.computed, `handed.array, `handed.each, `handed.node, `gives, `gives.listed, `gives.exits, `gives.own, `gives.moves, `moves.exits, `handed.exits, `gives.exits.anywhere,
   `structs.more, `structs.is, `structs.endsAt, `structs.until, `structs.texts, `structs.gone, `structs.buffers, `errno, `described.errno,
   `arrays.before, `arrays.after, `arrays.stored, `arrays.belowSP, `arrays.plus, `arrays.wide, `arrays.stop, `arrays.limit, `arrays.more, `length.fixed, `length.reg, `length.endAt, `length.sum, `length.stored, `length.computed, `length.upTo, `length.given, `length.asMany, `length.anywhere,
   `answer.void, `answer.bits, `answer.wide, `answer.input, `answer.elementAt, `answer.found, `answer.both, `answer.either,
   `assumed.more, `assumed.twice, `assumed.jumps, `assumed.inner, `assumed.keepsAt, `assumed.behind, `assumed.behindVar, `assumed.described, `assumed.dealing, `assumed.lends, `described.oneHeap, `assumed.system, `choice, `described.blocks, `described.arrays, `described.float, `described.library, `described.inputs, `described.answer, `described.allowed, `described.vars, `described.mayEnd,
   `use.read, `use.update, `use.fill, `changed.fixed, `changed.reg, `changed.sum, `changed.computed, `changed.asMany, `counted.reg,
   `known.strlen, `known.strcmp, `known.strchr, `known.memcmp, `known.memmove, `known.memcpy, `known.memset, `known.errnoLocation, `known.free, `known.malloc, `known.calloc, `known.realloc, `known.reallocarray]

/-- The variables of `outer` that may stand beside an assumed function which may change the C library's memory: that it leaves them alone is an assumption, and it is known for no others. -/
def outerBeside : List String := ["stdin", "stdout", "stderr"]

/-- The fields of `Header` that say what the author claims, or on which condition. They are printed with the statement, and nobody can compare them with the file. -/
def jointAuthor : List Name := [`blocks, `arrays, `nullable, `coded, `inputs, `meet, `free18, `kept, `answer, `results, `vectors, `listed, `structs, `lists, `errno, `untold, `threadKept]
/-- So many bytes below the stack pointer glibc's loader may change at the first call of a function (2.39-0ubuntu8.9; handbook, "The loader at a first call"). -/
def loaderRoom : Nat := 976
/-- Registers that it changes besides x16, x17 and x18, which no entry can keep. -/
def loaderChanges : List Nat := [10, 11, 12, 13, 14, 15]
/-- The fields that `jointShape` compares with the program file. -/
def jointCompared : List Name := [`code, `reaches, `signs, `data, `links, `points, `lands, `slots, `vars, `guard, `assumed, `exits, `traps, `unalignedLoads, `unalignedStores]
/-- Parts of the claim that this check does not know yet. Opening them needs more than a name in `jointOpen`. -/
def jointUnknown : List Name := [`nodes]
def assumptionFields : List Name := [`entry, `room, `calls, `jumps, `inner, `keeps, `outside, `says, `lends]
def describedFields : List Name := [`blocks, `arrays, `nullable, `coded, `vars, `library, `inputs, `floats, `answer, `float, `fpcr, `errno, `allowed, `oneHeap, `mayEnd]

/-- What stands at the head of a closed part of a statement, as the kernel computes it. -/
def headOf (env : Kernel.Environment) (what : String) (e : Expr) : IO Expr :=
  match Kernel.whnf (.ofKernelEnv env) {} e with
  | .ok e => return e.consumeMData
  | .error _ => fail s!"the kernel can't read {what}"

partial def listOf (env : Kernel.Environment) (what : String) (e : Expr) : IO (List Expr) := do
  match (← headOf env what e).getAppFnArgs with
  | (``List.cons, #[_, x, rest]) => return x :: (← listOf env what rest)
  | (``List.nil, _) => return []
  | _ => fail s!"{what} is not a list that the kernel can compute"

partial def natOf (env : Kernel.Environment) (what : String) (e : Expr) : IO Nat := do
  match ← headOf env what e with
  | .lit (.natVal n) => return n
  | .const ``Nat.zero _ => return 0
  | .app (.const ``Nat.succ _) x => return (← natOf env what x) + 1
  | _ => fail s!"{what} is not a number that the kernel can compute"

/-- The arguments of a structure's constructor by their names. Refused unless the structure has just these fields. -/
def fieldsOf (env : Kernel.Environment) (what : String) (type : Name) (fields : List Name) (e : Expr) : IO (Name → Expr) := do
  let e ← headOf env what e
  let make := type ++ `mk
  unless e.isAppOf make do fail s!"{what} is not a {type} that the kernel can compute"
  let args := e.getAppArgs
  let names := params env make
  unless args.size == names.size && names.all fields.contains && fields.all names.contains do
    fail s!"judge.lean does not know this form of {type}: it has the fields {names}"
  return fun n => ((names.idxOf? n).bind (args[·]?)).getD (mkConst ``False)

/-- Refuse each field of `fields` that `jointOpen` does not name, unless it has the default value of the library. A field without a default must be named. `prefix`: what stands before the field in `jointOpen`. -/
def closedFields (env : Kernel.Environment) (what : String) (type : Name) (front : Name) (fields : List Name) (part : Name → Expr) : IO Unit := do
  for n in fields do
    unless jointOpen.contains (front ++ n) && !jointUnknown.contains (front ++ n) do
      let usual := type ++ n ++ `_default
      unless (env.find? usual).isSome && sameType env (part n) (mkConst usual) do
        fail s!"`{n}` in {what} is not opened yet: this check doesn't support that part of the claim"

/-- Refuse `e` unless `jointOpen` names its constructor behind `front`. -/
def closedKind (env : Kernel.Environment) (what : String) (front : Name) (e : Expr) : IO Unit := do
  let some (.str _ kind) := (← headOf env what e).getAppFn.constName? | fail s!"the kernel can't compute {what}"
  unless jointOpen.contains (front ++ kind.toName) do fail s!"`.{kind}` in {what} is not opened yet: this check doesn't support that part of the claim"

/-- The last part of the name of the example for new memory (`gaveNew`): the function's name, or its position in `assumed` if it is known only by a pointer, for that name has blanks. `moves`: for a function that makes a block larger or smaller. -/
def gaveName (who : String) (at_ : Nat) (moves : Bool := false) : String :=
  let kind := if moves then "moves" else "gives"
  if who.any (· == ' ') then s!"{kind}_at_{at_}" else s!"{kind}_{who}"

/-- Is this `.library (.allocator ...)`, an allocator of the program's own? -/
def isOwnAllocator (env : Kernel.Environment) (field : String) (says : Expr) : IO Bool := do
  if says.isAppOfArity (jointNs ++ `Says.library) 1 then return (← headOf env field says.appArg!).getAppFn.isConstOf (jointNs ++ `Known.allocator) else return false

/-- Two forms of the claim for functions that hand out or take back blocks are closed by their names, each with its reason, unless they are open: `.dealing` (`assumed.dealing`), and `.library (.allocator ...)` (`gives.own`). `says`: what the header says about the function, as the kernel computes it. -/
def closedSays (env : Kernel.Environment) (who field : String) (says : Expr) : IO Unit := do
  if says.getAppFn.isConstOf (jointNs ++ `Says.dealing) && !jointOpen.contains `assumed.dealing then
    fail s!"{field}: `.dealing` for {who} is not opened yet. There the author says which blocks the function hands out and takes back, and this check can't say in words yet what that assumes"
  if (← isOwnAllocator env field says) && !jointOpen.contains `gives.own then
    fail s!"{field}: `.library (.allocator ...)` for {who} is not opened yet. It assumes that a function of the program hands out new memory as malloc does, and this check can't say in words yet what that assumes"

/-- What a listed call has left in memory (`Reply.left`, and what reads it) is closed by its name. Those bytes are read from the run, nobody promises them, and this check can't say so in words yet. Looked at: every part of the statement, and all of the author's own definitions behind it.
Whoever takes a whole reply apart, or builds one, has `left` in hand as well, so that is closed, too; `r.x0`, `r.x1`, `r.v0` and `r.errno` stay open. Proofs are not looked at: they say nothing to the reader.
A comparison of two whole replies isn't caught; it also compares `left`.
OPEN: `r.lent header j at n`, the memory that a listed call lends. That it can be read, and what is assumed of it, joint.py says in words. Only with the header of this very statement, `header`: another one could give the function another description, and so other bytes of `left` would be read as lent ones. `lenders`: does one function lend at all?
`Reply.dealt` is closed, too: it is empty for every function but one with `.told`, and `listed` may not name such a one, so a sentence about it would look like one about the new blocks and say nothing. -/
def closedReply (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (what : Name) (parts : Array (Name × Expr)) (header : Expr) (lenders : Bool) : IO Unit := do
  let reply := jointNs ++ `Reply
  let lent := reply ++ `lent
  -- Each use in the one form that is open is taken out, with its header; what is left over is another use.
  let other (e : Expr) : Bool := ((e.replace fun x => if x.isAppOfArity lent 2 && lenders && !x.appArg!.hasLooseBVars && sameType env x.appArg! header then some x.appFn!.appArg! else none).getUsedConstants).contains lent
  let left := [`left, `word, `element].map (reply ++ ·) ++ [`leftBy, `leftBlock, `leftArray, `leftCount].map (jointNs ++ ·)
  let whole := [`mk, `casesOn, `rec, `recOn].map (reply ++ ·)
  let place := (params env (reply ++ `mk)).idxOf? `left
  let blocks := (params env (reply ++ `mk)).idxOf? `dealt
  for (n, a) in parts do
    -- An inductive or a structure says what it says in the types of its constructors.
    let behind := (reached new a).flatMap fun c => match (new[c]? : Option ConstantInfo) with
      | some (.defnInfo d) => #[d.type, d.value]
      | some (.opaqueInfo d) => #[d.type, d.value]
      | some (.ctorInfo d) => #[d.type]
      | some (.inductInfo d) => #[d.type]
      | _ => #[]
    for e in #[a] ++ behind do
      let used := e.getUsedConstants
      let field := (e.find? fun x => match x with | .proj s i _ => s == reply && some i == place | _ => false).isSome
      if used.any left.contains || field then
        fail s!"`{n}` in {what} reads what a listed call has left in memory (`Reply.left`). That is not opened yet: nobody promises those bytes, and this check can't say so in words yet"
      if other e then
        if !lenders then fail s!"`{n}` in {what} reads memory that a call has lent (`Reply.lent`), and no function in `assumed` lends any (`lends`)"
        fail s!"`{n}` in {what} reads lent memory (`Reply.lent`) in a form that this check doesn't support. Write `r.lent header j at n`, with the header of this statement"
      if used.contains (reply ++ `dealt) || (e.find? fun x => match x with | .proj s i _ => s == reply && some i == blocks | _ => false).isSome then
        fail s!"`{n}` in {what} reads which blocks a listed call has handed out or taken back (`Reply.dealt`). That list is empty for every call that `listed` may name, so it would say nothing. For a new block from malloc or calloc read `r.x0`: 0 is NULL, everything else its address"
      if used.any whole.contains then
        fail s!"`{n}` in {what} takes a whole reply of a listed call apart, or builds one, and so has `Reply.left` in hand. That is not opened yet. Name the parts that you need: `r.x0`, `r.x1`, `r.v0`, `r.errno`"

/-- Whether a place is counted from the first instruction: `(d, [])` for `.start d` itself, `(d, [0])` for what the pointer there leads to, `(d, [0, 8])` for what the pointer at byte 8 of that leads to, and so on.
Every other form with a start in it is refused, as `Place.startOK` does. -/
partial def startOf (env : Kernel.Environment) (what : String) (e : Expr) : IO (Option (Nat × List Nat)) := do
  let place (n : Name) := claimNs ++ `Memory ++ `Place ++ n
  let e ← headOf env what e
  if e.isAppOfArity (place `start) 1 then return some (← natOf env what e.appArg!, [])
  let inner := if e.isAppOfArity (place `stored) 2 || e.isAppOfArity (place `before) 2 || e.isAppOfArity (place `after) 2 then [e.appFn!.appArg!]
    else if e.isAppOfArity (place `plus) 4 then [e.getAppArgs[0]!, e.getAppArgs[1]!] else []
  let found ← inner.filterMapM (startOf env what)
  match found with
  | [] => return none
  | [(d, steps)] => if e.isAppOfArity (place `stored) 2 then
      let o ← natOf env what e.appArg!
      if o == 0 || !steps.isEmpty then return some (d, steps ++ [o])
  | _ => pure ()
  fail s!"{what} has a place that is counted from the first instruction (`.start`) in a form that is not supported. Only `.start d`, the 8 bytes with the address of the variable, `.stored (.start d) 0`, the variable itself, and `.stored p o` for a pointer at byte `o` of one of these, are"

/-- The struct to which a pointer leads that is found from the variable `name` on: `[8]`, the pointer at byte 8 of the variable; `[8, 16]`, the one at byte 16 of the struct to which that one leads. -/
def structBehind (name : String) (ways : List Nat) : String := ways.foldl (init := "") fun before o =>
  let pointer := if o == 0 then "" else s!"byte {o} of "
  if before.isEmpty then if o == 0 then s!"the struct that the variable {name} points to" else s!"the struct to which {pointer}the variable {name} points"
  else s!"the struct to which {if o == 0 then "the first pointer in " else pointer}{before} points"

/-- The same struct in few words, for the name of a function: that stands in many lines. -/
def structShort (name : String) (ways : List Nat) : String := ways.foldl (init := "") fun before o =>
  if before.isEmpty then s!"the struct behind {if o == 0 then "" else s!"byte {o} of "}{name}" else s!"the struct behind byte {o} of {before}"

/-- The function whose address stands at the last of these offsets. -/
def functionBehind (name : String) (ways : List Nat) : String :=
  let last := ways.getLast?.getD 0
  if ways.length ≤ 1 then s!"the function whose address stands {if last == 0 then "in" else s!"at byte {last} of"} the variable {name}"
  else s!"the function at byte {last} of {structShort name ways.dropLast}"

/-- The author's own description of a function, and for `.dealing` the places where a block may stand that it takes back. -/
def ownDescription (says : Expr) : Option (Expr × Option Expr) :=
  if says.isAppOfArity (jointNs ++ `Says.described) 1 then some (says.appArg!, none)
  else if says.isAppOfArity (jointNs ++ `Says.dealing) 2 then some (says.appFn!.appArg!, some says.appArg!) else none

/-- Contracts of the C library that make a block larger or smaller. -/
def movingContracts : List String := ["realloc", "reallocarray"]
/-- May this assumed function make system calls? `outside`, as the kernel computes it. `description`: what the author says about the function, if it is no contract of the library.
`.system .none` is open for described functions only. That such assumptions, all together, can hold is proved once: `example_can_hold` in JointClaimOwn.lean, with these two conditions as its premise `plain`.
OPEN: `.takes`, for functions that take back a block of the caller (`takesBack`), and `.gives` for malloc and calloc with the contract of the library. For these two `own_exists` is not enough: it shows the assumptions together only with an allocator that never gives a block. So `gaveNew` asks for a theorem more.
`.moves` for realloc and reallocarray with the contract of the library: `gaveNew` asks for the example with a real old block. For an allocator of the program's own `ownAllocator` looks at it.
`.told`, for a function whose description says what it does with blocks, is open if `assumed.dealing` is; `dealsWith` looks at it.
`late`: the function stands behind a slot that the loader fills at the first call. Then `.system .none` is open for the contracts of the library, too, and `own_exists` in JointClaimOwnAll.lean shows that they can hold together.
CLOSED: `.moves` and `.gives` for a function that the author describes. -/
def systemCalls (env : Kernel.Environment) (who field : String) (outside : Expr) (description : Option (Name → Expr)) (contract : String := "") (late : Bool := false) : IO Bool := do
  let what := s!"`outside` of {who} in {field}"
  let must := match contract with
    | "malloc" => s!"{what} must be `.system (.gives (.reg 0))`: the contract of {who} hands out a new block, of as many bytes as x0 says"
    | "calloc" => s!"{what} must be `.system (.gives (.times 0 1))`: the contract of {who} hands out a new block, of x0 times x1 bytes"
    | "realloc" => s!"{what} must be `.system (.moves 0 (.reg 1))`: the contract of {who} makes the block in x0 larger or smaller, to as many bytes as x1 says"
    | "reallocarray" => s!"{what} must be `.system (.moves 0 (.times 1 2))`: the contract of {who} makes the block in x0 larger or smaller, to x1 times x2 bytes"
    | _ => s!"{what} must be `.system (.takes 0)`: the contract of {who} takes back the block in x0"
  let asked := contract == "malloc" || contract == "calloc"
  let kind ← headOf env what outside
  if kind.isConstOf (jointNs ++ `Outside.quiet) then
    if contract == "free" || movingContracts.contains contract || asked then fail must
    -- `Assumption.sound` refuses it, too; here it gets its reason. The library's theorem on such assumptions is only proved for functions with system calls.
    if let some told := description then
      unless sameType env (told `mayEnd) (mkConst ``Bool.false) do
        fail s!"the description of {who} in {field} says `mayEnd`, and {what} is `.quiet`. A function that may end the program makes a system call: give it with system calls, `outside := .system .none` and `library := true`"
    return false
  unless kind.isAppOfArity (jointNs ++ `Outside.system) 1 do fail s!"the kernel can't compute {what}. Write `.quiet` or `.system .none`"
  let blocks ← headOf env what kind.appArg!
  -- The kernel compares all of it with what the library says: the block in x0, the size in x1 (for reallocarray x1 times x2) with 64 bits each, and the address as C promises it.
  if movingContracts.contains contract then
    unless sameType env blocks (.app (mkConst (jointNs ++ `Known.blocks)) (mkConst (jointNs ++ `Known ++ contract.toName))) do fail must
    unless jointOpen.contains `assumed.system do fail s!"system calls are not opened yet: {what} must be `.quiet`"
    return true
  let takes := blocks.isAppOfArity (jointNs ++ `Blocks.takes) 1 && jointOpen.contains `handed
  -- The second argument is what is assumed about the address: for malloc and calloc what C promises (`.c`), and nothing else.
  let gives ← if asked && blocks.isAppOfArity (jointNs ++ `Blocks.gives) 2 && jointOpen.contains `gives then
    pure ((← headOf env what blocks.appArg!).isConstOf (jointNs ++ `Align.c)) else pure false
  if asked && blocks.isAppOf (jointNs ++ `Blocks.gives) && !gives then fail must
  let dealing := blocks.isAppOfArity (jointNs ++ `Blocks.told) 2 && jointOpen.contains `assumed.dealing
  if blocks.isAppOf (jointNs ++ `Blocks.told) && !dealing then
    fail s!"{what}: `.told` is not opened yet. It is for functions whose description says which blocks they hand out and take back, and this check can't say in words yet what that assumes"
  if !takes && !gives && [`gives, `takes, `moves].any fun n => blocks.getAppFn.isConstOf (jointNs ++ `Blocks ++ n) then
    if jointOpen.contains `handed then fail s!"{what}: functions that hand out new blocks of memory are not opened yet{if jointOpen.contains `gives then ", but for malloc, calloc, realloc and reallocarray given with --library" else ""}. This check supports `.quiet`, `.system .none` and `.system (.takes r)`"
    fail s!"{what}: functions that hand out or take back blocks of memory are not opened yet. This check supports `.quiet` and `.system .none`"
  unless takes || gives || dealing || blocks.isConstOf (jointNs ++ `Blocks.none) do fail s!"the kernel can't compute {what}. Write `.quiet` or `.system .none`"
  unless jointOpen.contains `assumed.system do fail s!"system calls are not opened yet: {what} must be `.quiet`"
  -- The contract of `free` in `Known`: `Assumption.sound` fixes what it does with blocks, and it may change the library's memory.
  if contract == "free" then
    unless takes do fail must
    return true
  -- The same for malloc and calloc: the header check compares the size, too.
  if asked then
    unless gives do fail must
    return true
  -- Behind a slot that glibc's loader fills at the first call: the loader's code may make a system call, and the contract lets the library's memory, and so the slot, change. That such assumptions can hold together: `own_exists`, for all contracts of the list.
  if late && description.isNone && !contract.isEmpty && blocks.isConstOf (jointNs ++ `Blocks.none) then return true
  let some told := description | fail s!"{what} must be `.quiet`: a contract of the library is only for functions without system calls"
  unless sameType env (told `library) (mkConst ``Bool.true) do
    fail s!"the description of {who} in {field} must say `library := true`: the function may make system calls, so it may change memory of the C library, for example `errno`"
  return true

def boolOf (env : Kernel.Environment) (what : String) (e : Expr) : IO Bool := do
  match (← headOf env what e).constName? with
  | some ``Bool.true => return true
  | some ``Bool.false => return false
  | _ => fail s!"{what} has a truth value that the kernel can't compute"

/-- What the author says of an allocator of the program's own, for the answer: from which registers it takes the size, at a multiple of what a block begins, whether it holds zeros, and whether it ends the program instead of answering NULL. `outside` must say the same (`Assumption.sound` asks for it, too; here it gets its own reason).
`.moves`: a realloc of the program's own. `moves` is then the argument in which the old block stands; for `.gives` the answer has no such entry. CLOSED: `.moves` together with `mayEnd`. The header check refuses `.takes`, `.c` and numbers that don't fit; what the kernel computes here is read again there. `theorem_`: the name of the example that `gaveNew` asks for. -/
def ownAllocator (env : Kernel.Environment) (who field : String) (says outside : Expr) (at_ : Nat) : IO Json := do
  let what := s!"`.allocator` for {who} in {field}"
  let known ← headOf env what says.appArg!
  unless known.isAppOfArity (jointNs ++ `Known.allocator) 3 do fail s!"the kernel can't compute {what}"
  let mayEnd ← boolOf env what known.getAppArgs[2]!
  if mayEnd && !jointOpen.contains `described.mayEnd then fail s!"{what} says that it may end the program (`mayEnd`). That is not opened yet: this check doesn't support that part of the claim"
  let does ← headOf env what known.getAppArgs[0]!
  let moves := does.isAppOfArity (jointNs ++ `Blocks.moves) 3
  if moves && !jointOpen.contains `gives.moves then fail s!"{what} says `.moves`: a function that moves a block, as realloc does, is not opened yet"
  if moves && mayEnd then fail s!"{what} says `.moves`, and that it may end the program (`mayEnd`). Both together are not opened yet: this check has no words for a function that moves a block and never answers NULL"
  unless moves || does.isAppOfArity (jointNs ++ `Blocks.gives) 2 do fail s!"{what} must say `.gives`, with the size and with `.every a` for the address: this check supports only an allocator that hands out one new block or answers NULL"
  unless sameType env outside (.app (mkConst (jointNs ++ `Outside.system)) does) do
    if moves then fail s!"`outside` of {who} in {field} must be `.system (.moves ...)` with the same block, the same size and the same `.every a` as its `.allocator`"
    fail s!"`outside` of {who} in {field} must be `.system (.gives ...)` with the same size and the same `.every a` as its `.allocator`"
  let align ← headOf env what does.appArg!
  unless align.isAppOfArity (jointNs ++ `Align.every) 1 do fail s!"{what} must say `.every a`: at a multiple of what a new block begins. `.c` is what the C standard promises for malloc, and no standard speaks of {who}"
  let align ← natOf env what align.appArg!
  unless [1, 2, 4, 8, 16].contains align do fail s!"{what} says `.every {align}`: only 1, 2, 4, 8 and 16 are supported"
  let size ← headOf env what does.appFn!.appArg!
  let (registers, bits) ← match size.getAppFn.constName?, size.getAppArgs with
    | some (.str _ "reg"), #[r, w] => pure ([← natOf env what r], [← natOf env what w])
    | some (.str _ "times"), #[r, q, w, u] => pure ([← natOf env what r, ← natOf env what q], [← natOf env what w, ← natOf env what u])
    | _, _ => fail s!"{what} has a size of a kind that judge.lean does not know"
  unless registers.all (· < 8) && registers.eraseDups.length == registers.length && bits.all (fun w => w == 32 || w == 64) do
    fail s!"{what} takes the size from {registers.map (s!"x{·}")} with {bits} bits: these must be different registers of x0 to x7, with 32 or 64 bits each"
  let zeros ← boolOf env what known.getAppArgs[1]!
  let old ← if moves then pure [← natOf env what does.appFn!.appFn!.appArg!] else pure []
  for p in old do
    unless p < 8 && !registers.contains p do fail s!"{what} takes the old block from x{p} and the new size from {registers.map (s!"x{·}")}: the block must stand in one of x0 to x7, and in no register of the size"
    if zeros then fail s!"{what} says `.moves`, and that the new block holds zeros. It begins with the old bytes, and what stands behind them nobody promises: write `false`"
  return .mkObj ([("function", toJson who), ("theorem", toJson (gaveName who at_ moves)), ("registers", toJson registers), ("bits", toJson bits), ("align", toJson align), ("zeros", toJson zeros), ("may_end", toJson mayEnd)] ++ old.map fun p => ("moves", toJson p))

/-- The argument in which the old block stands, if `ownAllocator` has found `.moves`. -/
def movesBlock (own : Json) : Option Nat := (own.getObjValAs? Nat "moves").toOption

/-- What a description says of `errno`: see `errnoOf` in `JointFound`. The library's own check refuses a description that tells `errno` in a claim whose header does not; here it is said in words. -/
def errnoOf (env : Kernel.Environment) (who field : String) (header told : Name → Expr) : IO String := do
  let library ← boolOf env s!"`library` in the description of {who} in {field}" (told `library)
  if ← boolOf env s!"`errno` in the description of {who} in {field}" (told `errno) then
    unless ← boolOf env s!"`errno` in the header" (header `errno) do fail s!"the description of {who} in {field} tells the value of `errno`, so the header must say `errno := true`, too"
    unless library do fail s!"the description of {who} in {field} tells the value of `errno`, so it must say `library := true`: `errno` is memory of the C library"
    return "told"
  return if library then "any" else "same"

/-- Where an address stands at the call. `[a]`: the 8 bytes in memory at `a`. -/
partial def placeText (env : Kernel.Environment) (what : String) (e : Expr) : IO String := do
  let place (n : Name) := claimNs ++ `Memory ++ `Place ++ n
  let e ← headOf env what e
  if e.isAppOfArity (place `reg) 1 then return s!"x{← natOf env what e.appArg!}"
  if e.isAppOfArity (place `stored) 2 then
    return s!"[{← placeText env what e.appFn!.appArg!}{plus (← natOf env what e.appArg!)}]"
  fail s!"{what} has a pointer that stands neither in a register nor in memory"

mutual
/-- Every place where memory can start, in words. -/
partial def whereText (env : Kernel.Environment) (what : String) (e : Expr) : IO String := do
  let place (n : Name) := claimNs ++ `Memory ++ `Place ++ n
  let e ← headOf env what e
  if e.isAppOfArity (place `belowSP) 1 then return s!"sp - {← natOf env what e.appArg!}"
  if e.isAppOfArity (place `start) 1 then return s!"(first instruction + {← natOf env what e.appArg!})"
  if e.isAppOfArity (place `thread) 1 then return s!"(thread register + {← natOf env what e.appArg!})"
  for (n, sign) in [(`before, "-"), (`after, "+")] do
    if e.isAppOfArity (place n) 2 then return s!"({← whereText env what e.appFn!.appArg!} {sign} {← natOf env what e.appArg!})"
  if e.isAppOfArity (place `stored) 2 then return s!"[{← whereText env what e.appFn!.appArg!}{plus (← natOf env what e.appArg!)}]"
  if e.isAppOfArity (place `plus) 4 then return s!"({← whereText env what e.getAppArgs[0]!} + {← movedBy env what e})"
  placeText env what e
/-- The number that a `.plus` moves its pointer by. -/
partial def movedBy (env : Kernel.Environment) (what : String) (e : Expr) : IO String := do
  let z ← natOf env what e.getAppArgs[3]!
  return s!"the {z}-byte number without a sign at {← whereText env what e.getAppArgs[1]!}{plus (← natOf env what e.getAppArgs[2]!)}{← nullText env what "0" e.getAppArgs[1]!}"
/-- The pointers on the way to a place, the first one first: if one of them is NULL, the claim takes the place for NULL (`Place.address`, `Place.absent`). A place that is counted from a pointer is not NULL itself, so the pointer is named. The stack pointer is none. -/
partial def pointersText (env : Kernel.Environment) (what : String) (e : Expr) : IO (List String) := do
  let place (n : Name) := claimNs ++ `Memory ++ `Place ++ n
  let e ← headOf env what e
  if e.isAppOfArity (place `belowSP) 1 || e.isAppOfArity (place `start) 1 || e.isAppOfArity (place `thread) 1 then return []
  if e.isAppOfArity (place `before) 2 || e.isAppOfArity (place `after) 2 || e.isAppOfArity (place `plus) 4 then return ← pointersText env what e.getAppArgs[0]!
  if e.isAppOfArity (place `stored) 2 then return (← pointersText env what e.appFn!.appArg!) ++ [← whereText env what e]
  return [← placeText env what e]
/-- What counts if one of these pointers is NULL, as half a sentence. -/
partial def nullText (env : Kernel.Environment) (what then_ : String) (e : Expr) : IO String := do
  let pointers ← pointersText env what e
  return if pointers.isEmpty then "" else s!", or {then_} if {" or ".intercalate pointers} is NULL"
end

/-- A list of ranges of numbers, each with its first and last one. -/
def rangesOf (env : Kernel.Environment) (what : String) (e : Expr) : IO (List (Nat × Nat)) := do
  (← listOf env what e).mapM fun r => do
    let (``Prod.mk, #[_, _, a, b]) := (← headOf env what r).getAppFnArgs | fail s!"{what} has a range that is no pair"
    return (← natOf env what a, ← natOf env what b)

/-- How many structs there are, and the registers of which all 64 bits count. A form of `Length` that is not here is refused. -/
def numberText (env : Kernel.Environment) (what : String) (e : Expr) : IO (String × List Nat) := do
  let e ← headOf env what e
  let nat := natOf env what
  match e.getAppFn.constName?, e.getAppArgs with
  | some (.str _ "fixed"), #[n] => return (s!"always {← nat n}", [])
  | some (.str _ "reg"), #[r] => let r ← nat r; return (s!"the number in x{r}", [r])
  | some (.str _ "sum"), #[k, ts] =>
    let ts ← (← listOf env what ts).mapM fun t => do
      let (``Prod.mk, #[_, _, a, r]) := (← headOf env what t).getAppFnArgs | fail s!"{what} has a sum with an entry that is no pair"
      return (← nat a, ← nat r)
    return (" + ".intercalate (toString (← nat k) :: ts.map fun (a, r) => s!"{a} * x{r}"), ts.map (·.2))
  | some (.str _ "stored"), #[p, o, z] => return (s!"the {← nat z}-byte number at {← whereText env what p} + {← nat o}{← nullText env what "0" p}", [])
  | some (.str _ "computed"), #[a, plus, over, times] =>
    let a ← headOf env what a
    let sign (b : Expr) : IO String := return if ← boolOf env what b then "with its sign" else "without sign"
    let (one, whole) ← match a.getAppFn.constName?, a.getAppArgs with
      | some (.str _ "reg"), #[r, b, s] => do
        let r ← nat r
        let b ← nat b
        let sign ← sign s
        pure (s!"the low {b} bits of x{r}, read {sign}", if b == 64 then [r] else [])
      | some (.str _ "stored"), #[p, o, z, s] => do
        let sign ← sign s
        let o ← nat o
        let z ← nat z
        let place ← whereText env what p
        pure (s!"the {z}-byte number at {place} + {o}, read {sign}{← nullText env what "0" p}", [])
      | _, _ => fail s!"{what} has a number of a kind that judge.lean does not know"
    return (s!"(N + {← nat plus}) / {← nat over} * {← nat times}, rounded down, and 0 if negative. N is {one}", whole)
  | _, _ => fail s!"{what} has a number of structs of a kind that judge.lean does not know"

/-- What an exit tells: registers, each with the number of its low bits. A form that is not here is refused, so nothing stays unsaid. -/
partial def exitRegisters (env : Kernel.Environment) (what : String) (e : Expr) : IO (List (Nat × Nat)) := do
  let e ← headOf env what e
  match e.getAppFn.constName?, e.getAppArgs with
  | some (.str _ "void"), #[] => return []
  | some (.str _ "bits"), #[r, low, w] =>
    unless (← natOf env what low) == 0 do fail s!"{what} tells bits from the middle of a register. An exit can tell only the lowest ones"
    return [(← natOf env what r, ← natOf env what w)]
  | some (.str _ "wide"), #[a, b] => return [(← natOf env what a, 64), (← natOf env what b, 64)]
  | some (.str _ "both"), #[a, b] => return (← exitRegisters env what a) ++ (← exitRegisters env what b)
  | _, _ => fail s!"{what} tells something in a form that judge.lean does not know. Use `.void`, `.bits`, `.wide` and `.both`"

/-- The type from which the models of the assumed functions come. A name of the author's at its head is opened, for alone it says nothing to a reader. -/
def choiceText (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (full : Environment) (e : Expr) : IO String := do
  let mut inside := e
  for _ in [0:20] do
    unless inside.getAppFn.constName?.any new.contains do break
    let some more := unfoldOnce env inside | break
    inside := more
  let made := match inside.getAppFn.constName?.bind (new[·]?) with | some (.inductInfo v) => v.ctors | _ => []
  let ways ← made.filterMapM fun c => (env.find? c).mapM fun i => return s!"{c} : {← shown full i.type}"
  let opened ← shown full inside
  let second := if inside == e then "" else s!", that is {opened}"
  return (← shown full e) ++ second ++ (if ways.isEmpty then "" else s!", whose members are made by {"; ".intercalate ways}")

/-- A pointer from which places are counted (`Root`), in words. -/
partial def rootText (env : Kernel.Environment) (what : String) (e : Expr) : IO String := do
  let e ← headOf env what e
  match e.getAppFn.constName?, e.getAppArgs with
  | some (.str _ "reg"), #[r] => return s!"x{← natOf env what r}"
  | some (.str _ "sp"), #[] => return "the stack pointer"
  -- `.start d` is counted from there. joint.py compares the number with the program file.
  | some (.str _ "file"), #[] => return "the address of the first instruction"
  | some (.str _ "stored"), #[r, o] =>
    let o ← headOf env what o
    let some n := (match o.getAppFn.constName?, o.getAppArgs with | some ``Int.ofNat, #[n] => some n | _, _ => none) | return s!"a pointer in memory before the address in {← rootText env what r}"
    return s!"the pointer {← natOf env what n} bytes behind {← rootText env what r}"
  | _, _ => fail s!"{what} names a pointer in a form that judge.lean does not know"

/-- The two parts of a pair. -/
def pairOf (env : Kernel.Environment) (what : String) (e : Expr) : IO (Expr × Expr) := do
  let (``Prod.mk, #[_, _, a, b]) := (← headOf env what e).getAppFnArgs | fail s!"{what} has an entry that is no pair"
  return (a, b)

/-- The registers of the result of which the statement tells some of the 64 bits, but not all, each with the bits that it tells: from which one on, and how many. By the claim's own list `Answer.slices`, in which a tag counts, too, and with both cases. Pieces that meet are one. -/
def toldBits (env : Kernel.Environment) (what : String) (answer : Expr) : IO (List (Nat × List (Nat × Nat))) := do
  let its ← (← listOf env what (mkApp (mkConst (claimNs ++ `Memory.Answer.slices)) answer)).mapM fun x => do
    let (r, x) ← pairOf env what x
    let (low, w) ← pairOf env what x
    return (← natOf env what r, ← natOf env what low, ← natOf env what w)
  return (its.map (·.1)).eraseDups.filterMap fun r =>
    let told := (List.range 64).filter fun b => its.any fun (q, low, w) => q == r && low ≤ b && b < low + w
    if told.length == 64 then none else some (r, (told.foldl (fun (out : List (Nat × Nat)) b => match out with
      | (a, n) :: more => if a + n == b then (a, n + 1) :: more else (b, 1) :: out
      | [] => [(b, 1)]) []).reverse)

/-- One entry of `structs`. Nothing of it can be compared with the program file: the kernel computes it, and the answer prints it. -/
def structsText (env : Kernel.Environment) (what : String) (item : Expr) : IO StructsText := do
  let memory (n : Name) := claimNs ++ `Memory ++ n
  let part ← fieldsOf env s!"an entry of {what}" (memory `StructArray) [`first, `count, `texts, `gone, `buffers] item
  let first ← fieldsOf env s!"the first struct in {what}" (memory `Block) [`place, `size, `align, `parts, `use, `null, `loose] (part `first)
  let fields ← (← listOf env what (first `parts)).mapM fun p => do
    let p ← fieldsOf env s!"a field in {what}" (memory `Part) [`offset, `size, `count, `valid] p
    return (← natOf env what (p `offset), ← natOf env what (p `size), ← natOf env what (p `count), ← rangesOf env what (p `valid))
  let written := !sameType env (first `use) (mkConst (memory `Use.read))
  if written && !jointOpen.contains `written then fail s!"{what} names memory that the function changes. That is not opened yet: this check doesn't support that part of the claim"
  let texts ← (← listOf env what (part `texts)).mapM (natOf env what)
  let gone ← boolOf env what (part `gone)
  let buffers ← listOf env what (part `buffers)
  for (used, name, said) in [(!texts.isEmpty, `structs.texts, "texts behind the fields (`texts`)"), (gone, `structs.gone, "an array of which nothing is said afterwards (`gone`)"), (!buffers.isEmpty, `structs.buffers, "buffers behind the fields (`buffers`)")] do
    if used && !jointOpen.contains name then fail s!"{what} has {said}. That is not opened yet: this check doesn't support that part of the claim"
  let buffers ← buffers.mapM fun b => do
    let b ← fieldsOf env s!"a buffer in {what}" (memory `Buffered) [`pointer, `count, `only] b
    let pair (e : Expr) : IO (Expr × Expr) := do
      let (``Prod.mk, #[_, _, a, b]) := (← headOf env what e).getAppFnArgs | fail s!"a buffer in {what} has an entry that is no pair"
      return (a, b)
    let (offset, size) ← pair (b `count)
    let only ← match (← headOf env what (b `only)).getAppFnArgs with
      | (``Option.none, _) => pure none
      | (``Option.some, #[_, x]) => do
        let (o, rest) ← pair x
        let (z, values) ← pair rest
        pure (some (← natOf env what o, ← natOf env what z, ← rangesOf env what values))
      | _ => fail s!"the kernel can't compute `only` of a buffer in {what}"
    return { pointer := ← natOf env what (b `pointer), count := ← natOf env what offset, size := ← natOf env what size, only : BufferText }
  closedKind env s!"`count` in {what}" `structs (part `count)
  let count ← headOf env what (part `count)
  let (count, whole, ends) ← match count.getAppFn.constName?, count.getAppArgs with
    | some (.str _ "is"), #[l] => do
      if (← headOf env what l).isConstOf (claimNs ++ `Memory.Length.given) then fail s!"`.given` as the number of structs in {what} is not opened yet: this check doesn't support that part of the claim"
      closedKind env s!"the number of structs in {what}" `length l
      let (text, whole) ← numberText env what l
      pure (text, whole, false)
    | some (.str _ "endsAt"), #[p] => pure (s!"up to the address that stands in {← whereText env what p}, which is no struct any more", [], false)
    | some (.str _ "until"), #[o, z, stop] =>
      let stop := (← rangesOf env what stop).map fun (a, b) => if a == b then toString a else s!"{a} to {b}"
      pure (s!"up to the first one whose {← natOf env what z}-byte field at offset {← natOf env what o} holds {" or ".intercalate stop}", [], true)
    | _, _ => fail s!"{what} counts the structs in a way that judge.lean does not know"
  return { start := ← whereText env what (first `place), size := ← natOf env what (first `size), align := ← natOf env what (first `align), fields, written, count, whole, ends, texts, gone, buffers }

/-- Where a pointer stands: in a register, or at an offset behind another pointer. -/
def pointerAt (env : Kernel.Environment) (what : String) (e : Expr) : IO (String × Option Nat) := do
  let e ← headOf env what e
  if e.isAppOfArity (claimNs ++ `Memory.Place.stored) 2 then return (← placeText env what e.appFn!.appArg!, some (← natOf env what e.appArg!))
  return (← placeText env what e, none)

/-- One entry of `lists`. The claim itself computes whether the header is allowed (`listsSound`); here each rule that an author can break has a sentence of its own, and what is not opened is refused by its name. -/
def listText (env : Kernel.Environment) (what : String) (blocks item : Expr) : IO ListText := do
  let memory (n : Name) := claimNs ++ `Memory ++ n
  let part ← fieldsOf env s!"an entry of {what}" (memory `ListArg) [`chain, `node] item
  let chain ← fieldsOf env s!"`chain` in {what}" (memory `Chain) [`start, `link, `back] (part `chain)
  let node ← fieldsOf env s!"`node` in {what}" (memory `Block) [`place, `size, `align, `parts, `use, `null, `loose] (part `node)
  let (link, back, size) := (← natOf env what (chain `link), ← natOf env what (chain `back), ← natOf env what (node `size))
  let fields ← (← listOf env what (node `parts)).mapM fun p => do
    let p ← fieldsOf env s!"a field in {what}" (memory `Part) [`offset, `size, `count, `valid] p
    return (← natOf env what (p `offset), ← natOf env what (p `size), ← natOf env what (p `count), ← rangesOf env what (p `valid))
  unless back == 0 do fail s!"{what} has a link that points {back} bytes behind the start of the next node (`back`). That is not opened yet: this check doesn't support that part of the claim"
  let use ← headOf env what (node `use)
  unless [`read, `update].any fun u => use.isConstOf (memory (`Use ++ u)) do fail s!"`use` of a node in {what} must be `.read` or `.update`: to follow the link the function has to read the node"
  for (field, said) in [(`null, "A node is never NULL: the pointer 0 is the end of the list"), (`loose, "Then the function could destroy the link, and the statement would not say so")] do
    if ← boolOf env what (node field) then fail s!"`{field}` of a node in {what} must be `false`. {said}"
  for (offset, bytes, count, _) in fields do
    unless offset + bytes * count ≤ size do fail s!"{what} has nodes of {size} bytes with a field that ends at byte {offset + bytes * count}"
  let some (_, _, _, valid) := fields.find? fun (offset, bytes, count, _) => offset == link && bytes == 8 && count == 1
    | fail s!"{what} says that the pointer to the next node stands at offset {link} of a node. No field of 8 bytes is described there. The fields begin at {fields.map (·.1)}"
  unless valid.isEmpty do fail s!"{what} limits the values of the field at offset {link}, which is the pointer to the next node. Leave the limit out: the list must be able to end with 0"
  let one := mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst (memory `Place)) (mkConst ``Nat) (chain `start) (mkRawNatLit 1)
  let one := mkApp3 (mkConst ``List.cons [0]) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst (memory `Place)) (mkConst ``Nat)) one (mkApp (mkConst ``List.nil [0]) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst (memory `Place)) (mkConst ``Nat)))
  unless (env.find? (jointNs ++ `handedSound)).isSome do fail s!"{what} names a list, and your files don't import CertiFFI/Card/Entry/CallSafety/ListOrder.lean, which this check needs for it"
  unless sameType env (mkApp2 (mkConst (jointNs ++ `handedSound)) blocks one) (mkConst ``Bool.true) do
    fail s!"in {what} the first pointer of the list must stand in x0 to x7, or in a field of 8 bytes of a struct in `blocks` that the function reads"
  unless sameType env (mkApp2 (mkConst (memory `ListArg.fine)) blocks item) (mkConst ``Bool.true) do
    fail s!"{what} breaks a rule of the claim for a list (`ListArg.fine` in WorksLists.lean): `place` of the node must be the place of the first pointer, no field that holds the first pointer may have a limit (`valid`), a node must be aligned to 8 or more, and the pointer to the next node must stand at a multiple of 8"
  return { nodes := [{ size, align := ← natOf env what (node `align), fields, written := use.isConstOf (memory `Use.update) }], links := [{ offset := link }], first := [(← pointerAt env what (chain `start), 0)] }

/-- The conditions `ListOrder.holds H k` in `allowed`, each as its `k`. Only what is joined by "and" counts: `allowed` is given two variables of its own, and its parts are looked at as they stand behind the author's definitions. The condition must be about THESE two, the call itself: about a made-up list it would say nothing of the call.
Under a "not", in an "or", behind a "for all" or written in another way it is not found, and then the answer says that no such condition was found. `ListOrder.holds_eq`: what is found means that the list in memory is in order at the call. `ListOrder.sound`: else it could hold only for lists of at most one node. -/
def listOrders (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (header allowed : Expr) : List Expr := Id.run do
  let holds := jointNs ++ `ListOrder.holds
  if new.contains holds || new.contains (jointNs ++ `ListOrder.sound) || (env.find? holds).isNone then return []
  let (seen, held) := (Expr.fvar ⟨`listOrders.seen⟩, Expr.fvar ⟨`listOrders.held⟩)
  let mut parts := [(mkApp2 allowed seen held).headBeta]
  let mut out := []
  for _ in [0:1000] do
    let part :: rest := parts | break
    parts := rest
    let part := behindUser env new part
    if part.isAppOfArity ``And 2 then parts := part.appFn!.appArg! :: part.appArg! :: parts
    else if part.isAppOfArity holds 4 then
      let args := part.getAppArgs.map (·.consumeMData)
      let k := args[1]!
      if args[2]! == seen && args[3]! == held && !k.hasFVar && !k.hasLooseBVars && sameType env args[0]! header && sameType env (mkApp2 (mkConst (jointNs ++ `ListOrder.sound)) header k) (mkConst ``Bool.true) then out := out ++ [k]
  return out

/-- The argument that names the block, if `outside` says that the function takes one back (`free`). For a function behind a pointer and for one by name alike, so that two of them never pass as one. `systemCalls` comes before it. -/
def takesBack (env : Kernel.Environment) (who field : String) (outside : Expr) (description : Option (Name → Expr)) : IO (Option Nat) := do
  let what := s!"`outside` of {who} in {field}"
  let o ← headOf env what outside
  unless o.isAppOfArity (jointNs ++ `Outside.system) 1 do return none
  let b ← headOf env what o.appArg!
  unless b.isAppOfArity (jointNs ++ `Blocks.takes) 1 do return none
  let r ← natOf env what b.appArg!
  let some told := description | if r == 0 then return some 0 else fail s!"{what} must be `.system (.takes 0)`: the contract of {who} takes back the block in x0"
  let whole ← (← listOf env field (told `inputs)).anyM fun w => do
    let w ← fieldsOf env s!"an input in the description of {who}" (claimNs ++ `Memory.RegBits) [`reg, `low, `bits, `valid] w
    return (← natOf env field (w `reg)) == r && (← natOf env field (w `low)) == 0 && (← natOf env field (w `bits)) == 64
  unless whole do fail s!"{who} takes back the block in x{r}, but its description in {field} doesn't name x{r} with all 64 bits (`inputs`). So nobody could read there which argument is the block"
  return some r

/-- A number that stands in a struct of the header (`Handed.Field`): the struct, the place, the bytes. -/
def handedNumber (env : Kernel.Environment) (what : String) (e : Expr) : IO Json := do
  let part ← fieldsOf env s!"a number in {what}" (jointNs ++ `Handed.Field) [`struct, `offset, `size] e
  let place := mkApp2 (mkConst (claimNs ++ `Memory.Place.stored)) (part `struct) (part `offset)
  return .mkObj [("struct", toJson (← placeText env what (part `struct))), ("place", toJson (← placeText env what place)), ("size", toJson (← natOf env what (part `size)))]

/-- A condition (`Handed.When`): a bit of the number is clear, or the number is above another. -/
def handedWhen (env : Kernel.Environment) (what : String) (e : Expr) : IO Json := do
  let e ← headOf env what e
  for kind in [`clear, `above] do
    if e.isAppOfArity (jointNs ++ `Handed.When ++ kind) 2 then
      return .mkObj [("number", ← handedNumber env what e.appFn!.appArg!), (kind.toString, toJson (← natOf env what e.appArg!))]
  fail s!"{what} has a condition of a kind that judge.lean does not know"

/-- A sum (`Handed.Amount`). `each`: so many times a number, or 2 to the power of it; `more`: bytes that count only under a condition. -/
def handedAmount (env : Kernel.Environment) (what : String) (e : Expr) : IO Json := do
  let part ← fieldsOf env s!"an amount in {what}" (jointNs ++ `Handed.Amount) [`fixed, `each, `more] e
  let each ← headOf env what (part `each)
  let each ← if each.isAppOf ``Option.none then pure Json.null else do
    let (times, count) ← pairOf env what each.appArg!
    let count ← headOf env what count
    let kind (n : Name) := jointNs ++ `Handed.Count ++ n
    unless count.isAppOfArity (kind `field) 1 || count.isAppOfArity (kind `twoTo) 1 do fail s!"{what} has a count of a kind that judge.lean does not know"
    pure (.mkObj [("times", toJson (← natOf env what times)), ("power", toJson (count.isAppOf (kind `twoTo))), ("number", ← handedNumber env what count.appArg!)])
  let more ← (← listOf env what (part `more)).mapM fun x => do
    let (when_, bytes) ← pairOf env what x
    pure (Json.mkObj [("when", ← handedWhen env what when_), ("bytes", toJson (← natOf env what bytes))])
  return .mkObj [("fixed", toJson (← natOf env what (part `fixed))), ("each", each), ("more", toJson more)]

/-- One entry of `handedFrom` for joint.py. `computed`: a block whose start and size are worked out. `array`: an array of structs of the header is itself a block. `each`: a pointer in each struct of such an array. An array is named by its position in `structs`. `node`: the first node of a list (by its position in `lists`) whose field at `field` holds the number that stands at `equals`.
True means that the entry is a place as in `handedAt`: the certificate's own example is enough for it, as before. -/
def handedEntry (env : Kernel.Environment) (what : String) (e : Expr) : IO (Json × Bool) := do
  let e ← headOf env what e
  let some (.str front kind) := e.getAppFn.constName? | fail s!"the kernel can't compute {what}"
  unless front == jointNs ++ `HandedBy do fail s!"{what} is no entry that judge.lean knows"
  if kind == "at_" && e.getAppNumArgs == 2 then
    return (.mkObj [("kind", toJson "at"), ("place", toJson (← placeText env what e.appFn!.appArg!)), ("size", toJson (← natOf env what e.appArg!))], true)
  unless jointOpen.contains (`handed ++ kind.toName) do fail s!"`.{kind}` in {what} is not opened yet: this check doesn't support that part of the claim"
  match kind, e.getAppArgs with
  | "computed", #[x] => do
    let part ← fieldsOf env what (jointNs ++ `Handed.From) [`pointer, `before, `size, `only] x
    let only ← (← listOf env what (part `only)).mapM (handedWhen env what)
    return (.mkObj [("kind", toJson kind), ("place", toJson (← placeText env what (part `pointer))), ("before", ← handedAmount env what (part `before)), ("size", ← handedAmount env what (part `size)), ("only", toJson only)], false)
  | "array", #[x] => do
    let part ← fieldsOf env what (jointNs ++ `Handed.Whole) [`array] x
    return (.mkObj [("kind", toJson kind), ("array", toJson (← natOf env what (part `array)))], false)
  | "each", #[x] => do
    let part ← fieldsOf env what (jointNs ++ `Handed.Each) [`array, `offset] x
    return (.mkObj [("kind", toJson kind), ("array", toJson (← natOf env what (part `array))), ("offset", toJson (← natOf env what (part `offset)))], false)
  | "node", #[x] => do
    let part ← fieldsOf env what (jointNs ++ `Handed.Node.Found) [`list, `field, `equals] x
    return (.mkObj [("kind", toJson kind), ("list", toJson (← natOf env what (part `list))), ("field", toJson (← natOf env what (part `field))), ("equals", toJson (← pointerAt env what (part `equals)))], false)
  | _, _ => fail s!"judge.lean does not know `.{kind}` in {what}"

/-- What `handedPlaces` has read. See `JointFound`. -/
structure HandedFound where
  places : List (String × Nat) := []
  buts : List (String × String × Nat) := []
  entries : List Json := []
  shown : List (Nat × Expr) := []

/-- The entries of `handedFrom H list`, taken from the statement. `handedFrom_eq` in JointHandedFrom.lean says that they mean what is printed. First each entry by itself, so that the reason names it; then the whole list, for no place may be named twice. -/
def handedEntries (env : Kernel.Environment) (what : Name) (header list : Expr) : IO HandedFound := do
  let entries ← listOf env s!"`handed` in {what}" list
  let mut found : HandedFound := {}
  for (e, i) in entries.zip (List.range entries.length) do
    let which := s!"entry {i} of `handed` in {what}"
    let (said, plain) ← handedEntry env which e
    unless sameType env (mkApp2 (mkConst (jointNs ++ `HandedBy.sound)) header e) (mkConst ``Bool.true) do
      if let (.ok "node", .ok list, .ok field) := (said.getObjValAs? String "kind", said.getObjValAs? Nat "list", said.getObjValAs? Nat "field") then
        fail s!"{which} names a node of list {list} (counted from 0) by its field at offset {field}. That does not fit the header: the list must be one of its `lists`, the field one of 8 bytes of the nodes and not the pointer to the next one, and the number that it is compared with must stand in x0 to x7 or in a field of 8 bytes that the header describes and the function reads"
      fail s!"{which} does not fit the header. A pointer must stand in x0 to x7 or in a field of 8 bytes that the header describes and the function reads. A number must be a whole field of 1, 2, 4 or 8 bytes of such a struct, a bit must lie in it, and 2 is raised only to a field of 1 byte. An array must be one of the header's `structs`; as a block of its own it must not end with an entry behind its last struct (`until`)"
    found := { found with entries := found.entries ++ [said], shown := if plain then found.shown else found.shown ++ [(i, e)] }
  unless sameType env (mkApp2 (mkConst (jointNs ++ `handedFromSound)) header list) (mkConst ``Bool.true) do
    fail s!"`handed` in {what} names a place twice, perhaps once as a pointer and once as the start of an array"
  return found

/-- The blocks that the caller hands over: for each one, where the pointer stands, and the number of bytes. `handed` is a premise and may be any function in Lean, so only `handedAt`, `handedUnless` and `handedFrom` of the library are accepted, which say in words what it is
(`handedAt_eq` in JointHanded.lean: the block at the address that stands there). Its header must be this one, so that nobody has to think about another. (With other blocks Lean refuses it already, by its type.)
ONLY ONE FUNCTION MAY TAKE BLOCKS BACK (for two whose author says that they belong together see `twoTake` in `jointShape`), beside one that moves a block (`.allocator (.moves ..)`, or realloc), which `jointShape` looks at. The claim has one table of the blocks that are given out (`Own.given`), for all allocators together. With two of them the statement would let a block of the one go back to the other, and nothing in it would show that. -/
def handedPlaces (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (what : Name) (header blocks handed nothing : Expr) (takers : List (String × Nat)) : IO HandedFound := do
  if let a :: b :: _ := takers then fail s!"in {what}, {a.1} and {b.1} both take blocks back. The statement has only one list of blocks for all allocators, so it can't say which block came from which. Only one such function is supported"
  let e := behindUser env new handed
  -- `handedUnless` is the same form with a third part: pointers that don't count if they lead to a named byte of a struct (`handedUnless_eq` in JointHandedUnless.lean).
  let unless_ := e.isAppOf (jointNs ++ `handedUnless) && e.getAppNumArgs == 3 && !new.contains (jointNs ++ `handedUnless)
  let from_ := e.isAppOf (jointNs ++ `handedFrom) && e.getAppNumArgs == 2 && !new.contains (jointNs ++ `handedFrom)
  let form := unless_ || from_ || e.isAppOf (jointNs ++ `handedAt) && e.getAppNumArgs == 2 && !new.contains (jointNs ++ `handedAt)
  let places := e.getAppArgs[1]?.getD e
  -- A place that isn't there gives no block either, and must get its own reason below.
  let named ← if form then (!·.isEmpty) <$> listOf env s!"`handed` in {what}" places else pure false
  if !named && sameType env handed nothing then
    if let some (who, r) := takers.head? then
      fail s!"{who} takes back the block in x{r}, but {what} hands over no block. Then the proof can call it only with NULL. Name the block in `handed`, for example `(handed := handedAt header [(.reg 0, 0)])`"
    return {}
  unless jointOpen.contains `handed do fail s!"`handed` in {what} is not opened yet: this check doesn't support that part of the claim. The caller can't hand over blocks of memory"
  unless form do fail s!"write `handed` in {what} as `handedAt header [(place, size), ...]`, with places such as `.reg 0` or `.stored (.reg 0) 8`, or as `handedFrom header [entry, ...]`. This check can't say in words which blocks another function names"
  unless !unless_ || jointOpen.contains `handed.unless do fail s!"`handedUnless` in {what} is not opened yet"
  unless sameType env e.getAppArgs[0]! header do fail s!"`{if unless_ then "handedUnless" else if from_ then "handedFrom" else "handedAt"}` in {what} must get the header of this statement"
  let nobody := s!"{what} hands over blocks, but no assumed function takes a block back. Leave `handed` out: the claim says nothing about these blocks then"
  if from_ then
    let found ← handedEntries env what header places
    if takers.isEmpty then fail nobody
    return found
  unless sameType env (mkApp2 (mkConst (jointNs ++ `handedSound)) blocks places) (mkConst ``Bool.true) do
    fail s!"in `handed` of {what}, each place must be an argument register, x0 to x7, or a field of 8 bytes in a block of the header that the function reads, and no place may stand there twice"
  let found ← (← listOf env s!"`handed` in {what}" places).mapM fun x => do
    let (``Prod.mk, #[_, _, a, n]) := (← headOf env s!"`handed` in {what}" x).getAppFnArgs | fail s!"`handed` in {what} has an entry that is no pair"
    return (← placeText env s!"`handed` in {what}" a, ← natOf env s!"`handed` in {what}" n)
  if takers.isEmpty then fail nobody
  unless unless_ do return { places := found }
  let buts := e.appArg!
  unless sameType env (mkApp3 (mkConst (jointNs ++ `unlessSound)) blocks places buts) (mkConst ``Bool.true) do
    fail s!"in `handed` of {what}, each exception must name a place of the list, and a byte inside a block of the header, whose address is an argument register or such a field"
  let buts ← (← listOf env s!"`handed` in {what}" buts).mapM fun x => do
    let (``Prod.mk, #[_, _, a, rest]) := (← headOf env s!"`handed` in {what}" x).getAppFnArgs | fail s!"`handed` in {what} has an exception that is no triple"
    let (``Prod.mk, #[_, _, b, n]) := (← headOf env s!"`handed` in {what}" rest).getAppFnArgs | fail s!"`handed` in {what} has an exception that is no triple"
    return (← placeText env s!"`handed` in {what}" a, ← placeText env s!"`handed` in {what}" b, ← natOf env s!"`handed` in {what}" n)
  return { places := found, buts }

/-- AN EXAMPLE FOR EACH ENTRY of `handedFrom` that is no plain place. The certificate's own example would hold, too, if such an entry never handed over a block: with NULL there, an empty array, or a condition that is never met. So the author proves one theorem more for each of them, `ExampleShows` in JointHandedFrom.lean:
in one call that meets all conditions this entry hands over a block. THE STATEMENT IS WRITTEN HERE, out of the parts of the certificate and with the entry from the statement's own list. It does not say that the function gives the block back in that call. -/
def handedShown (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (full : Environment) (ns : Name) (part : Name → Expr) (shown : List (Nat × Expr)) (known : NameSet) : IO Unit := do
  let mut known := known
  for (i, entry) in shown do
    let n := ns ++ `Example ++ .mkSimple s!"hands_{i}"
    let claim := jointNs ++ `ExampleShows
    if new.contains claim then fail s!"your files define {claim} themselves. It must be the one of the library"
    unless (env.find? claim).isSome do fail s!"for entry {i} of `handed` a theorem {n} with {claim} must be shown, and your files don't import that. It stands in CertiFFI/Card/Entry/CallSafety/JointHandedFrom.lean"
    let body := mkAppN (mkConst claim) #[part `H, part `load, .app (part `models) (.bvar 0), part `allowed, part `stack, part `maxStack, .app (part `value) (.bvar 0), part `handed, entry]
    let want := mkApp2 (mkConst ``Exists [1]) (part `Choice) (.lam `c (part `Choice) body .default)
    let text ← pasted full want
    let some (.thmInfo v) := (if new.contains n then env.find? n else none)
      | fail s!"{n} is missing, or it is not a theorem. The certificate would hold, too, if entry {i} of `handed` (counted from 0) never handed over a block. Show one call in which it does. One proof may serve for several entries, see `Example.shows`. Add this to Example.lean:\n  theorem Example.hands_{i} : {text} := ..."
    unless sameType env v.type want do fail s!"{n} must have this type, with the header, the conditions, the stack and the blocks of the certificate, and entry {i} of its own list: {text}"
    let (seen, axioms) ← below env [n] known
    let extra := axioms.filter fun a => !standard.contains a
    unless extra.isEmpty do fail s!"axioms beyond the standard ones in {n}: {extra.toList}"
    known := seen

/-- THE EXAMPLE FOR NEW MEMORY, and for a function that moves a block (`movers`; `Header.ExampleMoves` in JointClaimMoves.lean, and `both_moves` there says what follows from it). The certificate's own example would hold, too, with an allocator that always answers NULL, or if the function never came to it. So for malloc and calloc the author proves one theorem more, `Header.ExampleGives` in JointClaimGives.lean, and for realloc `Header.ExampleMoves`:
in one call that meets all conditions the function comes to its call of the allocator, and there a block of the size asked for fits. THE STATEMENT IS WRITTEN HERE, out of the parts of the certificate, so it can't speak of another header, another condition, another function or another load address: `load` is the certificate's own word.
`at_`: the position in `assumed`. `claim`: `Header.ExampleMoves` and `Header.ExampleTold` have the same arguments, and so has `Header.ExampleGivesBeside`, which stands in for `ExampleGives` if the loader fills a place at a first call (`late` in `gaveNew`). -/
def givesStatement (part : Name → Expr) (at_ : Nat) (claim : Name := jointNs ++ `Header.ExampleGives) : Expr :=
  let body := mkAppN (mkConst claim) #[part `H, mkRawNatLit at_, .app (part `models) (.bvar 0), part `allowed, part `stack, part `handed, part `load]
  mkApp2 (mkConst ``Exists [1]) (part `Choice) (.lam `c (part `Choice) body .default)
/-- FOR A HEADER IN WHICH A FUNCTION LENDS MEMORY each of the four examples has a form of its own, `…Lending`: what was lent in the calls before is as the claim assumes it. Without that the call that the example shows could be one that only a false answer leads to. The plain form, which says nothing of it, is refused there. -/
def formFor (lending : Bool) (form : Name) : Name := if lending then form.appendAfter "Lending" else form
def lendingHint (lending : Bool) (form : Name) : String :=
  if lending then s!"\nA function of this header lends memory (`lends`), so the theorem must say, too, that what was lent in the calls before is as the claim assumes it. `{form}` says nothing of that. Use `{formFor true form}`." else ""
def gaveNew (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (full : Environment) (ns : Name) (part : Name → Expr) (givers : List (String × Nat)) (ends : List String) (movers : List String) (late lending : Bool) (known : NameSet) : IO NameSet := do
  let mut known := known
  for (who, at_) in givers do
    let moves := movers.contains who
    let n := ns ++ `Example ++ .mkSimple (gaveName who at_ moves)
    let plain := if moves then `Header.ExampleMoves else if late then `Header.ExampleGivesBeside else `Header.ExampleGives
    let last := formFor lending plain
    let claim := jointNs ++ last
    if moves then
      for needed in [claim, jointNs ++ `both_moves] do
        unless (env.find? needed).isSome && !new.contains needed do
          fail s!"the statement assumes that {who} can make a block larger or smaller, and nothing shows that a call comes there with a block. Import CertiFFI.Card.Entry.CallSafety.JointClaimMoves in Example.lean and prove {n}, see `{last}` there"
    unless (env.find? claim).isSome && !new.contains claim do
      fail s!"the statement assumes that {who} can hand out a new block, and nothing shows that a call comes there. Import CertiFFI.Card.Entry.CallSafety.JointClaimGives in Example.lean and prove {n}, see `{last}` there"
    let want := givesStatement part at_ claim
    let text ← pasted full want
    let some (.thmInfo v) := (if new.contains n then env.find? n else none)
      | if moves then fail s!"{n} is missing, or it is not a theorem. The certificate would hold, too, if {who} always answered NULL, if the function never called it, or if it called it only with NULL as the block. Show one call in which it passes a real block and in which a block of the new size fits. The old block may come from the caller or from a call before. Add this to Example.lean:\n  theorem Example.{gaveName who at_ moves} : {text} := ..."
        fail s!"{n} is missing, or it is not a theorem. The certificate would hold, too, if {who} always {if ends.contains who then "ended the program" else "answered NULL"} or if the function never called it. Show that a new block is possible. In that call only functions without system calls may have come back before, so this check can't take a function that always calls another one with system calls first, for example another allocator. Add this to Example.lean:\n  theorem Example.{gaveName who at_} : {text} := ..."
    unless sameType env v.type want do fail s!"{n} must have this type, with the header, the conditions, the stack and the blocks of the certificate, and {who} at position {at_} of `assumed`: {text}{if late && !moves then "\nThis file is not linked with -z now, so the theorem must speak of `slots`, too: the new block must not hold a byte of a place that the loader fills. `Header.ExampleGives` says nothing of that. Use `{last}`: see docs/by-hand/joint-claim.md." else ""}{lendingHint lending plain}"
    let (seen, axioms) ← below env [n] known
    let extra := axioms.filter fun a => !standard.contains a
    unless extra.isEmpty do fail s!"axioms beyond the standard ones in {n}: {extra.toList}"
    known := seen
  return known

/-- THE EXAMPLE for a function that deals with blocks by its own description, `Header.ExampleTold` in JointClaimTold.lean. `Fair` holds, too, for a model whose answers with a block are impossible, for example with address 0. So the author shows one call that meets all conditions,
in which the function comes to a call of it, and there an answer fits that has a new block or, if the model never gives one, one in which a block is gone. `both_told` of the library says what follows from it, and check's answer names that theorem: so it must be there. -/
def dealtNew (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (full : Environment) (ns : Name) (part : Name → Expr) (described : List DescribedFound) (lending : Bool) (known : NameSet) : IO NameSet := do
  let mut known := known
  let last := formFor lending `Header.ExampleTold
  for d in described do
    let some (_, _, at_) := d.deals | continue
    let n := ns ++ `Example ++ .mkSimple s!"told_{d.who}"
    for needed in [jointNs ++ last, jointNs ++ `both_told] do
      unless (env.find? needed).isSome && !new.contains needed do
        fail s!"the statement assumes that {d.who} deals with blocks of memory, and nothing shows that a call comes there. Import CertiFFI.Card.Entry.CallSafety.JointClaimBothTold in Example.lean and prove {n}, see `{last}` in JointClaimTold.lean"
    let want := givesStatement part at_ (jointNs ++ last)
    let text ← pasted full want
    let some (.thmInfo v) := (if new.contains n then env.find? n else none)
      | fail s!"{n} is missing, or it is not a theorem. The certificate would hold, too, if the answers that `models` gives {d.who} with a block were impossible, or if the function never called it. Show one that is possible. Add this to Example.lean:\n  theorem Example.told_{d.who} : {text} := ..."
    unless sameType env v.type want do fail s!"{n} must have this type, with the header, the conditions, the stack and the blocks of the certificate, and {d.who} at position {at_} of `assumed`: {text}{lendingHint lending `Header.ExampleTold}"
    let (seen, axioms) ← below env [n] known
    let extra := axioms.filter fun a => !standard.contains a
    unless extra.isEmpty do fail s!"axioms beyond the standard ones in {n}: {extra.toList}"
    known := seen
  return known

/-- THE EXAMPLE for a function that lends memory, `Header.ExampleLent` in JointClaimLent.lean. What is assumed of lent memory could be impossible, for example a size that fits nowhere, or the model could allow only the answer 0. So the author shows one call that meets all conditions, in which the function comes to a call of it, and there an answer of the model with which every piece is there. -/
def lentNew (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (full : Environment) (ns : Name) (part : Name → Expr) (described : List DescribedFound) (known : NameSet) : IO NameSet := do
  let mut known := known
  let claim := jointNs ++ `Header.ExampleLent
  for d in described do
    let some (at_, _) := d.lends | continue
    let n := ns ++ `Example ++ .mkSimple s!"lent_{d.who}"
    unless (env.find? claim).isSome && !new.contains claim do
      fail s!"the statement assumes that {d.who} lends memory, and nothing shows that a call comes there. Import CertiFFI.Card.Entry.CallSafety.JointClaimLent in Example.lean and prove {n}, see `Header.ExampleLent` there"
    let want := givesStatement part at_ claim
    let text ← pasted full want
    let some (.thmInfo v) := (if new.contains n then env.find? n else none)
      | fail s!"{n} is missing, or it is not a theorem. The certificate would hold, too, if {d.who} could never lend the memory that `lends` names, or if the function never called it. Show one answer that is possible. Add this to Example.lean:\n  theorem Example.lent_{d.who} : {text} := ..."
    unless sameType env v.type want do fail s!"{n} must have this type, with the header, the conditions, the stack and the blocks of the certificate, and {d.who} at position {at_} of `assumed`: {text}"
    let (seen, axioms) ← below env [n] known
    let extra := axioms.filter fun a => !standard.contains a
    unless extra.isEmpty do fail s!"axioms beyond the standard ones in {n}: {extra.toList}"
    known := seen
  return known

/-- Does `e` give the answer, the last bound variable (number 0), as one term in which the answer itself doesn't stand? `answer = …`, also with more conditions joined to it by `∧`, and behind definitions of the user. `fuel`: how deep to look; no answer is `false`. -/
def namesAnswer (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) : (fuel : Nat) → Expr → Bool
  | 0, _ => false
  | fuel + 1, e =>
    let e := bare e
    let one (a b : Expr) := a == .bvar 0 && !b.hasLooseBVar 0
    match e.getAppFn.constName?, e.getAppArgs with
    | some ``And, #[a, b] => namesAnswer env new fuel a || namesAnswer env new fuel b
    | some ``Eq, #[_, a, b] => one a b || one b a
    | some n, _ => new.contains n && (unfoldOnce env e).any (namesAnswer env new fuel)
    | none, _ => false

/-- Does the claim allow at most one answer for the same arguments, contents and answers of the listed calls? `exactly f`, or `fun arguments contents answer => answer = …` (see `namesAnswer`), behind the choice and definitions of the user. -/
def oneAnswer (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (value : Expr) : Bool := Id.run do
  let mut e := bare value
  let mut opened := false
  for _ in [0:1000] do
    if let .lam _ _ body _ := e then
      if opened then
        let .lam _ _ (.lam _ _ said _) _ := body | return false
        return namesAnswer env new 100 said
      opened := true
      e := bare body
    else if e.getAppFn.constName?.any new.contains then
      let some more := unfoldOnce env e | return false
      e := bare more
    else return opened && e.getAppFn.constName? == some (jointNs ++ `exactly)
  return false

/-- Refuse an array whose place, size of an element, kind of length or end is not open. ONE function for the header and for each description of an assumed function: so nobody opens a form for one of them and forgets the other. `header`: these are the arrays of the header. -/
def arrayForms (env : Kernel.Environment) (what : String) (arrays : List Expr) (header : Bool := false) : IO Unit := do
  let pair := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkConst ``Nat)
  for item in arrays do closedKind env s!"a length in {what}" `length (mkApp (mkConst (claimNs ++ `Memory.ArrayArg.length)) item)
  for item in arrays do
    let part ← fieldsOf env s!"an entry of {what}" (claimNs ++ `Memory.ArrayArg) [`size, `place, `length, `use] item
    let some (.str _ place) := (← headOf env what (part `place)).getAppFn.constName? | fail s!"the kernel can't compute a place in {what}"
    let notYet := "is not opened yet: this check doesn't support that part of the claim"
    unless place == "reg" || jointOpen.contains (`arrays ++ place.toName) do fail s!"`.{place}` as the place of an array in {what} {notYet}"
    if place == "plus" then unless header do
      fail s!"`.plus` as the place of an array in {what}: only an array of the statement's own header may begin at a pointer plus a number from memory"
    let size ← natOf env what (part `size)
    unless size == 1 || jointOpen.contains `arrays.wide do fail s!"an array with elements of {size} bytes in {what} {notYet}"
    let length ← headOf env what (part `length)
    if length.isConstOf (claimNs ++ `Memory.Length.given) then
      unless header do fail s!"`.given` as a length in {what}: a description must say how many elements the function may read or change. Only an array of the statement's own header may have a length that the caller chooses"
      let use ← headOf env what (part `use)
      unless use.isConstOf (claimNs ++ `Memory.Use.read) || use.isConstOf (claimNs ++ `Memory.Use.update) do fail s!"`.given` as the length of an array in {what} that is neither `.read` nor `.update`: a function that isn't told how long the array is can't fill it"
    if length.isAppOfArity (claimNs ++ `Memory.Length.upTo) 2 then
      let zero := mkApp3 (mkConst ``List.cons [0]) pair (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Nat) (mkConst ``Nat) (mkRawNatLit 0) (mkRawNatLit 0)) (mkApp (mkConst ``List.nil [0]) pair)
      unless sameType env length.appFn!.appArg! zero || jointOpen.contains `arrays.stop do fail s!"an array that ends at something else than the number 0 in {what} {notYet}"
      unless (← headOf env what length.appArg!).isAppOf ``Option.none || jointOpen.contains `arrays.limit do fail s!"an array with a greatest length (`Limit`) in {what} {notYet}"

/-- The number of elements of an array, in words. -/
def lengthText (env : Kernel.Environment) (what : String) (e : Expr) : IO String := do
  let e ← headOf env what e
  match e.getAppFn.constName?, e.getAppArgs with
  | some (.str _ "upTo"), #[stop, limit] =>
    let ends := (← rangesOf env what stop).map fun (a, b) => if a == b then toString a else s!"{a} to {b}"
    let first := if ends.isEmpty then [] else [s!"up to the first one that is {" or ".intercalate ends}, this one included"]
    let limit ← headOf env what limit
    -- Without an element that ends it, the array has exactly as many as the limit says (`EndsAt`).
    let word := if ends.isEmpty then "always" else "at most"
    let most ← if limit.isAppOf ``Option.none then pure [] else do
      let most ← headOf env what limit.appArg!
      match most.getAppFn.constName?, most.getAppArgs with
      | some (.str _ "minus"), #[a, b] => pure [s!"{word} x{← natOf env what a} - x{← natOf env what b}, and none if that is negative"]
      | some (.str _ "reg"), #[r] => pure [s!"{word} the number in x{← natOf env what r}"]
      | _, _ => fail s!"{what} has a limit of a kind that judge.lean does not know"
    if first.isEmpty && most.isEmpty then fail s!"{what} has an array that ends nowhere: `upTo` with no element that ends it and no limit"
    return ", and ".intercalate (first ++ most)
  | some (.str _ "given"), #[] => return "as many as the caller chooses"
  | some (.str _ "endAt"), #[r] => return s!"up to the address in x{← natOf env what r}"
  | some (.str _ "asMany"), #[_, r, _] => return s!"as many as the array of the same description that ends at the address in x{← natOf env what r} has"
  | some (.str _ "anywhere"), #[n] => return s!"always {8 * (← natOf env what n)}"
  | _, _ => return (← numberText env what e).1

/-- The variable of the header in which the byte at this distance from the load address lies: its name, the number of that byte in it, and whether the function may change the variable. `mine`: the header's variables, which are compared with the program file. That 8 bytes begin there which the variable names as one field, `pointerInVars` of the library asks. -/
def variableAt (env : Kernel.Environment) (what : String) (mine : List (String × Expr)) (place : Nat) : IO (Option (String × Nat × Bool)) := do
  for (n, own) in mine do
    let part ← fieldsOf env s!"a variable of {what}" (claimNs ++ `Memory.Variable) [`name, `at_, `size, `parts, `written] own
    let start ← natOf env what (part `at_)
    if start ≤ place && place < start + (← natOf env what (part `size)) then return some (n, place - start, ← boolOf env s!"`written` of {n} in {what}" (part `written))
  return none

/-- The variables of the program in a description. Each must be one of the header's, `mine`, which are compared with the program file: the same name, place, size and fields. The library asks only for place and size (`Assumption.sound`),
and then the description could show another name or other fields than the header. It may change one only if the header says so, too. The answer: the names, and whether each may change. -/
def describedVariables (env : Kernel.Environment) (what : String) (mine : List (String × Expr)) (told : Expr) : IO (List (String × Bool)) := do
  let rows := s!"`vars` in {what}"
  let names := [`name, `at_, `size, `parts, `written]
  let mut found := []
  for item in ← listOf env rows told do
    let part ← fieldsOf env s!"an entry of {rows}" (claimNs ++ `Memory.Variable) names item
    let mut same := none
    for (n, own) in mine do
      let its ← fieldsOf env s!"a variable of the header" (claimNs ++ `Memory.Variable) names own
      if [`name, `at_, `size, `parts].all fun x => sameType env (part x) (its x) then same := some (n, its)
    let some (n, its) := same | fail s!"{rows} has a variable that is not in `vars` of the header. Each one must stand there, too, with the same name, address, size and fields"
    let changes ← boolOf env s!"`written` of {n} in {rows}" (part `written)
    if changes && !(← boolOf env s!"`written` of {n} in the header" (its `written)) then fail s!"{rows} says that {n} may change, and `vars` of the header says that it does not"
    if found.any (·.1 == n) then fail s!"{rows} names {n} twice"
    found := found ++ [(n, changes)]
  return found

/-- What a described function does with a block or an array: the name of its `Use`, if that is open. -/
def usedAs (env : Kernel.Environment) (what : String) (use : Expr) : IO String := do
  let some (.str front kind) := (← headOf env what use).getAppFn.constName? | fail s!"the kernel can't compute `use` in {what}"
  unless front == claimNs ++ `Memory.Use do fail s!"the kernel can't compute `use` in {what}"
  closedKind env what `use use
  return kind

/-- A block in the description of an assumed function, in words: its use, and where it stands, how many bytes it has and which of them the description speaks of. The bytes between its parts are named by what is left out, for the claim says that they stay. -/
def describedBlock (env : Kernel.Environment) (what : String) (item : Expr) : IO (String × String) := do
  let entry := s!"an entry of {what}"
  let part ← fieldsOf env entry (claimNs ++ `Memory.Block) [`place, `size, `align, `parts, `use, `null, `loose] item
  let use ← usedAs env what (part `use)
  let size ← natOf env what (part `size)
  let spans ← (← listOf env s!"`parts` in {entry}" (part `parts)).mapM fun p => do
    let of ← fieldsOf env s!"a part in {entry}" (claimNs ++ `Memory.Part) [`offset, `size, `count, `valid] p
    let first ← natOf env what (of `offset)
    let wide ← natOf env what (of `size)
    let count ← natOf env what (of `count)
    let span := (first, first + wide * count)
    -- `BlocksAfter` asks `Valid` of what the function leaves there, so a range is assumed beside the model.
    let within := (← rangesOf env what (of `valid)).map fun (a, b) => if a == b then toString a else s!"{a} to {b}"
    return (span, if use == "read" || within.isEmpty || count == 0 then "" else
      s!", and it is assumed that {if count == 1 then "the number" else "each number"} of {wide} byte{if wide == 1 then "" else "s"} {if count == 1 then "at" else "from"} byte {first} of it{if count == 1 then "" else s!" on, {count} of them,"} is {" or ".intercalate within} when the function comes back")
  let ranges := String.join (spans.map (·.2))
  -- Parts that touch each other are one span.
  let spans := (((spans.map (·.1)).filter fun (a, b) => a < b).toArray.qsort (·.1 < ·.1)).toList.foldl (init := []) fun (done : List (Nat × Nat)) (a, b) => match done with
    | (x, y) :: more => if a ≤ y then (x, max y b) :: more else (a, b) :: done
    | [] => [(a, b)]
  let place := s!"{size} byte{if size == 1 then "" else "s"} at {← whereText env what (part `place)}"
  let named := if spans == [(0, size)] then place else if spans.isEmpty then s!"{place}, none of them named" else
    s!"{place}, of these only byte{if spans matches [(_, _)] && spans.all (fun (a, b) => b == a + 1) then "" else "s"} {" and ".intercalate (spans.reverse.map fun (a, b) => if b == a + 1 then toString a else s!"{a} to {b - 1}")}"
  let null ← if ← boolOf env s!"`null` in {entry}" (part `null) then nullText env what "nothing" (part `place) else pure ""
  let loose ← boolOf env s!"`loose` in {entry}" (part `loose)
  let rest := if use == "read" || spans == [(0, size)] then "" else if loose then ", and the bytes of it that are not named may hold anything afterwards" else ", and the bytes of it that are not named stay as they are"
  return (use, named ++ null ++ rest ++ ranges)

/-- Does the count of a length lie in a block of this description that the function only reads, and that is never NULL? Then it is the same number before and after the call, so it can say how long an array is that the function changes.
`length`: `.stored PLACE OFFSET SIZE`, or `.computed` around such an amount. False for every other length. -/
def countStays (env : Kernel.Environment) (what : String) (blocks : List Expr) (length : Expr) : IO Bool := do
  let length ← headOf env what length
  let count ← if length.isAppOfArity (claimNs ++ `Memory.Length.stored) 3 then pure length.getAppArgs
    else if length.isAppOfArity (claimNs ++ `Memory.Length.computed) 4 then
      let amount ← headOf env what length.getAppArgs[0]!
      pure (if amount.isAppOfArity (claimNs ++ `Memory.Amount.stored) 4 then amount.getAppArgs else #[])
    else pure #[]
  let (some place, some offset, some size) := (count[0]?, count[1]?, count[2]?) | return false
  let last := (← natOf env what offset) + (← natOf env what size)
  blocks.anyM fun item => do
    let part ← fieldsOf env s!"an entry of {what}" (claimNs ++ `Memory.Block) [`place, `size, `align, `parts, `use, `null, `loose] item
    return (← usedAs env what (part `use)) == "read" && !(← boolOf env s!"`null` in {what}" (part `null)) && last ≤ (← natOf env what (part `size)) && sameType env (part `place) place

/-- The author's description of an assumed function, at a known address or behind a pointer. `mine`: the variables of the header. Refused: a field that is not open, a `use` or a length of a changed array that is not open, an array in a form that is closed for the header, and a number in v0
that is no double. That a description can't contradict itself is proved once for all (`never_contradicts_quiet`, `never_contradicts`), for each that passes `Assumption.sound` and is `Fair`; the certificate has a field for each. -/
def describedForms (env : Kernel.Environment) (who field : String) (mine : List (String × Expr)) (told : Name → Expr) : IO DescribedFound := do
  let what := s!"the description of {who} in {field}"
  closedFields env what (jointNs ++ `Described) `described describedFields told
  let rows := s!"`arrays` in {what}"
  let arrays ← listOf env rows (told `arrays)
  arrayForms env rows arrays
  let blocks ← listOf env s!"`blocks` in {what}" (told `blocks)
  let memory ← blocks.mapM fun item => describedBlock env s!"`blocks` in {what}" item
  let memory := memory ++ (← arrays.mapM fun item => do
    let part ← fieldsOf env s!"an entry of {rows}" (claimNs ++ `Memory.ArrayArg) [`size, `place, `length, `use] item
    let use ← usedAs env rows (part `use)
    unless use == "read" || (← countStays env s!"`blocks` in {what}" blocks (part `length)) do
      closedKind env s!"the length of an array that the function may change, in {rows}," `changed (part `length)
      let length ← headOf env rows (part `length)
      if length.isAppOfArity (claimNs ++ `Memory.Length.computed) 4 then closedKind env s!"the count of an array that the function may change, in {rows}," `counted length.getAppArgs[0]!
    let size ← natOf env rows (part `size)
    return (use, s!"elements of {size} byte{if size == 1 then "" else "s"} at {← whereText env rows (part `place)}, {← lengthText env rows (part `length)}"))
  let library ← boolOf env s!"`library` in {what}" (told `library)
  let vars ← describedVariables env what mine (told `vars)
  let mayEnd ← boolOf env s!"`mayEnd` in {what}" (told `mayEnd)
  let oneHeap ← boolOf env s!"`oneHeap` in {what}" (told `oneHeap)
  let float ← headOf env s!"`float` in {what}" (told `float)
  if float.isAppOfArity ``Option.none 1 then return { who, memory, vars, float := false, library, oneHeap, mayEnd }
  unless float.isAppOfArity ``Option.some 2 && (← natOf env s!"`float` in {what}" float.appArg!) == 64 do
    fail s!"`float` in {what} is not opened yet for this size: this check supports a double (`some 64`)"
  return { who, memory, vars, float := true, library, oneHeap, mayEnd }

/-- For a function that deals with blocks by its description: the places where a block may stand that it takes back, in words, and the alignment of each new block. `may`: the places that `.dealing` names; none for `.described`.
The library's header check compares both lists, too; here the refusal says which two things don't fit. -/
def dealsWith (env : Kernel.Environment) (who field : String) (outside : Expr) (may : Option Expr) : IO (Option (List String × Nat)) := do
  let what := s!"`outside` of {who} in {field}"
  let o ← headOf env what outside
  let blocks ← if o.isAppOfArity (jointNs ++ `Outside.system) 1 then some <$> headOf env what o.appArg! else pure none
  match may, blocks.filter (·.isAppOfArity (jointNs ++ `Blocks.told) 2) with
  | none, none => return none
  | none, some _ => fail s!"{what} is `.told`, so what {who} does with blocks must stand in its description: write `.dealing d may` in place of `.described d`"
  | some _, none => fail s!"the description of {who} in {field} says what it does with blocks (`.dealing`), so {what} must be `.system (.told may align)`, with the same places"
  | some may, some told =>
    unless sameType env may told.appFn!.appArg! do fail s!"{what} names other places for the blocks that {who} may take back than `.dealing` does"
    let places ← (← listOf env what may).mapM (whereText env what)
    let align ← natOf env what told.appArg!
    unless [1, 2, 4, 8, 16].contains align do fail s!"{what}: each new block stands at a multiple of {align}. This claim knows only 1, 2, 4, 8 and 16"
    return some (places, align)

/-- Memory that a function lends (`Assumption.lends`), each piece in words: where it begins, its size, its alignment. The library's header check (`lendsSound`) fixes the rest: only a described function at a known address, whose whole x0 the description tells, and `behind` only through a piece before it. -/
def lentMemory (env : Kernel.Environment) (who field : String) (lends : Expr) : IO (List (String × Nat × Nat)) := do
  let what := s!"`lends` of {who} in {field}"
  (← listOf env what lends).mapM fun item => do
    let part ← fieldsOf env what (jointNs ++ `Lend) [`at_, `size, `align] item
    let at_ ← headOf env what (part `at_)
    let place ← if at_.isAppOfArity (jointNs ++ `LentAt.result) 2 then do
        match ← natOf env what at_.appFn!.appArg!, ← natOf env what at_.appArg! with
        | 0, 0 => pure "the address in x0"
        | n, 0 => pure s!"the address in x0 plus {n}"
        | 0, n => pure s!"the address in x0 minus {n}"
        | n, m => pure s!"the address in x0 plus {n} minus {m}"
      else if at_.isAppOfArity (jointNs ++ `LentAt.behind) 2 then do
        pure s!"the address that stands in the 8 bytes at byte {← natOf env what at_.appArg!} of piece {← natOf env what at_.appFn!.appArg!}"
      else fail s!"{what} begins at a place that this check can't say in words"
    return (place, ← natOf env what (part `size), ← natOf env what (part `align))

/-- The functions with a reviewed description, and what `outside` must be for each: whether it makes system calls. For some somebody has read that in the machine code (NO_CALLS_READ in joint.py), for the others it is only what the standard's text lets one assume; `check` says which. The second text is NAME, the front of the
constants in the library. Two kinds. With one thing left open (`true`): `NAMESays` and `NAMEModel f`; if there is a `NAMEAnswer f`, too, the model is `exactly (NAMEAnswer f)` and may be written so. With nothing left open (`false`): `NAMESays` and `NAMEModel` without an
argument, a relation that allows every answer that somebody has read. Those of `reviewedForms` have an argument all the same, but nothing is open in it. -/
def reviewedNames : List (String × String × Expr × Bool) :=
  let quiet := mkConst (jointNs ++ `Outside.quiet)
  let system := .app (mkConst (jointNs ++ `Outside.system)) (mkConst (jointNs ++ `Blocks.none))
  [("strtod", "strtod", quiet, true), ("getpriority", "getpriorityKeepsErrno", system, false), ("setpriority", "setpriorityKeepsErrno", system, false), ("epoll_ctl", "epollCtl", system, false), ("write", "write", system, false),
   ("clock_gettime", "clockGettime", system, true), ("pthread_mutex_lock", "mutexLock", system, false), ("pthread_mutex_unlock", "mutexUnlock", system, false),
   ("__fprintf_chk", "fprintfChk", system, false), ("fputc", "fputc", system, false), ("__explicit_bzero_chk", "explicitBzeroChk", quiet, false),
   ("__memcpy_chk", "memcpyChk", quiet, false), ("__vsnprintf_chk", "vsnprintfChk", system, false),
   ("strncmp", "strncmp", quiet, false), ("strncpy", "strncpy", quiet, false), ("__strcpy_chk", "strcpyChk", quiet, false), ("__strcat_chk", "strcatChk", quiet, false),
   ("__strncpy_chk", "strncpyChk", quiet, false), ("__memset_chk", "memsetChk", quiet, false), ("memchr", "memchr", quiet, false), ("strrchr", "strrchr", quiet, false),
   ("strstr", "strstr", quiet, false), ("strcspn", "strcspn", quiet, false), ("close", "close", system, false)]

/-- Those with a description for ONE format, which the author names: `NAMESays FORMAT` and `NAMEModel FORMAT`, with the same closed text in both. -/
def reviewedForms : List String := ["__fprintf_chk", "__vsnprintf_chk"]

/-- Those of `reviewedForms` whose arguments stand behind a `va_list`: `NAMESays G FORMAT` and `NAMEModel G FORMAT`. `G`, a number, says how many of the arguments stand in saved registers. -/
def reviewedSaved : List String := ["__vsnprintf_chk"]

/-- The bytes of such a format, and for `reviewedSaved` the number of saved registers. `parts`: what stands behind the name. Refused if the description does not know what the format asks for: its condition is then false for every call, so an answer that calls it reviewed would mislead. -/
def formatOf (env : Kernel.Environment) (who : String) (parts : Array Expr) : IO (List Nat × Option Nat) := do
  let some format := parts.back? | fail s!"judge.lean finds no format in the description of {who}"
  let what := s!"the format in the description of {who}"
  let bytes ← (← listOf env what format).mapM fun b => natOf env what (mkApp2 (mkConst ``BitVec.toNat) (mkRawNatLit 8) b)
  let text := (String.ofList (bytes.map Char.ofNat)).quote
  let asked ← headOf env what (.app (mkConst (claimNs ++ `Library.C.shown)) format)
  unless asked.isAppOfArity ``Option.some 2 do
    fail s!"the reviewed description of {who} doesn't know the format {text}. It knows ordinary characters, %%, %s, and %d, %u and %x, these three also with 0 and one digit from 1 to 9 for the width, as in %02x. For another format nothing is described, and the statement would cover no call of {who}"
  let count := (← listOf env what asked.appArg!).length
  if reviewedSaved.contains who then
    let some saved := parts[0]? | fail s!"judge.lean finds no number of saved registers in the description of {who}"
    let saved ← natOf env s!"the number of saved registers in the description of {who}" saved
    unless saved ≤ 8 do fail s!"the reviewed description of {who} is given {saved} saved registers. More than 8 are never saved, so its condition is false, and the statement would cover no call of {who}"
    return (bytes, some saved)
  unless count ≤ 5 do fail s!"the format {text} of {who} asks for {count} arguments. The reviewed description knows at most 5: the others would stand on the stack"
  return (bytes, none)

/-- Those whose description is right only if the function is called AT MOST ONCE in a call of the checked one: `clockGettimeModel now` has ONE time for all of them. From the list only with one place in the code; that this place is not in a loop, nobody checks, so `joint.py` says it. -/
def reviewedOnce : List String := ["clock_gettime"]

/-- Fresh variables for a value of `type`: one for each part of a plain product, else one. Gives back the value that they make, and the variables with their types. -/
partial def freshParts (env : Kernel.Environment) (mark : Name) (lctx : LocalContext) (type : Expr) (count : Nat := 0) : LocalContext × Expr × List (Expr × Expr) :=
  let whole := match Kernel.whnf (.ofKernelEnv env) {} type with
    | .ok e => e.consumeMData
    | .error _ => type
  match whole.getAppFn, whole.getAppArgs with
  | .const ``Prod us, #[a, b] =>
    let (lctx, x, left) := freshParts env mark lctx a count
    let (lctx, y, right) := freshParts env mark lctx b (count + left.length)
    (lctx, mkAppN (mkConst ``Prod.mk us) #[a, b, x, y], left ++ right)
  | _, _ =>
    let x : FVarId := ⟨mark.num count⟩
    (lctx.mkLocalDecl x (mark.appendIndexAfter count) type, .fvar x, [(.fvar x, type)])

/-- What the answer calls one entry of `assumed`: the function, and its calls if other entries describe other calls of it. joint.py says it in the same words (`entry_name`). -/
def DescribedFound.label (d : DescribedFound) : String :=
  if d.calls.isEmpty then d.who else s!"{d.who} (where it is called at {", ".intercalate (d.calls.map hexadecimal)})"

/-- The model of each entry of `assumed`, `count` of them, as it stands in `models`. -/
def modelsIn (env : Kernel.Environment) (lctx : LocalContext) (models : Expr) (count : Nat) : List Expr := Id.run do
  let mut rest := models
  let mut found := []
  for _ in List.range count do
    let pair := match Kernel.whnf (.ofKernelEnv env) lctx rest with
      | .ok e => e.consumeMData
      | .error _ => rest
    let (model, more) := match pair.getAppFnArgs with
      | (``Prod.mk, #[_, _, m, more]) => (m, more)
      | _ => (.proj ``Prod 0 pair, .proj ``Prod 1 pair)
    found := found ++ [bare model]
    rest := more
  return found

/-- Which entries of `assumed` take description AND model from one shared file, as they stand: the position, the file, and the names of both. `items` as for `reviewedOnes`, `shared` from `sharedIn`.
Compared are constants, never a text, and nothing is opened: a description with an argument, one that is changed in place, and a constant of the author that only leads to the shared one are the author's own. -/
def sharedOnes (env : Kernel.Environment) (choice models : Expr) (items : List (Option String × Expr × Option Expr)) (shared : List (String × NameSet)) : List (Nat × String × Name × Name) :=
  if shared.isEmpty then [] else
  let (lctx, value, _) := freshParts env `chosen {} choice
  let found := (items.zip (modelsIn env lctx (mkApp models value) items.length)).zip (List.range items.length)
  found.filterMap fun (((who, says, _), model), position) => do
    guard who.isSome
    let .const a _ := says.consumeMData | none
    let .const b _ := model.consumeMData | none
    let (x, _) ← shared.find? fun (_, names) => names.contains a && names.contains b
    return (position, x, a, b)

/-- Which of the described functions come from the reviewed list. `items`: one for each entry of `assumed`, in its order: the function's name (none if the author gives no description), the description, and `outside` (none if it can't come from the list at all).
The answer names each entry by its position, never by the function: a function can stand there several times, once with the library's description and once with the author's.
Compared are constants of the library, never a text, and no other definition is opened. What the model leaves open is free only if it is the variable of `Choice` itself or one part of a plain product, and if it is a plain product itself, such as a time, then all its parts, one behind the other: then the statement holds for ALL values of that type.
Where the kernel gives no answer, the description counts as the author's, and as one that depends on the others. -/
def reviewedOnes (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (choice models : Expr) (items : List (Option String × Expr × Option Expr)) : List (Nat × Bool × Bool × List Nat × Option (Array Expr)) := Id.run do
  let list := claimNs ++ `Library.C
  let (lctx, value, parts) := freshParts env `chosen {} choice
  let (lctx, _, others) := freshParts env `other lctx choice
  let same (a b : Expr) : Bool := (Kernel.isDefEq (.ofKernelEnv env) lctx a b).toOption == some true
  -- The models, one for each entry.
  let found := (items.zip (modelsIn env lctx (mkApp models value) items.length)).map fun ((who, says, outside), model) => (who, says, model, outside)
  -- What a model of the list leaves open, if it is one.
  let its (name last : String) : Name := list ++ (name ++ last).toName
  let library (n : Name) : Bool := (env.find? n).isSome && !new.contains n
  let left (name : String) (model : Expr) : Option Expr := do
    if model.isAppOfArity (its name "Model") 1 then return model.appArg!
    guard (library (its name "Answer"))
    guard (model.isAppOfArity (jointNs ++ `exactly) 4)
    let answer := bare model.appArg!
    guard (answer.isAppOfArity (its name "Answer") 1)
    return answer.appArg!
  let mut free : List (Nat × Array Expr × Array Expr) := []
  let mut closed : List Nat := []
  let mut formats : List (Nat × Array Expr) := []
  for ((who, says, model, outside), position) in found.zip (List.range found.length) do
    let some name := who | continue
    let some (_, front, wanted, opens) := reviewedNames.find? (·.1 == name) | continue
    if reviewedForms.contains name then
      let says := says.consumeMData
      let count := if reviewedSaved.contains name then 2 else 1
      unless outside.any (sameType env · wanted) && library (its front "Says") && library (its front "Model") && says.isAppOfArity (its front "Says") count && model.isAppOfArity (its front "Model") count do continue
      -- One closed text in both, and before it the same closed number.
      let parts := says.getAppArgs
      if (parts.zip model.getAppArgs).all fun (a, b) => !a.hasFVar && !b.hasFVar && same a b then
        closed := closed ++ [position]
        formats := formats ++ [(position, parts)]
      continue
    unless outside.any (sameType env · wanted) && library (its front "Says") && library (its front "Model") && says.consumeMData.isConstOf (its front "Says") do continue
    unless opens do
      if model.isConstOf (its front "Model") then closed := closed ++ [position]
      continue
    let some x := left front model | continue
    let some opened := env.find? (its front "Model") | continue
    let .forallE _ type _ _ := opened.type | continue
    -- A value of this type, made of parts of its own; then the same value made of the parts of `Choice` from the `i`-th on.
    let (_, shape, kinds) := freshParts env `shape lctx type
    let from_ (all : List (Expr × Expr)) (i : Nat) := (all.drop i).take kinds.length
    let some i := (List.range parts.length).find? fun i =>
      let mine := from_ parts i
      mine.length == kinds.length && (mine.zip kinds).all (fun (a, b) => sameType env a.2 b.2) && same x (shape.replaceFVars (kinds.map (·.1)).toArray (mine.map (·.1)).toArray) | continue
    free := free ++ [(position, ((from_ parts i).map (·.1)).toArray, ((from_ others i).map (·.1)).toArray)]
  let mut out := []
  for ((who, _, model, _), position) in found.zip (List.range found.length) do
    if who.isNone then continue
    let chosen := !same model (model.replaceFVars (parts.map (·.1)).toArray (others.map (·.1)).toArray)
    let follows := free.filterMap fun (reviewed, part, changed) => if reviewed == position || same model (model.replaceFVars part changed) then none else some reviewed
    out := out ++ [(position, free.any (·.1 == position) || closed.contains position, chosen, follows, (formats.find? (·.1 == position)).map (·.2))]
  return out

/-- With `joint:`. Refuse the statement `stmt` of `what` unless it is `Joint.CertifiedJoint`, for every load address if the file has no fixed ones, and its header says of the
program file what check.py has read there: the code, exactly the called codes, the slot of the guard, tables, variables, places of the loader, and for each function of another library its stub,
the contract of the same name, and all calls. Each part is compared by the kernel, one by one, and a field that this list does not know is refused.
What is left is the author's. It can't hide an assumption about the program: `allowed`, `stack` and `value` get only numbers and contents (`Seen`, `Held`), never a state, the load address
or the guard, and the certificate holds an example that meets them. So they are printed, and no word is searched for in them, but for `Reply.left`, which is not opened yet (`closedReply`). -/
def jointShape (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (code : Name) (constants : List Bytes) (variables : List VariableOf) (facts : JointFacts)
    (callees : List Name) (stmt : Expr) (what : Name) (shared : List (String × NameSet) := []) : IO (JointFound × (Name → Expr)) := do
  if new.contains certifiedJoint then fail s!"your files define {certifiedJoint} themselves. It must be the one of the library"
  unless (env.find? certifiedJoint).isSome do fail s!"this check needs the joint claim: the statement of {what} must be written with {certifiedJoint}, and your files don't import it. It stands in CertiFFI/Card/Entry/CallSafety/JointClaim.lean"
  let e := behindUser env new stmt
  unless e.getAppFn.constName? == some certifiedJoint do fail s!"the statement of {what} must be {certifiedJoint}, with nothing in front of it"
  let args := e.getAppArgs
  let names := params env certifiedJoint
  unless names == #[`H, `Choice, `load, `returning, `models, `anyOf, `shifts, `allowed, `stack, `maxStack, `steps, `value, `handed] && args.size == names.size do
    fail s!"judge.lean does not know this form of {certifiedJoint}"
  let arg (n : Name) : Expr := ((names.idxOf? n).bind (args[·]?)).getD (mkConst ``False)
  let header ← fieldsOf env s!"the header in {what}" (jointNs ++ `Header) (jointAuthor ++ jointCompared ++ jointUnknown) (arg `H)
  let same (n : Name) (e : Expr) : Bool := sameType env (header n) e
  let bits (w n : Nat) := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit w) (mkRawNatLit n)
  let list (type : Expr) (es : List Expr) := es.foldr (fun e l => mkApp3 (mkConst ``List.cons [0]) type e l) (mkApp (mkConst ``List.nil [0]) type)
  let memory (n : Name) := mkConst (claimNs ++ `Memory ++ n)
  let here (field : String) := s!"`{field}` in the header of {what}"
  -- 1. The form.
  unless sameType env (arg `load) (mkConst (jointNs ++ (if facts.moved then `Load.anywhere else `Load.fixed))) do
    fail <| if facts.moved then s!"{what} must say `.anywhere`: Linux may load this file at any address" else s!"{what} must say `.fixed`: this program has fixed addresses"
  let says (n : Name) := sameType env (arg `returning) (mkConst (jointNs ++ `Returning ++ n))
  let never := says `never
  if says `onlyWithout then fail s!"{what} says `.onlyWithout`: that a function comes back only in calls without some of the assumed functions is not supported yet. Write `.back` if some call comes back, and `.never` if none does"
  unless never || says `back do fail s!"{what} must say `.back` or `.never`"
  if never then
    unless jointOpen.contains `never do fail s!"{what} must say `.back`: a function that never returns is not opened yet for this claim"
    if facts.exits.isEmpty then fail s!"{what} says `.never`: no call comes back. Then the statement must say where each call ends, and no exit is given. Name the functions that end it with --exit. For a function that runs for ever this claim has no form"
  unless jointOpen.contains (if facts.moved then `anywhere else `fixed) do fail s!"{what}: programs {if facts.moved then "that can be loaded at any address" else "with fixed addresses"} are not opened yet for this claim"
  closedFields env s!"the header of {what}" (jointNs ++ `Header) .anonymous (jointAuthor ++ jointCompared ++ jointUnknown) header
  unless jointOpen.contains `written do
    for (field, type) in [(`blocks, `Block), (`arrays, `ArrayArg)] do
      for item in ← listOf env (here field.toString) (header field) do
        unless sameType env (mkApp (mkConst (claimNs ++ `Memory ++ type ++ `use)) item) (mkConst (claimNs ++ `Memory.Use.read)) do
          fail s!"{here field.toString} names memory that the function changes. That is not opened yet: this check doesn't support that part of the claim"
  closedKind env (here "answer") `answer (header `answer)
  if never then
    unless (← headOf env (here "answer") (header `answer)).isConstOf (claimNs ++ `Memory.Answer.void) do fail s!"{what} says `.never`: no call comes back, so there is no result. {here "answer"} must be `.void`"
    unless (← listOf env (here "results") (header `results)).isEmpty do fail s!"{what} says `.never`: no call comes back, so there is no result. {here "results"} must be empty"
  let arrays ← listOf env (here "arrays") (header `arrays)
  arrayForms env (here "arrays") arrays (header := true)
  let mut untold : List (String × String) := []
  let mut moved : List (String × String × String) := []
  for item in arrays do
    let part ← fieldsOf env s!"an entry of {here "arrays"}" (claimNs ++ `Memory.ArrayArg) [`size, `place, `length, `use] item
    if (← headOf env (here "arrays") (part `length)).isConstOf (claimNs ++ `Memory.Length.given) then
      let size ← natOf env (here "arrays") (part `size)
      let use := if (← headOf env (here "arrays") (part `use)).isConstOf (claimNs ++ `Memory.Use.read) then "read" else "update"
      untold := untold ++ [(use, s!"elements of {size} byte{if size == 1 then "" else "s"} at {← whereText env (here "arrays") (part `place)}")]
    let place ← headOf env (here "arrays") (part `place)
    if place.isAppOfArity (claimNs ++ `Memory.Place.plus) 4 then
      moved := moved ++ [(s!"elements of {← natOf env (here "arrays") (part `size)} byte, {← lengthText env (here "arrays") (part `length)}", ← whereText env (here "arrays") place.getAppArgs[0]!, ← movedBy env (here "arrays") place)]
  for (field, name, count) in [("arrays", `arrays.more, arrays.length), ("assumed", `assumed.more, (← listOf env (here "assumed") (header `assumed)).length),
      ("structs", `structs.more, (← listOf env (here "structs") (header `structs)).length), ("lists", `lists.more, (← listOf env (here "lists") (header `lists)).length)] do
    if count > 1 && !jointOpen.contains name then fail s!"{here field} has {count} entries. More than one is not opened yet: this check doesn't support that part of the claim"
  let structs ← (← listOf env (here "structs") (header `structs)).mapM (structsText env (here "structs"))
  let lists ← (← listOf env (here "lists") (header `lists)).mapM (listText env (here "lists") (header `blocks))
  unless lists.isEmpty do
    unless sameType env (mkAppN (memory `listsSound) #[header `blocks, header `arrays, header `inputs, mkApp (mkConst (jointNs ++ `Header.pointers)) (arg `H), header `lists]) (mkConst ``Bool.true) do
      fail s!"{here "lists"}: the first pointer of the list is named elsewhere in the header, too, as a struct, an array, a number or a function. It must stand there only as the start of the list"
  let orders ← (if lists.isEmpty then [] else listOrders env new (arg `H) (arg `allowed)).mapM fun k => do
    let part ← fieldsOf env s!"the condition `ListOrder.holds` in {what}" (jointNs ++ `ListOrder.Order) [`list, `back, `last] k
    let last ← headOf env (here "lists") (part `last)
    -- If the list is empty, the condition wants 0 in the pointer to the last node. A limit there could leave out empty lists, and the answer says that they are covered. A limit on the pointer back needs no rule: without 0 there can be no `Example`, which has a list with two nodes, and one with 0 is printed at the field.
    let free ← if last.isAppOfArity (claimNs ++ `Memory.Place.stored) 2 then pure (sameType env (mkAppN (memory `pointerIn) #[header `blocks, mkConst ``Bool.true, last.appFn!.appArg!, last.appArg!]) (mkConst ``Bool.true))
      else do
        let r ← natOf env (here "lists") last.appArg!
        (← listOf env (here "inputs") (header `inputs)).allM fun w => do
          let w ← fieldsOf env (here "inputs") (claimNs ++ `Memory.RegBits) [`reg, `low, `bits, `valid] w
          return (← natOf env (here "inputs") (w `reg)) != r || (← rangesOf env (here "inputs") (w `valid)).isEmpty
    unless free do fail s!"the pointer to the last node, which `ListOrder.holds` in {what} names, has a limit (`valid`). This check doesn't support that: a call with an empty list could then be left out"
    return (← natOf env (here "lists") (part `back), ← pointerAt env (here "lists") (part `last))
  let lists := lists.map fun l => { l with orders }        -- There is only one list, and `ListOrder.sound` asks for its number.
  -- 2. The codes.
  -- With fixed addresses `listing` writes a code without a load address, and the claim asks for it at load address 0 only.
  let own := if facts.moved then mkConst code else .lam `base (mkApp (mkConst ``BitVec) (mkRawNatLit 64)) (mkConst code) .default
  unless same `code own do fail s!"{here "code"} must be {if facts.moved then "" else "fun _ => "}{code}{if facts.moved then " itself" else ""}"
  let form := if facts.moved then "fun base => [A.code base, B.code base]" else "fun _ => [A.code, B.code]"
  let .lam _ _ called _ ← headOf env (here "reaches") (header `reaches) | fail s!"write {here "reaches"} as {form}"
  let some reached := listItemsPlain called | fail s!"write {here "reaches"} out in place: {form}"
  let mut named : List Name := []
  for x in reached do
    let some c := match x.consumeMData, facts.moved with
        | .app g b, true => if b.consumeMData == .bvar 0 then g.consumeMData.constName? else none
        | .const c _, false => some c
        | _, _ => none
      | fail (if facts.moved then s!"write each code in {here "reaches"} as `NAME.code base`, with the bound load address itself. It is {x}" else s!"write each code in {here "reaches"} as `NAME.code`. It is {x}")
    unless callees.contains c && c != code do fail s!"{here "reaches"} names {c}. It may name only the code of a function that {code} reaches, given with --callee, and not {code} itself"
    if named.contains c then fail s!"{here "reaches"} names {c} twice"
    named := c :: named
  for c in callees do
    unless named.contains c do fail s!"{here "reaches"} leaves out {c}, which the function reaches"
  -- Loads and stores at any address. That each entry is one that states no alignment, and that none is left out, Lean has proved (`aligned`). Here the first number gets its name: the order is the one of `reaches` in this header.
  let owners := code :: named.reverse
  let unaligned (field : Name) : IO (List (Name × Nat)) := do
    (← listOf env (here field.toString) (header field)).mapM fun item => do
      let (``Prod.mk, #[_, _, k, i]) := (← headOf env (here field.toString) item).getAppFnArgs | fail s!"{here field.toString} has an entry that is no pair"
      let (k, i) := (← natOf env (here field.toString) k, ← natOf env (here field.toString) i)
      let some owner := owners[k]? | fail s!"{here field.toString} names instruction {i} of function {k}. 0 is {code}, and `reaches` has {owners.length - 1} more"
      return (owner, i)
  let loads ← unaligned `unalignedLoads
  let stores ← unaligned `unalignedStores
  -- 3. What the file says about its data.
  unless same `signs (mkConst (if facts.signs then ``Bool.true else ``Bool.false)) do
    fail s!"{here "signs"} must be `{facts.signs}`: {if facts.signs then "the function or a called one signs its return address" else "neither the function nor a called one signs its return address"}"
  let slot := match facts.slot with
    | some n => mkApp2 (mkConst ``Option.some [0]) (mkConst ``Nat) (mkRawNatLit n)
    | none => mkApp (mkConst ``Option.none [0]) (mkConst ``Nat)
  unless same `guard slot do
    fail <| match facts.slot with
      | some n => s!"{here "guard"} must be `some {hexadecimal n}`, the place that the program file names for the address of the stack guard"
      | none => s!"{here "guard"} must be `none`: no compared code reads the stack guard"
  let tables ← listOf env (here "data") (header `data)
  unless tables.length == constants.length do
    fail s!"{here "data"} has {tables.length} constants, and {constants.length} are given with --constant. Give each one that the statement names, once and in its order"
  for (item, (at', raw)) in tables.zip constants do
    let own := mkApp2 (memory `Constant.mk) (mkRawNatLit at') (list (mkApp (mkConst ``BitVec) (mkRawNatLit 8)) (raw.map (bits 8)))
    unless sameType env item own do fail s!"a constant in {here "data"} is not what the program file has at {hexadecimal at'}. Give them in the order of the statement"
  let vars ← listOf env (here "vars") (header `vars)
  -- The places in `blocks` and `arrays` that are counted from the first instruction. What the program file says of them is compared below.
  let mut fromStart : List (Nat × List Nat) := []
  for (field, type, parts) in [(`blocks, `Block, [`place, `size, `align, `parts, `use, `null, `loose]), (`arrays, `ArrayArg, [`size, `place, `length, `use])] do
    for item in ← listOf env (here field.toString) (header field) do
      let part ← fieldsOf env s!"an entry of {here field.toString}" (claimNs ++ `Memory ++ type) parts item
      if let some one := ← startOf env (here field.toString) (part `place) then
        if fromStart.contains one then fail s!"{here field.toString} names {if one.2.isEmpty then "the place" else if one.2.length == 1 then "the variable whose address stands" else s!"a struct (by the offsets {one.2}) behind the address"} {one.1} bytes after the first instruction a second time"
        fromStart := one :: fromStart
  -- A variable of this file that holds the address of a struct: the header names it in `blocks`, by its distance from the first instruction, and not in `vars` as well.
  let pointed := facts.ownPlaces.filter fun (d, _) => fromStart.contains (d, [])
  let inVars := variables.filter fun v => !pointed.any (·.2 == v.1)
  unless vars.length == inVars.length do
    fail <| (if pointed.isEmpty then s!"{here "vars"} has {vars.length} variables, and {inVars.length} are given with --variable" else
      s!"{here "vars"} names {vars.length}, --variable gives {inVars.length} (beside {", ".intercalate (pointed.map (·.2))}, which `blocks` names by the distance from the first instruction)") ++ ". Give each one that the statement names, once and in its order"
  let changing ← (vars.zip inVars).mapM fun (item, wanted) => return (wanted.1, (← compareVariable env what item wanted).1)
  -- One for each --variable, in that order. `Header.sound` lets a block that is counted from the first instruction only be read.
  let written := variables.map fun v => changing.any fun (n, changes) => n == v.1 && changes
  let mine := (inVars.map (·.1)).zip vars
  let mut places : List Nat := []
  for item in ← listOf env (here "links") (header `links) do
    let (``Prod.mk, #[_, _, a, b]) := (← headOf env (here "links") item).getAppFnArgs | fail s!"{here "links"} has an entry that is no pair"
    let pair := (← natOf env (here "links") a, ← natOf env (here "links") b)
    unless facts.links.contains pair do
      fail s!"{here "links"} says that the loader writes base + {hexadecimal pair.2} at {hexadecimal pair.1}. The program file does not say so, or no compared code loads it"
    if places.contains pair.1 then fail s!"{here "links"} names {hexadecimal pair.1} twice"
    places := pair.1 :: places
  -- Both ways: joint.py says of each entry that the kernel has compared it.
  for (place, goes) in facts.links do
    unless places.contains place do
      fail s!"{here "links"} leaves out ({hexadecimal place}, {hexadecimal goes}). The compared code loads the address that stands there, and the loader writes base + {hexadecimal goes}. Name it, even if no call that the statement covers comes to this load"
  -- Variables that the loader finds by their names. Both ways, as for `links`: joint.py says of each entry that the kernel has compared it.
  unless fromStart.isEmpty || (facts.moved && jointOpen.contains `outer) do fail s!"{here "blocks"} has a place that is counted from the first instruction (`.start`). {if facts.moved then "That is not opened yet: this check doesn't support that part of the claim" else "That is only for a file that Linux may load at any address"}"
  for (d, steps) in fromStart do
    let reads := !steps.isEmpty
    unless (facts.outer ++ facts.ownPlaces).any (·.1 == d) do
      fail s!"{here "blocks"} says that {d} bytes after the first instruction stands the address of something that the loader finds by its name. The program file does not say so, or no compared code loads it. A variable of this file can stand there, too, if --variable gives it and it has 8 bytes"
    if reads && !fromStart.contains (d, []) then fail s!"{here "blocks"} names a variable by the address {d} bytes after the first instruction, but not the 8 bytes there (`.start {d}`)"
    -- `Block.sound` of the library wants each pointer on the way in a block, too; here it gets its reason.
    if steps.length ≥ 2 && !fromStart.contains (d, steps.dropLast) then
      let name := ((facts.outer ++ facts.ownPlaces).find? (·.1 == d)).elim "" (·.2)
      let ways := if facts.ownPlaces.any (·.1 == d) then steps else steps.drop 1
      fail s!"{here "blocks"} names {structBehind name ways}, but not {if ways.length ≤ 1 then s!"the variable {name}" else structBehind name ways.dropLast}, where its address stands"
    if reads && facts.outerCode.contains d then fail s!"{here "blocks"} names memory behind the address {d} bytes after the first instruction. The program file has the address of a function there, or of a variable of its own. For the statement that is only a number: name the 8 bytes (`.start {d}`) and nothing behind them"
  -- The library's own rule for every other field. `Header.sound` asks for it, so without it there is no certificate; here it gets its reason.
  unless facts.outer.isEmpty || sameType env (mkApp (mkConst (jointNs ++ `Header.otherNoStart)) (arg `H)) (mkConst ``Bool.true) do
    fail s!"the header of {what} has a place that is counted from the first instruction (`.start`) in `coded`, `points`, `structs`, `lists`, the length of an array, or a description in `assumed`. `Header.sound` in the library is false for it, so this statement can have no proof. Only `blocks`, the places of `arrays`, and `entry` in `assumed` can have one"
  for (d, name) in facts.outer do
    unless fromStart.contains (d, []) do
      fail s!"{here "blocks"} leaves out the place {d} bytes after the first instruction. The compared code loads the address of {name} from there. Name it (`.start {d}`), even if no call that the statement covers comes to this load"
  -- Pointers that lead into this file. Only the place is the author's: what begins at the address says the file.
  let begins := facts.codes.map (·.1) ++ constants.map (·.1) ++ variables.map (·.2.1)
  let mut points : List (String × Nat) := []
  for item in ← listOf env (here "points") (header `points) do
    let (``Prod.mk, #[_, _, p, d]) := (← headOf env (here "points") item).getAppFnArgs | fail s!"{here "points"} has an entry that is no pair"
    let (place, goes) := (← placeText env (here "points") p, ← natOf env (here "points") d)
    unless begins.contains goes do
      fail s!"{here "points"} says that {place} holds the address {hexadecimal goes} of the program file. Nothing that this check has compared begins there: no function, and nothing given with --constant or --variable. Functions begin at {(facts.codes.map (·.1)).map hexadecimal}"
    if points.any (·.1 == place) then fail s!"{here "points"} names {place} twice"
    points := points ++ [(place, goes)]
  -- Places where a jump or call through a register may land. The claim assumes that their pages are not guarded.
  let lands ← (← listOf env (here "lands") (header `lands)).mapM (natOf env (here "lands"))
  for place in lands do
    unless facts.codes.any fun (start, count) => start ≤ place && place < start + 4 * count && (place - start) % 4 == 0 do
      fail s!"{here "lands"} names {hexadecimal place}. No instruction of the compared code begins there"
  unless lands.eraseDups.length == lands.length do fail s!"{here "lands"} names a place twice"
  unless lands.isEmpty do
    if facts.guarded then
      fail s!"{here "lands"} assumes that pages of the code are not guarded. But this file asks Linux to guard its code pages (it is built for BTI). Then the condition may be false, and this check does not support such a file here"
    if facts.registers.calls.isEmpty && facts.registers.inner.isEmpty && facts.registers.jumps.isEmpty then
      fail s!"{here "lands"} names places for a jump through a register, and no compared code has such a jump or call. Leave them out"
  for start in facts.loose do
    unless lands.contains start do
      fail s!"{here "lands"} must name {hexadecimal start}: a function given with --callee begins there, and no call or jump to its name reaches it. Only a jump through a register can lead there. If none does, leave the option out"
  -- The slots that the loader fills at a first call: exactly those of the assumed functions of this file.
  let slots ← (← listOf env (here "slots") (header `slots)).mapM (natOf env (here "slots"))
  let late := (facts.far.filterMap (·.late)).eraseDups
  unless late.isEmpty || jointOpen.contains `slots do fail s!"{here "slots"}: a file that is not linked with -z now is not opened yet: this check doesn't support that part of the claim"
  unless slots.eraseDups.length == slots.length do fail s!"{here "slots"} names a place twice"
  for place in slots do
    unless late.contains place do
      fail s!"{here "slots"} names {hexadecimal place}. No assumed function that the compared code calls has a slot there that the loader fills at the first call. {if late.isEmpty then "This code has no such slot: leave `slots` out" else s!"Such slots are at {late.map hexadecimal}"}"
  -- The facts about an answer with a new block are proved with slots for `.gives` only, and the answer names malloc and calloc alone. So an allocator that is not the C library is refused here, too (CT2 m2787).
  unless late.isEmpty do
    for entry in ← listOf env (here "assumed") (header `assumed) do
      let kind ← headOf env s!"`outside` in {here "assumed"}" (.app (mkConst (jointNs ++ `Assumption ++ `outside)) entry)
      if kind.isAppOfArity (jointNs ++ `Outside.system) 1 then
        let blocks ← headOf env s!"`outside` in {here "assumed"}" kind.appArg!
        let says ← headOf env s!"`says` in {here "assumed"}" (.app (mkConst (jointNs ++ `Assumption ++ `says)) entry)
        let ofC ← if says.isAppOfArity (jointNs ++ `Says.library) 1 then do
            let name ← headOf env s!"`says` in {here "assumed"}" says.appArg!
            pure (name.isConstOf (jointNs ++ `Known.malloc) || name.isConstOf (jointNs ++ `Known.calloc))
          else pure false
        if [`moves, `told].any (fun n => blocks.getAppFn.isConstOf (jointNs ++ `Blocks ++ n)) || (blocks.getAppFn.isConstOf (jointNs ++ `Blocks.gives) && !ofC) then
          fail s!"this file is not linked with -z now, and {here "assumed"} names a function that hands out or moves blocks of memory and is neither malloc nor calloc of the C library. The two are not supported together yet. Link the file with -z now"
  for far in facts.far do
    if let some place := far.late then
      unless slots.contains place do
        fail s!"{here "slots"} must name {hexadecimal place}: this file is not linked with -z now, so the loader fills the slot of {far.name} at the first call. Write `slots := [{", ".intercalate (late.map hexadecimal)}]`, or link the file with -z now"
  -- 4. The functions of other libraries.
  let mut rooms : List (String × Nat) := []
  let mut pointers : List (String × Nat × Bool × Sites) := []
  let mut takers : List (String × Nat) := []
  let mut givers : List (String × Nat) := []
  let mut allocators : List Json := []
  let mut order : List String := []
  let mut described : List String := []
  let mut found : List DescribedFound := []
  let mut system : List String := []
  let mut errnos : List (String × String) := []
  let mut origins : List (Option String × Expr × Option Expr) := []        -- One for each entry of `assumed`, for `reviewedOnes`.
  let mut contracts : List (String × String × String × Nat) := []
  let mut holders : List (String × String) := []
  let mut reached : List (String × String × Bool × String) := []
  let mut through : List Nat := []        -- The places in the loader's table of the variables through which the address of an assumed function is found.
  -- Where the statement says that such a function is reached through a register, the compared code must have such a call or jump.
  let comparedSites (who : String) (given : Sites) : IO Unit := do
    for (field, mine, all, kind) in [("calls", given.calls, facts.registers.calls, "a call (`blr`)"), ("inner", given.inner, facts.registers.inner, "a jump (`br`) in a function that is called on the way"),
        ("jumps", given.jumps, facts.registers.jumps, "a last jump (`br`) of the function itself, or of one that it reaches by jumps alone,")] do
      for x in mine do
        unless all.contains x do
          fail s!"{here "assumed"} gives {who} the {field} {mine.map hexadecimal}. At {hexadecimal x} the compared code has not {kind} to an address in a register. It has them at {all.map hexadecimal}"
  let items ← listOf env (here "assumed") (header `assumed)
  -- What an entry says beside description and model: all its other fields, so that a new one can't be forgotten, and of `.dealing` the places.
  let beside (part : Name → Expr) (says : Expr) : List (String × Expr) :=
    (assumptionFields.filter (· != `says)).map (fun f => (toString f, part f)) ++ (((ownDescription says).bind (·.2)).toList.map fun places => ("the places in `.dealing`", places))
  -- The functions that are named by their place, one for each entry.
  let starts ← items.filterMapM fun item => do
    let part ← fieldsOf env s!"an entry of {here "assumed"}" (jointNs ++ `Assumption) assumptionFields item
    let entry ← headOf env (here "assumed") (part `entry)
    if entry.isAppOfArity (jointNs ++ `Entry.at_) 1 then return some (← natOf env (here "assumed") entry.appArg!) else return none
  let mut firsts : List (String × Nat × Expr × Bool × Bool × String) := []        -- For a function with several entries what the first one says; the others must say the same, for the answer says it once.
  let mut taken : List (String × Nat) := []        -- The calls that its entries have named so far.
  for item in items do
    let part ← fieldsOf env s!"an entry of {here "assumed"}" (jointNs ++ `Assumption) assumptionFields item
    let entry ← headOf env (here "assumed") (part `entry)
    let sites (field : Name) : IO (List Nat) := do (← listOf env (here "assumed") (part field)).mapM (natOf env (here "assumed"))
    -- `lendsSound` of the library refuses this, too; here it gets its reason.
    unless (← listOf env (here "assumed") (part `lends)).isEmpty || entry.isAppOfArity (jointNs ++ `Entry.at_) 1 && (← headOf env (here "assumed") (part `says)).isAppOfArity (jointNs ++ `Says.described) 1 do
      fail s!"an entry of {here "assumed"} lends memory (`lends`). Only a function at a known address that the author describes with `.described` can do that in this version"
    -- A function whose address stands in a variable of the program: its name in the answer, and that of the variable.
    let inVariable : IO (String × String) := do
      let place ← natOf env (here "assumed") entry.appArg!
      let some (holder, first, changes) := ← variableAt env (here "vars") mine place
        | fail s!"{here "assumed"} has a function whose address stands in a variable at {hexadecimal place}. None of the variables given with --variable is there"
      let who := s!"the function whose address stands {if first == 0 then "in" else s!"at byte {first} of"} the variable {holder}"
      if changes then fail s!"{here "vars"} says that the function may change {holder}, and {here "assumed"} names {who}. Then nobody knows which function that is at the call. This check supports only a variable that stays as it is"
      return (who, holder)
    let inOne := entry.isAppOfArity (jointNs ++ `Entry.behindVar) 1 && jointOpen.contains `assumed.behindVar
    -- One that the author describes is the same behind a pointer and behind a variable.
    if entry.isAppOfArity (jointNs ++ `Entry.behind) 1 && jointOpen.contains `assumed.behind || inOne && (← headOf env (here "assumed") (part `says)).isAppOfArity (jointNs ++ `Says.described) 1 then
      let who ← if inOne then
          let (who, holder) ← inVariable
          holders := holders ++ [(who, holder)]
          pure who
        else
          match ← startOf env (here "assumed") entry.appArg! with
          | none =>
            let place ← placeText env (here "assumed") entry.appArg!
            pure s!"the function whose address stands {if place.startsWith "x" then "in" else "at"} {place}"
          | some (d, steps) =>
            let own := facts.ownPlaces.any (·.1 == d)
            let some (_, name) := (facts.outer ++ facts.ownPlaces).find? (·.1 == d)
              | fail s!"{here "assumed"} has a function whose address is found from the place {d} bytes after the first instruction on. The program file has no address there that the loader finds by a name, or no compared code loads it, and --variable gives no variable of 8 bytes that stands there"
            let ways := if own then steps else steps.drop 1
            -- The place itself is data of the file, no code; `Header.sound` refuses it, too.
            if steps.isEmpty then fail s!"{here "assumed"} names the place {d} bytes after the first instruction itself as a function. Write `.behind (.stored (.start {d}) 0)` for the function whose address stands there"
            if own && ways.length == 1 then fail s!"{here "assumed"} has {functionBehind name ways}, by the distance from the first instruction. For a variable of this file itself write `.behindVar` with its address, and name it in `vars`"
            if ways.isEmpty then
              unless facts.outerCode.contains d do fail s!"{here "assumed"} says that {name} itself is a function. In the program file it is a variable"
              -- The place belongs into the name only where the table has two places for one name.
              let place := s!"{d} bytes after the first instruction"
              let twice := (facts.outer.filter (·.2 == name)).length > 1
              let who := s!"the function that the loader has entered for {name}" ++ if twice then s!" {place}" else ""
              reached := reached ++ [(who, name, true, if twice then "" else s!"its address stands {place}")]
              pure who
            else
              if facts.outerCode.contains d then fail s!"{here "assumed"} has a function whose address is found in the memory behind {name}. The program file has the address of a function there, or of a variable of its own. For the statement that is only a number, and nothing behind it can be named"
              unless fromStart.contains (d, steps.dropLast) do fail s!"{here "assumed"} has {functionBehind name ways}, and {here "blocks"} doesn't name {if ways.length == 1 then s!"the variable {name}" else structBehind name ways.dropLast}"
              unless through.contains d do through := d :: through
              reached := reached ++ [(functionBehind name ways, name, false, if ways.length ≤ 1 then "" else "its address stands there")]
              pure (functionBehind name ways)
      closedFields env s!"the entry of {who} in {here "assumed"}" (jointNs ++ `Assumption) `assumed [`jumps, `inner, `keeps] part
      let says ← headOf env (here "assumed") (part `says)
      closedSays env who (here "assumed") says
      let given : Sites := { calls := ← sites `calls, inner := ← sites `inner, jumps := ← sites `jumps }
      let own ← isOwnAllocator env (here "assumed") says
      if ((ownDescription says).bind (·.2)).isSome then fail s!"{here "assumed"} gives {who} a description that deals with blocks (`.dealing`). For a function behind a pointer that is not opened yet"
      unless own || says.isAppOfArity (jointNs ++ `Says.described) 1 do
        fail s!"{here "assumed"} gives {who} a contract of the library. Nobody knows which function stands there: describe it (`.described`)"
      if own then
        allocators := allocators ++ [← ownAllocator env who (here "assumed") says (part `outside) order.length]
        givers := givers ++ [(who, order.length)]
        system := system ++ [who]
        errnos := errnos ++ [(who, "any")]
        origins := origins ++ [(none, says, none)]
      let mut library := true
      unless own do
        let told ← fieldsOf env s!"the description of {who} in {here "assumed"}" (jointNs ++ `Described) describedFields says.appArg!
        found := found ++ [{ ← describedForms env who (here "assumed") mine told with position := origins.length, adds := beside part says }]
        if ← systemCalls env who (here "assumed") (part `outside) (some told) then system := system ++ [who]
        errnos := errnos ++ [(who, ← errnoOf env who (here "assumed") header told)]
        if let some r := ← takesBack env who (here "assumed") (part `outside) (some told) then takers := takers ++ [(who, r)]
        library := !sameType env (told `library) (mkConst ``Bool.false)
        origins := origins ++ [(some who, says.appArg!, none)]        -- Nobody knows which function stands behind a pointer, so no description of it is a reviewed one.
      comparedSites who given
      if pointers.any (·.1 == who) then fail s!"{here "assumed"} has two entries for {who}"
      pointers := pointers ++ [(who, ← natOf env (here "assumed") (part `room), library, given)]
      order := order ++ [who]
      continue
    if inOne then
      let (who, holder) ← inVariable
      closedFields env s!"the entry of {who} in {here "assumed"}" (jointNs ++ `Assumption) `assumed [`jumps, `inner, `keeps] part
      let says ← headOf env (here "assumed") (part `says)
      closedSays env who (here "assumed") says
      let only := "Behind a variable this check supports only a description of your own (`.described`) and the contracts `.malloc`, `.calloc` and `.free` of the library"
      if ← isOwnAllocator env (here "assumed") says then fail s!"{here "assumed"} says that {who} is an allocator of the program's own. {only}"
      unless says.isAppOfArity (jointNs ++ `Says.library) 1 do fail s!"{here "assumed"} gives {who} a description that deals with blocks (`.dealing`). {only}"
      let known ← headOf env (here "assumed") says.appArg!
      let some contract := ["malloc", "calloc", "free"].find? fun c => jointOpen.contains (`known ++ c.toName) && known == mkConst (jointNs ++ `Known ++ c.toName)
        | fail s!"{here "assumed"} gives {who} another contract of the library. {only}"
      if ← systemCalls env who (here "assumed") (part `outside) none contract then system := system ++ [who]
      if let some r := ← takesBack env who (here "assumed") (part `outside) none then takers := takers ++ [(who, r)]
      if contract != "free" then givers := givers ++ [(who, order.length)]
      origins := origins ++ [(none, says, none)]
      let given : Sites := { calls := ← sites `calls, inner := ← sites `inner, jumps := ← sites `jumps }
      comparedSites who given
      if pointers.any (·.1 == who) then fail s!"{here "assumed"} has two entries for {who}"
      pointers := pointers ++ [(who, ← natOf env (here "assumed") (part `room), true, given)]
      contracts := contracts ++ [(who, contract, holder, order.length)]
      order := order ++ [who]
      continue
    unless entry.isAppOfArity (jointNs ++ `Entry.at_) 1 do fail s!"{here "assumed"} has a function behind a pointer. That is not opened yet: this check doesn't support that part of the claim"
    let start ← natOf env (here "assumed") entry.appArg!
    let some far := facts.far.find? (·.start == start)
      | fail s!"{here "assumed"} has a function at {hexadecimal start}. No function given with --library or --assumed that the compared code calls has its {if facts.moved then "stub" else "code or its stub"} there"
    let entries := (starts.filter (· == start)).length
    let again := s!"{here "assumed"} has {if entries == 2 then "two" else toString entries} entries for {far.name}"
    if entries > 1 then
      unless jointOpen.contains `assumed.twice do fail s!"{again}. More than one is not opened yet: this check doesn't support that part of the claim"
      unless far.contract.isEmpty do fail s!"{again}. A function with a contract of the library can stand there only once"
      unless far.inner.isEmpty && far.jumps.isEmpty do
        fail s!"{again}, and the compared code jumps to it at {(far.inner ++ far.jumps).map hexadecimal}. At a jump nothing tells which description counts, so such a function can stand there only once"
    let says ← headOf env (here "assumed") (part `says)
    closedSays env far.name (here "assumed") says
    let mut description : Option (Name → Expr) := none
    let own ← isOwnAllocator env (here "assumed") says
    if own then
      if entries > 1 then fail s!"{again}. An allocator of the program's own can stand there only once"
      unless far.contract.isEmpty do fail s!"{here "assumed"} says that {far.name} is an allocator of the program's own, but it is given with --library. Write `.library .{far.contract}`, or give it with --assumed"
      unless jointOpen.contains `assumed.described && jointOpen.contains `assumed.system do fail s!"{here "assumed"}: an allocator of the program's own is not opened yet: this check doesn't support that part of the claim"
      allocators := allocators ++ [← ownAllocator env far.name (here "assumed") says (part `outside) order.length]
      errnos := errnos ++ [(far.name, "any")]
    else if far.contract.isEmpty then
      -- The author's own description. `never_contradicts_quiet` of the library: without system calls, such an assumption does not contradict itself.
      unless jointOpen.contains `assumed.described do fail s!"{here "assumed"}: a description for {far.name} is not opened yet: this check doesn't support that part of the claim"
      let some (own, may) := ownDescription says
        | fail s!"{here "assumed"} gives {far.name} a contract of the library, but it is given with --assumed: describe it (`.described`). For a function of the C library give --library"
      let what := s!"the description of {far.name} in {here "assumed"}"
      let told ← fieldsOf env what (jointNs ++ `Described) describedFields own
      let word ← errnoOf env far.name (here "assumed") header told
      let lends ← lentMemory env far.name (here "assumed") (part `lends)
      if entries > 1 && !lends.isEmpty then fail s!"{again}, and one of them lends memory (`lends`). This check doesn't support that yet"
      let deals := (← dealsWith env far.name (here "assumed") (part `outside) may).map fun (places, align) => (places, align, order.length)
      found := found ++ [{ ← describedForms env far.name (here "assumed") mine told with position := origins.length, calls := ← if entries > 1 then sites `calls else pure [], keeps := ← sites `keeps, deals, lends := if lends.isEmpty then none else some (order.length, lends), adds := beside part says }]
      description := some told
      if entries > 1 then
        let (room, outside, library) := (← natOf env (here "assumed") (part `room), part `outside, !sameType env (told `library) (mkConst ``Bool.false))
        let mayEnd := !sameType env (told `mayEnd) (mkConst ``Bool.false)
        unless [mkConst (jointNs ++ `Outside.quiet), .app (mkConst (jointNs ++ `Outside.system)) (mkConst (jointNs ++ `Blocks.none))].any (sameType env outside) do
          fail s!"{again}. That is supported only for a function that neither hands out nor takes back blocks: `outside` must be `.quiet` or `.system .none`"
        if let some (_, room', outside', library', mayEnd', word') := firsts.find? (·.1 == far.name) then
          unless room == room' do fail s!"{again} with different numbers for `room`. The answer names one number for the function: write the largest one in all of them"
          unless sameType env outside outside' do fail s!"{again}, some with system calls and some without (`outside`). It is one function: write `.system .none` in all of them if it may make one"
          unless library == library' do fail s!"{again} that say different things about the memory of the C library (`library`). It is one function: write `true` in all of them if it may change that memory"
          unless mayEnd == mayEnd' do fail s!"{again}, and only some say that it may end the program (`mayEnd`). It is one function: write it in all of them or in none"
          unless word == word' do fail s!"{again} that say different things about `errno`: one tells its value after the call and another doesn't. This check doesn't support that"
        else firsts := firsts ++ [(far.name, room, outside, library, mayEnd, word)]
      unless errnos.any (·.1 == far.name) do errnos := errnos ++ [(far.name, word)]
      described := described ++ [far.name]
    else
      unless says.isAppOfArity (jointNs ++ `Says.library) 1 do
        fail s!"{here "assumed"} gives {far.name} a description of the author's own, but it is given with --library. Write `.library .{far.contract}`, or give it with --assumed"
      let known ← headOf env (here "assumed") says.appArg!
      unless jointOpen.contains (`known ++ far.contract.toName) do fail s!"{here "assumed"}: the contract of {far.name} is not opened yet for this claim"
      unless known == mkConst (jointNs ++ `Known ++ far.contract.toName) do
        fail s!"{here "assumed"} gives the function at {hexadecimal start} another contract than that of {far.name}, the name that the program file has for it"
    closedFields env s!"the entry of {far.name} in {here "assumed"}" (jointNs ++ `Assumption) `assumed [`jumps, `inner] part
    for (field, wanted) in [(`calls, far.calls), (`inner, far.inner), (`jumps, far.jumps)] do
      let given ← (← listOf env (here "assumed") (part field)).mapM (natOf env (here "assumed"))
      if entries > 1 && field == `calls then
        -- Each entry has some of the calls, no call stands in two, and together they are all (below).
        if given.isEmpty then fail s!"{again}, and one of them names no call"
        for x in given do
          unless wanted.contains x do fail s!"{here "assumed"} gives {far.name} the calls {given.map hexadecimal} in one of its entries. The compared code has {wanted.map hexadecimal}"
          if taken.contains (far.name, x) then fail s!"{again}, and the call at {hexadecimal x} is named twice. Two descriptions of one call could contradict each other"
          taken := taken ++ [(far.name, x)]
        continue
      unless given.length == wanted.length && given.all wanted.contains && wanted.all given.contains do
        fail s!"{here "assumed"} gives {far.name} the {field} {given.map hexadecimal}. The compared code has {wanted.map hexadecimal}"
    -- `keepsAt` and not `keeps`: behind a pointer or a variable (above) the field stays closed. That the code stands in the file, and what it writes, check.py looks at (kept.py).
    let keeps ← sites `keeps
    unless keeps.isEmpty do
      let more := s!"{here "assumed"} says that {far.name} keeps more registers than the calling convention asks (`keeps`)"
      unless far.contract.isEmpty do fail s!"{more}. Nobody has shown that, and the stub itself changes x16 and x17"
      unless jointOpen.contains `assumed.keepsAt do fail s!"{more}. That is not opened yet: this check doesn't support that part of the claim"
      if own then fail s!"{more}. This is supported only for a function with a description (`.described`)"
      unless far.inner.isEmpty && far.jumps.isEmpty do fail s!"{more}, and the compared code jumps to it at {(far.inner ++ far.jumps).map hexadecimal}. This is supported only for a function that is called"
      if let some r := keeps.find? (16 ≤ ·) then fail s!"{more}, and names x{r}. Only x0 to x15 can stand there: x16 and x17 may change on the way of a call, x18 belongs to the platform, and the convention names the others already"
      let results ← (← listOf env s!"the result of {far.name}" (.app (mkConst (jointNs ++ `Says ++ `results)) says)).mapM (natOf env s!"the result of {far.name}")
      if let some r := keeps.find? results.contains then fail s!"{more}, and names x{r}, which holds its result"
      unless keeps.eraseDups.length == keeps.length do fail s!"{more}, and names one twice"
    -- Behind a slot that is filled at the first call the assumption covers the loader's code, too.
    if far.late.isSome then
      let first := s!"The first call of {far.name} runs the loader's own code, for this file is not linked with -z now"
      if own then fail s!"{first}. For an allocator of the program's own this check doesn't support that"
      let room ← natOf env (here "assumed") (part `room)
      unless loaderRoom ≤ room do fail s!"{first}. It may change {loaderRoom} bytes below the stack pointer, and {here "assumed"} gives {far.name} a `room` of {room}. Write at least {loaderRoom}"
      if sameType env (part `outside) (mkConst (jointNs ++ `Outside.quiet)) then
        fail s!"{first}, and that code may make a system call. {here "assumed"} says of {far.name} that it makes none (`outside := .quiet`). Write `.system .none`"
      if let some told := description then
        if sameType env (told `library) (mkConst ``Bool.false) then
          fail s!"{first}, and that code changes the slot, which counts as memory of the library. The description of {far.name} says that it leaves that memory alone. Write `library := true`"
      if let some r := keeps.find? loaderChanges.contains then fail s!"{first}, and that code changes x{r}. {here "assumed"} says that {far.name} keeps it (`keeps`)"
    if own then system := system ++ [far.name] else
      if (← systemCalls env far.name (here "assumed") (part `outside) description far.contract far.late.isSome) && !system.contains far.name then system := system ++ [far.name]
    if let some r := ← (if own then pure none else takesBack env far.name (here "assumed") (part `outside) description) then takers := takers ++ [(far.name, r)]
    -- What a function does with blocks (`.dealing`) is never in the reviewed list, also if the rest of its description is.
    -- Nobody has reviewed what the author says a function lends, so such an entry is never told as the library's reviewed description.
    origins := origins ++ [if description.isSome && (← listOf env (here "assumed") (part `lends)).isEmpty then (some far.name, ((ownDescription says).map (·.1)).getD says, if ((ownDescription says).bind (·.2)).isSome || facts.own.contains far.name || (reviewedOnce.contains far.name /- over ALL entries of the function -/ && far.calls.length + far.inner.length + far.jumps.length != 1) then none else some (part `outside)) else (none, says, none)]
    if own || ("malloc" :: "calloc" :: movingContracts).contains far.contract then givers := givers ++ [(far.name, order.length)]
    unless rooms.any (·.1 == far.name) do rooms := rooms ++ [(far.name, ← natOf env (here "assumed") (part `room))]
    order := order ++ [far.name]
  for far in facts.far do
    if (starts.filter (· == far.start)).length > 1 then
      if let some x := far.calls.find? fun x => !taken.contains (far.name, x) then fail s!"{here "assumed"} has several entries for {far.name}, and none of them names the call at {hexadecimal x}"
    unless rooms.any (·.1 == far.name) do fail s!"{here "assumed"} leaves out {far.name}, which the compared code calls"
  -- The places where the function may leave for good. The claim itself asks that they lie outside the codes, and that each is reached by an example.
  let exits ← listOf env (here "exits") (header `exits)
  unless exits.length == facts.exits.length do
    fail s!"{here "exits"} has {exits.length} exits, and {facts.exits.length} are given with --exit and --trap. Give each one that the statement names, once and in its order: first those of --exit, then those of --trap"
  let exits ← (exits.zip facts.exits).mapM fun (item, given) => do
    let part ← fieldsOf env s!"an entry of {here "exits"}" (jointNs ++ `Exit) [`distance, `said] item
    let start ← natOf env (here "exits") (part `distance)
    unless start == given.start do fail s!"{here "exits"} has an exit at {hexadecimal start}. The program file has {given.name} at {hexadecimal given.start}"
    return (given.name, ← exitRegisters env (here "exits") (part `said))
  -- Which of them are a BRK of the function itself. That a BRK stands there, and that the function arrives at it for exactly the calls for which `value` says so, is proved in Lean (`ExitsOutside`, `exact`).
  let traps ← (← listOf env (here "traps") (header `traps)).mapM (natOf env (here "traps"))
  let wantedTraps := (List.range facts.exits.length).filter fun i => (facts.exits[i]?.map (·.trap)).getD false
  unless traps == wantedTraps do fail s!"{here "traps"} is {traps}. By --trap it must be {wantedTraps}: the numbers in `exits` of the ends that are a brk of the function itself, in their order"
  let darkTraps ← (← listOf env (here "untold") (header `untold)).mapM (natOf env (here "untold"))
  unless darkTraps.all traps.contains do fail s!"{here "untold"} names an end that is not in `traps`"
  unless darkTraps.eraseDups.length == darkTraps.length do fail s!"{here "untold"} names a trap twice"
  unless sameType env (mkApp (mkConst (jointNs ++ `Header.trapsSound)) (arg `H)) (mkConst ``Bool.true) do
    fail s!"{here "traps"}: a trap says nothing about registers (`said := .void`), and it is not supported beside an assumed function that deals with blocks of memory. `Header.sound` in the library is false for this header, so this statement can have no proof"
  -- Variables of the thread. Python compares distance and size with the program file, if the file says anything of them.
  let mut threads : List (Nat × Nat × Bool) := []
  for item in ← listOf env (here "blocks") (header `blocks) do
    let part ← fieldsOf env s!"an entry of {here "blocks"}" (claimNs ++ `Memory ++ `Block) [`place, `size, `align, `parts, `use, `null, `loose] item
    let place ← headOf env (here "blocks") (part `place)
    if place.isAppOfArity (claimNs ++ `Memory ++ `Place.thread) 1 then
      let (distance, align) := (← natOf env (here "blocks") place.appArg!, ← natOf env (here "blocks") (part `align))
      if align != 0 && distance % align != 0 then
        fail s!"the statement says that the block at .thread {distance} begins at a multiple of {align}, and {distance} is no multiple of {align}. The linker gives a variable with that alignment a distance that is a multiple of it. Look at the distance and at `align`"
      threads := threads ++ [(distance, ← natOf env (here "blocks") (part `size), !(← headOf env (here "blocks") (part `use)).isConstOf (claimNs ++ `Memory ++ `Use.read))]
  if !threads.isEmpty then
    unless (← headOf env s!"`steps` in {what}" (arg `steps)).isAppOf ``Option.none do
      fail s!"`steps` in {what} must be `none`: with a variable of the thread (`.thread`) this claim can't say how many instructions the function takes"
    unless (← headOf env (here "vectors") (header `vectors)).isConstOf (jointNs ++ `Vectors.kept) do
      fail s!"{here "vectors"} must be `.kept`: with a variable of the thread (`.thread`) the function can't use vector registers yet, nor take or return a `double` or `float`"
  unless sameType env (mkApp (mkConst (jointNs ++ `Header.threadsSound)) (arg `H)) (mkConst ``Bool.true) do
    fail s!"the header of {what} has a place that is counted from the thread register (`.thread`) where it can't stand. It can stand only directly as the place of a block in `blocks`, with one part that fills the block, not NULL and not `loose`: in no description of an assumed function, in no array, and not behind a pointer. `Header.sound` in the library is false for this header, so this statement can have no proof"
  let threadKept ← boolOf env (here "threadKept") (header `threadKept)
  if threadKept && threads.isEmpty then fail s!"{here "threadKept"} assumes something of the thread register, and the header names no variable of the thread. Leave it out"
  -- A variable of `outer` is no memory of the C library (`AwayFrom`). So the claim assumes of each assumed function that may change that memory that it leaves the variable alone. Without a description that says `library := false` a function counts as one of them.
  -- Those behind a pointer or a variable stand in `pointers`, not in `rooms`; the third part of an entry is `library`.
  let changers := (((rooms.map (·.1)).filter fun who => !errnos.contains (who, "same")) ++ (pointers.filter (·.2.2.1)).map (·.1)).eraseDups
  -- Of these the header names only the place in the program's own table, which is closed after the start: there is nothing that could be left alone.
  for (d, name) in facts.outer do
    unless changers.isEmpty || outerBeside.contains name || facts.outerCode.contains d || through.contains d do
      fail s!"the compared code loads the address of {name}, which the loader finds by its name, and {here "assumed"} has functions that may change the memory of the C library: {", ".intercalate changers}. That they leave {name} alone would be an assumption. This check supports it only for {", ".intercalate outerBeside}, and for a variable through which the address of a function in `assumed` is found"
    -- That stdout stays as it is says nothing of the stream to which it points: fflush changes that one.
    unless changers.isEmpty || through.contains d do
      if let some (_, steps) := fromStart.find? fun (at_, steps) => at_ == d && steps.length ≥ 2 then
        fail s!"{here "blocks"} names {structBehind name (steps.drop 1)}, and {here "assumed"} has functions that may change the memory of the C library: {", ".intercalate changers}. That they leave this struct alone would be an assumption. This check supports it only if the address of a function in `assumed` is found through {name}"
  for (d, name) in pointed do
    unless through.contains d do fail s!"{here "blocks"} names the variable {name} of this file by the distance from the first instruction. This check supports that only for a variable through which the address of a function in `assumed` is found. Name it in `vars`"
  -- Through such a variable the address of an assumed function is found. That it and the structs behind it stay as they are is said of EVERY assumed function, also of one that leaves the C library's memory alone.
  let everyone := (rooms.map (·.1) ++ pointers.map (·.1)).eraseDups
  let pointed := pointed.map fun (d, name) => (name, d, everyone, (fromStart.reverse.filter fun (at_, steps) => at_ == d && !steps.isEmpty).map fun (_, steps) => structBehind name steps)
  let outer := facts.outer.map fun (d, name) => (name, d, fromStart.contains (d, [0]), if facts.outerCode.contains d then [] else if through.contains d then everyone else changers,
    (fromStart.reverse.filter fun (at_, steps) => at_ == d && steps.length ≥ 2).map fun (_, steps) => structBehind name (steps.drop 1))
  -- Each function in `system` has `outside := .system _`, and of exactly these the claim assumes `PagesStay`. joint.py prints it for each of them.
  unless lands.isEmpty || system.isEmpty || exits.isEmpty do
    fail s!"{here "lands"} names places for a jump through a register, {", ".intercalate system} may make system calls, and the header names exits. This check doesn't support all three together yet"
  for (place, goes) in points do
    if pointers.any fun (who, _) => who == s!"the function whose address stands {if place.startsWith "x" then "in" else "at"} {place}" then
      fail s!"{here "assumed"} describes the function whose address stands in {place}, and {here "points"} says that it is the one at {hexadecimal goes} of the program file. Write only one of them"
  let block := mkApp2 (mkConst ``Prod [0, 0]) (mkApp (mkConst ``BitVec) (mkRawNatLit 64)) (mkConst ``Nat)
  let nothing := .lam `x (mkApp (mkConst (jointNs ++ `Header.Seen)) (arg `H)) (.lam `m (mkApp (mkConst (jointNs ++ `Header.Held)) (arg `H)) (list block []) .default) .default
  let movers := (allocators.filterMap fun a => do return (← (a.getObjValAs? String "function").toOption, ← movesBlock a)) ++ (facts.far.filter fun f => movingContracts.contains f.contract).map fun f => (f.name, 0)
  -- An exit beside a function that moves a block. It counts among `givers`, so `listed` must name it (below): without that the statement could not say that the function leaves exactly after NULL. `realloc` and `reallocarray` of the C library stay closed here: no example and no trial of an accepted one yet.
  if let some (mover, _) := movers.head? then
    unless exits.isEmpty || (jointOpen.contains `moves.exits && !facts.far.any fun f => movingContracts.contains f.contract) do fail s!"{mover} moves a block (`.moves`), and the header names exits. This check doesn't support both together yet"
  -- A described function that may end the program is an end without a return, too. So beside realloc and reallocarray of the C library it is as closed as an exit.
  if let some f := facts.far.find? fun f => movingContracts.contains f.contract then
    if let some d := found.find? (·.mayEnd) then fail s!"{f.name} moves a block, and {d.who} may end the program (`mayEnd`). This check doesn't support both together yet"
  -- New blocks. With malloc `free` may take back a block that the function itself has got, so the caller need not hand one over.
  if let some (giver, _) := givers.head? then
    -- Of the C library, given with --library or found behind a variable.
    let library := (facts.far.filter fun f => ("malloc" :: "calloc" :: "free" :: movingContracts).contains f.contract).map (·.name) ++ contracts.map (·.1)
    unless exits.isEmpty do
      unless jointOpen.contains `gives.exits do fail s!"{giver} hands out new blocks, and the header names exits. This check doesn't support both together"
      -- At any load address only beside allocators of the program's own, as in two whole examples. For the C library nobody has tried it.
      if facts.moved then
        unless jointOpen.contains `gives.exits.anywhere do fail s!"{giver} hands out new blocks, and the header names exits. --exit is not supported yet for a program that can be loaded at any address, if a described function gives out or takes back blocks. Build it with -static -no-pie if you can"
        if let some f := library.head? then fail s!"{giver} hands out new blocks, {f} belongs to the C library, and the header names exits. In a program that can be loaded at any address, --exit is not supported yet beside malloc, calloc, realloc, reallocarray or free of the C library. Build it with -static -no-pie if you can"
      let told ← (← listOf env (here "listed") (header `listed)).mapM (natOf env (here "listed"))
      if let some (who, at_) := givers.find? fun (_, at_) => !told.contains at_ then
        fail s!"{who} hands out new blocks, and the header names exits. Then {here "listed"} must name it, too: number {at_}. Without that the statement could only say \"a new block, or the function leaves\", and a function that always leaves would meet it"
    unless jointOpen.contains `gives.listed || (← listOf env (here "listed") (header `listed)).isEmpty do fail s!"{giver} hands out new blocks, and {here "listed"} names calls. This check doesn't support both together yet: leave `listed` out"
    let mine := (givers.map (·.1)).filter fun n => !library.contains n
    unless allocators.isEmpty do
      -- One heap for all: one that hands out a block, one that moves one, and one that takes one back may stand together, and joint.py names them all in the line ONE ALLOCATOR. Two of a kind say nothing of which belongs to what.
      let ofKind := fun (moves : Bool) => (allocators.filter fun a => (movesBlock a).isSome == moves).filterMap fun a => (a.getObjValAs? String "function").toOption
      for (kind, two) in [("hand out a new block (`.gives`)", ofKind false), ("move a block (`.moves`)", ofKind true)] do
        if two.length > 1 then fail s!"in {what}, {" and ".intercalate two} are both allocators of the program's own that {kind}. The claim would assume that they belong together. Only one of each kind is supported"
      if let some f := library.head? then fail s!"in {what}, {" and ".intercalate mine} {if mine.length > 1 then "are allocators" else "is an allocator"} of the program's own, and {f} belongs to the C library. The statement has only one list of blocks, so a block of the one could go back to the other. This check doesn't support both together"
    for (taker, _) in takers do
      unless !allocators.isEmpty || (facts.far.any fun f => f.name == taker && f.contract == "free") || contracts.any fun c => c.1 == taker && c.2.1 == "free" do
        fail s!"in {what}, {giver} hands out blocks and {taker} takes some back. Nobody has said that both belong to the same allocator, and the statement can't show it. This check supports only `free` of the C library beside {giver}"
  -- Functions that deal with blocks by their descriptions. The claim has ONE heap for all. So with a second function that deals with blocks, each one that the author describes must say that it belongs to that heap (`oneHeap`); joint.py prints that nobody has checked it.
  let dealers := found.filterMap fun d => d.deals.map fun (places, _) => (d.who, places)
  let all : List String := dealers.map (·.1) ++ givers.map (·.1) ++ takers.map (·.1)
  if let some (dealer, _) := dealers.head? then
    unless exits.isEmpty do fail s!"{dealer} deals with blocks of memory, and the header names exits. This check doesn't support both together"
    -- The list may tell the calls of other functions. What a dealer answered stands nowhere in it, and `Reply.dealt` stays closed (`closedReply`); joint.py says what that leaves open.
    let told ← (← listOf env (here "listed") (header `listed)).mapM (natOf env (here "listed"))
    if let some at_ := told.find? fun i => dealers.any fun (who, _) => order[i]? == some who then
      fail s!"{order[at_]?.getD dealer} deals with blocks of memory and is named in {here "listed"}: number {at_}. This check doesn't support that yet: leave that number out"
    if let some f := facts.far.find? fun f => movingContracts.contains f.contract then fail s!"in {what}, {dealer} is described with `.dealing`, and {f.name} of the C library moves a block. This check doesn't support both together"
    if let some own := allocators.head? then fail s!"in {what}, {dealer} is described with `.dealing`, and {(own.getObjValAs? String "function").toOption.getD "another function"} with `.allocator`. This check doesn't support both together: describe both with `.dealing`"
    if let a :: b :: _ := takers then fail s!"in {what}, {a.1} and {b.1} both take back the block in a register. Beside a function with `.dealing` only one such function is supported"
    if all.length > 1 then
      for d in found do
        unless d.oneHeap || !all.contains d.who do
          fail s!"in {what}, {", ".intercalate all} deal with blocks of memory. The claim knows only one heap, so a block of one may go back to another. The description of {d.who} must say that it belongs to the same allocator: `oneHeap := true`. This check can't see whether that is true"
  -- TWO FUNCTIONS THAT TAKE BLOCKS BACK, and nothing that hands out or moves one. Each is `free` of the C library or a function that the author describes with `oneHeap`, at least one of them the latter. joint.py prints that nobody has checked it. Without `oneHeap` `handedPlaces` refuses them.
  let twoTake := dealers.isEmpty && givers.isEmpty && movers.isEmpty && allocators.isEmpty && takers.length == 2 && (takers.map (·.1)).eraseDups.length == 2 && (found.any fun d => d.oneHeap) &&
    takers.all fun (taker, _) => facts.far.any fun f => f.name == taker && (f.contract == "free" || found.any fun d => d.who == taker && d.oneHeap)
  if dealers.isEmpty && takers.length == 2 && found.any (fun d => d.oneHeap && all.contains d.who) then
    if let some d := found.find? fun d => all.contains d.who && !d.oneHeap then
      fail s!"in {what}, {" and ".intercalate (takers.map (·.1))} both take blocks back. The claim knows only one heap. The description of {d.who} must say, too, that it belongs to the same allocator: `oneHeap := true`. This check can't see whether that is true"
  if let some d := found.find? fun d => d.oneHeap && (dealers.isEmpty && !twoTake || all.length < 2 || !all.contains d.who) then
    fail s!"the description of {d.who} in {here "assumed"} says `oneHeap := true`. That has a meaning only for a function that hands out or takes back blocks of memory, beside another one that does, and one of them described with `.dealing`, or for two that only take blocks back. Leave it out: this check would say nothing about it"
  let backs := takers ++ (dealers.filter fun d => !d.2.isEmpty).map fun d => (d.1, 0)
  -- Exits beside blocks that the CALLER hands over: only where a function that moves blocks gets them, and nobody takes one back. For all others no page, no example and no trial of an accepted one yet. A function that only takes blocks back can get no others.
  if let some (taker, _) := takers.head? then
    unless exits.isEmpty do
      if givers.isEmpty then fail s!"{taker} takes blocks back that the caller hands over, and the header names exits. This check doesn't support both together yet"
  unless exits.isEmpty || (jointOpen.contains `handed.exits && takers.isEmpty && dealers.isEmpty && !movers.isEmpty) || sameType env (arg `handed) nothing do
    fail s!"`handed` in {what} names blocks that the caller hands over, and the header names exits. This check doesn't support both together yet"
  -- A block of the caller may also go to the function that moves blocks, if no other takes one back.
  let given : HandedFound ← if (!dealers.isEmpty || !givers.isEmpty && takers.length ≤ 1) && sameType env (arg `handed) nothing then pure {} else handedPlaces env new what (arg `H) (header `blocks) (arg `handed) nothing (if !dealers.isEmpty then backs.take 1 else if twoTake then takers.take 1 else if takers.isEmpty then movers else takers)
  unless exits.isEmpty || given.entries.isEmpty && given.buts.isEmpty do
    fail s!"`handed` in {what} names blocks that the caller hands over with `handedFrom` or `handedUnless`, and the header names exits. Beside an exit this check supports only `handedAt`"
  unless lists.isEmpty do
    unless allocators.isEmpty do fail s!"{here "lists"} names a list, and {here "assumed"} an allocator of the program's own. This check doesn't support both together"
    -- `pointsFree` compares the place of the address with the start of a list, not with the fields of its nodes. Nodes that the function may change lie apart from everything else (`ApartAll`, without `meet`), so no limit on a field can hang on that number. Nodes that it only reads could lie over it.
    unless points.isEmpty || lists.all (·.nodes.all (·.written)) && (← listOf env (here "meet") (header `meet)).isEmpty do
      fail s!"{here "lists"} names a list, and `points` is not empty. This check supports both together only if the function may change the nodes (`use := .update`) and `meet` is empty"
    for field in [`structs, `coded, `vars] do
      unless (← listOf env (here (toString field)) (header field)).isEmpty do fail s!"{here "lists"} names a list, and `{field}` is not empty. This check doesn't support both together"
    if let some (dealer, _) := dealers.head? then fail s!"{here "lists"} names a list, and {dealer} deals with blocks of memory (`.dealing`). This check doesn't support both together"
    if let some (giver, _) := givers.head? then fail s!"{here "lists"} names a list, and {giver} hands out new blocks. This check doesn't support both together"
  if given.entries.any fun e => (e.getObjValAs? String "kind").toOption == some "node" then
    let kinds ← given.entries.mapM fun e => match e.getObjValAs? String "kind" with
      | .ok kind => pure kind
      | .error _ => fail s!"judge.lean has no kind for an entry of `handed` in {what}"
    unless (kinds.filter (· == "node")).length == 1 && kinds.all (fun k => k == "node" || k == "at") do fail s!"`handed` in {what} names a node of a list and something else. This check supports only one node, and beside it only blocks named by one pointer (`.at_`)"
    unless takers.all fun (taker, _) => (facts.far.any fun f => f.name == taker && f.contract == "free") || (contracts.any fun c => c.1 == taker && c.2.1 == "free") || (takers.length == 1 && pointers.any (·.1 == taker) && !contracts.any (·.1 == taker)) do
      fail s!"`handed` in {what} names a node of a list. This check supports that only with `free` of the C library, or with one described function behind a pointer, as the function that takes it back"
  -- 5. Without a description there is no model to choose, so a choice could only blur the statement.
  let anyChoice := !sameType env (arg `Choice) (mkConst ``Unit)
  if anyChoice && (pointers.isEmpty && described.isEmpty || !jointOpen.contains `choice) then fail s!"in {what}, the models of the assumed functions must be chosen from `Unit`: contracts of the library have only one"
  let origin := reviewedOnes env new (arg `Choice) (arg `models) origins
  let common := sharedOnes env (arg `Choice) (arg `models) origins shared
  found := found.map fun d => { d with shared := (common.find? (·.1 == d.position)).map (·.2) }
  let all := found
  found := ← found.mapM fun d => do
    let some (_, reviewed, chosen, follows, format) := origin.find? (·.1 == d.position) | return d
    let read ← format.mapM (formatOf env d.who)
    return { d with reviewed, chosen, follows := follows.filterMap fun i => (all.find? (·.position == i)).map (·.label), format := read.map (·.1), saved := read.bind (·.2) }
  closedReply env new what (names.zip args) (arg `H) (found.any (·.lends.isSome))
  if structs.any (!·.buffers.isEmpty) && !(given.places.isEmpty && given.entries.isEmpty && givers.isEmpty && takers.isEmpty && allocators.isEmpty && dealers.isEmpty) then
    fail s!"{here "structs"} has buffers behind the fields (`buffers`), and the statement speaks of blocks of the heap, too. Both together are not opened yet: this check doesn't support that part of the claim"
  let inHeader ← if allocators.isEmpty then pure [] else do
    let blocks ← (← listOf env (here "blocks") (header `blocks)).mapM fun item => do
      let part ← fieldsOf env s!"an entry of {here "blocks"}" (claimNs ++ `Memory.Block) [`place, `size, `align, `parts, `use, `null, `loose] item
      let size ← natOf env (here "blocks") (part `size)
      return s!"{size} byte{if size == 1 then "" else "s"} at {← whereText env (here "blocks") (part `place)}"
    let arrays ← arrays.mapM fun item => do
      let part ← fieldsOf env s!"an entry of {here "arrays"}" (claimNs ++ `Memory.ArrayArg) [`size, `place, `length, `use] item
      let size ← natOf env (here "arrays") (part `size)
      return s!"elements of {size} byte{if size == 1 then "" else "s"} at {← whereText env (here "arrays") (part `place)}, {← lengthText env (here "arrays") (part `length)}"
    let coded ← (← listOf env (here "coded") (header `coded)).mapM fun item => do
      let part ← fieldsOf env s!"an entry of {here "coded"}" (jointNs ++ `CodedArg) [`place, `long] item
      return s!"the bytes at {← whereText env (here "coded") (part `place)} whose number is read out of themselves (`coded`)"
    pure (blocks ++ arrays ++ coded ++ structs.map fun t => s!"structs of {t.size} bytes from {t.start} on, {t.count}, and the texts behind their fields if the statement names some")
  let listed ← (← listOf env (here "listed") (header `listed)).mapM (natOf env (here "listed"))
  let vectors ← headOf env (here "vectors") (header `vectors)
  let some (.str _ vectors) := vectors.getAppFn.constName? | fail s!"the kernel can't compute {here "vectors"}"
  let steps ← headOf env s!"`steps` in {what}" (arg `steps)
  if !exits.isEmpty && !steps.isAppOf ``Option.none then fail s!"`steps` in {what} must be `none`: with exits this claim can't say how many instructions the function takes"
  for d in found do
    if let some (at_, _) := d.lends then
      unless listed.contains at_ do fail s!"{d.who} lends memory (`lends`), and {here "listed"} does not name it: number {at_}. Without that the statement can't say what the function does with what it finds there"
  for n in order.eraseDups do
    let its := (order.zip (List.range order.length)).filterMap fun (m, i) => if m == n then some (listed.contains i) else none
    if its.contains true && its.contains false then fail s!"{here "listed"} names only some of the entries for {n}. Name all of them or none: the answer says for each function whether the statement tells its calls"
  let unlisted := ((order.zip (List.range order.length)).filterMap fun (n, i) => if listed.contains i then none else some n).eraseDups
  let errno ← boolOf env (here "errno") (header `errno)
  let begins ← (← listOf env (here "blocks") (header `blocks)).mapM fun item => do
    let part ← fieldsOf env s!"an entry of {here "blocks"}" (claimNs ++ `Memory.Block) [`place, `size, `align, `parts, `use, `null, `loose] item
    return (s!"the block at {← whereText env (here "blocks") (part `place)}", ← natOf env (here "blocks") (part `align))
  let rows ← (← listOf env (here "arrays") (header `arrays)).mapM fun item => do
    let part ← fieldsOf env s!"an entry of {here "arrays"}" (claimNs ++ `Memory.ArrayArg) [`size, `place, `length, `use] item
    return (s!"the array at {← whereText env (here "arrays") (part `place)}", ← natOf env (here "arrays") (part `size))
  let whole ← (← listOf env (here "arrays") (header `arrays)).mapM fun item => do
    let part ← fieldsOf env s!"an entry of {here "arrays"}" (claimNs ++ `Memory.ArrayArg) [`size, `place, `length, `use] item
    let some (count, limit) := wholeRegisters env {} (part `length) | fail s!"{here "arrays"} has an array with a length of a kind that judge.lean does not know"
    return (s!"the array at {← whereText env (here "arrays") (part `place)}", count, limit)
  let counts := whole.filterMap fun (name, count, _) => if count.isEmpty then none else some (name, count)
  let limits := whole.filterMap fun (name, _, limit) => if limit.isEmpty then none else some (name, limit)
  let codes ← (← listOf env (here "coded") (header `coded)).mapM fun item => do
    let part ← fieldsOf env s!"an entry of {here "coded"}" (jointNs ++ `CodedArg) [`place, `long] item
    return (← whereText env (here "coded") (part `place), part `long)
  let anything ← (← listOf env (here "blocks") (header `blocks)).filterMapM fun item => do
    let part ← fieldsOf env s!"an entry of {here "blocks"}" (claimNs ++ `Memory.Block) [`place, `size, `align, `parts, `use, `null, `loose] item
    let (use, at_) := (← headOf env (here "blocks") (part `use), s!"the {← natOf env (here "blocks") (part `size)} bytes at {← whereText env (here "blocks") (part `place)}")
    if use.isConstOf (claimNs ++ `Memory.Use.scratch) then return some s!"all of {at_}"
    if use.isConstOf (claimNs ++ `Memory.Use.read) || !(← boolOf env (here "blocks") (part `loose)) then return none
    return some s!"those of {at_} that no field names"
  let scratch ← (← listOf env (here "arrays") (header `arrays)).filterMapM fun item => do
    let part ← fieldsOf env s!"an entry of {here "arrays"}" (claimNs ++ `Memory.ArrayArg) [`size, `place, `length, `use] item
    unless (← headOf env (here "arrays") (part `use)).isConstOf (claimNs ++ `Memory.Use.scratch) do return none
    return some s!"all elements of the array at {← whereText env (here "arrays") (part `place)}"
  let cases ← (← listOf env s!"`anyOf` in {what}" (arg `anyOf)).mapM fun item => do
    let what := s!"`anyOf` in {what}"
    let (slice, valid) ← pairOf env what item
    let (r, rest) ← pairOf env what slice
    let (low, bits) ← pairOf env what rest
    let (r, low, bits) := (← natOf env what r, ← natOf env what low, ← natOf env what bits)
    return (if low == 0 && bits == 64 then s!"x{r}" else if low == 0 then s!"the low {bits} bits of x{r}" else s!"bits {low} to {low + bits - 1} of x{r}", ← rangesOf env what valid)
  let shifts ← (← listOf env s!"`shifts` in {what}" (arg `shifts)).mapM fun item => do
    let what := s!"`shifts` in {what}"
    let (root, rest) ← pairOf env what item
    let (more, multiple) ← pairOf env what rest
    return (← rootText env what root, ← natOf env what more, ← natOf env what multiple)
  let void := (← headOf env (here "answer") (header `answer)).isConstOf (claimNs ++ `Memory.Answer.void)
  let free18 ← boolOf env (here "free18") (header `free18)
  let tells ← toldBits env (here "answer") (header `answer)
  let begins := begins ++ rows ++ structs.map fun t => (s!"the array of structs at {t.start}", t.align)
  return ({ outer, pointed, reached, loads, stores, begins, counts, limits, codes, anything := anything ++ scratch, cases, tells, shifts, void, free18, errno, errnoOf := errnos, system, written, vectors, oneAnswer := oneAnswer env new (arg `value), counted := steps.isAppOf ``Option.some, rooms, unlisted, pointers, described := found, anyChoice, structs, lists, exits, darkTraps, threads, threadKept, never, points, lands, handed := given.places, buts := given.buts, entries := given.entries, shown := given.shown, takes := if takers.isEmpty && !(given.places.isEmpty && given.entries.isEmpty) then movers.head? else takers.head?, alsoTakes := if twoTake then takers.drop 1 else [], gives := givers, allocators, named := inHeader, untold, moved, contracts, holders },
    fun n => if [`H, `Choice, `models, `allowed, `stack, `maxStack, `handed, `load, `value].contains n then arg n else header n)

abbrev GuardedCalleeSpec := Name × Option (Name × String × Bool × List Name)

/-- For tests: what `guardedShape` (and callee checking) says about unproved proposition definitions `names`. `check` never calls this. -/
unsafe def guardedForms (dir : System.FilePath) (mods : List Name) (code : Name) (slot : Nat) (expectedSigns : Bool)
    (constants : List Bytes) (callees : List GuardedCalleeSpec) (names : List String)
    (readsOwn : Bool := true) (extraCodes : List Name := []) : IO Json := do
  let (_, env, new, _) ← load dir mods fun m i => s!"{m} imports {i}, which is not of the library and not in the list"
  let calleeCodes := callees.map (·.1)
  let allCodes := code :: calleeCodes ++ extraCodes
  let mut out := #[]
  for asked in names do
    let n := asked.toName
    let some ci := new[n]? | fail s!"{n} is missing"
    let said ← try
        for (cCode, spec) in callees do
          if let some (cStmt, cKind, cSigns, cReaches) := spec then
            let some ce := new[cStmt]?.bind (·.value?) | fail s!"{cStmt} is missing, or it has no value"
            if cKind == "own" || cKind == "indirect" then
              _ ← guardedShape env new cCode slot [] cReaches cSigns ce cStmt allCodes (cKind == "own")
            else if cKind == "none" then
              _ ← behindAnywhere env new cCode 0 0 [] ce cStmt calleeCodes
            else
              fail s!"unknown callee guard kind: {cKind}"
        let some e := ci.value? | fail s!"{n} has no value"
        let s ← guardedShape env new code slot constants calleeCodes expectedSigns e n allCodes readsOwn
        pure s!"accepted: signs={s}"
      catch e => pure s!"refused: {e}"
    out := out.push (Json.mkObj [("name", toJson asked), ("said", toJson said)])
  return .arr out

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
            _ ← conditionsHold env new (withNames library env) code n example'.toName one false false {} exampleBase
          pure s!"accepted: {head}"
        else
          sameCode env n address words widths true
          pure "accepted"
      catch e => pure s!"refused: {e}"
    out := out.push (Json.mkObj [("name", toJson asked), ("said", toJson said)])
  return .arr out

/-- For tests: what `sameCode` says about the codes `names`, which need no proof. `NAME:COUNT`: compared with the first COUNT of these words. `check` never calls this. -/
unsafe def codeForms (dir : System.FilePath) (mods : List Name) (address : Nat) (words widths : List Nat) (names : List String) : IO Json := do
  let (_, env, new, _) ← load dir mods fun m i => s!"{m} imports {i}, which is not of the library and not in the list"
  let mut out := #[]
  for asked in names do
    let [n, count] := asked.splitOn ":" | fail s!"a code is NAME:COUNT, not {asked}"
    unless new.contains n.toName do fail s!"{n} is missing"
    let said ← try
        sameCode env n.toName address (words.take count.toNat!) (widths.take count.toNat!)
        pure "accepted"
      catch e => pure s!"refused: {e}"
    out := out.push (Json.mkObj [("name", toJson asked), ("said", toJson said)])
  return .arr out

/-- For a form that is read before there is a proof: the fields of the certificate that are a closed computation. If one is false, no proof can exist. What is compared stands in the type of the field in the library; nothing of it is built here. -/
def headerFits (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (stmt : Expr) (what : Name) : IO Unit := do
  let args := (behindUser env new stmt).getAppArgs
  for (field, why) in [(`sound, "`Header.sound` of the header with this `maxStack` is false. Ask Lean for its parts, one by one: they stand in CertiFFI/Card/Entry/CallSafety/JointClaim.lean, `Header.sound`"),
      (`byArguments, "`byArguments` of the certificate is false. In a file that is loaded at any address the header must name all numbers and pointers by the arguments x0 to x7, and a pointer in `points` must stand nowhere else in it"),
      (`dataAligned, "`dataAligned` of the certificate is false. An array that may stand at any address (`.anywhere`) can't stand beside constants, variables, structs, lists or the stack guard")] do
    let unread := s!"this check can't read the field {field} of {certifiedJoint}"
    let some ci := env.find? (certifiedJoint ++ field) | fail unread
    let mut type := ci.type
    for a in args do
      let .forallE _ _ body _ := type.consumeMData | fail unread
      type := body.instantiate1 a
    let .forallE _ _ body _ := type.consumeMData | fail unread
    let (``Eq, #[_, asked, yes]) := body.consumeMData.getAppFnArgs | fail unread
    unless yes == mkConst ``Bool.true && !asked.hasLooseBVars do fail unread
    if sameType env asked yes then continue
    if sameType env asked (mkConst ``Bool.false) then fail s!"no proof of {what} can exist: {why}"
    fail s!"the kernel can't compute the field {field} of {certifiedJoint} for the header in {what}"

/-- For tests: what `jointShape` says about the propositions `names`, proved or not. `check` never calls this. -/
unsafe def jointForms (dir : System.FilePath) (mods : List Name) (code : Name) (callees : List Name) (facts : JointFacts) (constants : List Bytes) (variables : List VariableOf)
    (names : List String) : IO Json := do
  let (library, env, new, _) ← load dir mods fun m i => s!"{m} imports {i}, which is not of the library and not in the list"
  let full := withNames library env
  .arr <$> names.toArray.mapM fun asked => do
    let n := asked.toName
    let said ← try
        let some e := new[n]?.bind (·.value?) | fail s!"{n} is missing, or it has no value"
        codesOK env new (code :: callees) e n
        let (found, part) ← jointShape env new code constants variables facts callees e n
        if facts.formOnly then headerFits env new e n
        let behind := found.pointers.map fun (n, r, l, s) => s!"({n}, {r}, {l}, {s.calls}, {s.inner}, {s.jumps})"
        let told := (found.described.filter fun d => !d.memory.isEmpty || d.float).map fun d =>
          let of (use : String) := (d.memory.filter (·.1 == use)).map (·.2)
          let more (word use : String) := if (of use).isEmpty then "" else s!", {word} {of use}"
          s!"({d.label} reads {of "read"}{more "changes" "update"}{more "fills" "fill"}, double {d.float}{if d.keeps.isEmpty then "" else s!", keeps {d.keeps}"})"
        let choice ← if found.anyChoice then choiceText env new full (part `Choice) else pure ""
        pure <| s!"accepted: vectors {found.vectors}, one answer {found.oneAnswer}, counted {found.counted}, rooms {found.rooms}, not listed {found.unlisted}, variables that may change {found.written}" ++
          (if behind.isEmpty then "" else s!", pointers {behind}") ++ (if behind.isEmpty && !found.anyChoice then "" else s!", any choice {found.anyChoice}") ++ (if found.anyChoice then s!" of {choice}, the same for all of them {(found.described.filter (!·.chosen)).map (·.label)}" else "") ++ (if told.isEmpty then "" else s!", descriptions {told}") ++ String.join ((found.described.filter (!·.vars.isEmpty)).map fun d => s!", {d.label} variables {d.vars}") ++
         (if found.never then ", never comes back" else "") ++ (let known := found.described.filter (·.reviewed); if known.isEmpty then "" else s!", reviewed {known.map (·.label)}") ++ (let known := found.described.filterMap (·.format); if known.isEmpty then "" else s!", format {known}") ++ (let known := found.described.filterMap (·.saved); if known.isEmpty then "" else s!", saved registers {known}") ++ (let users := found.described.filter (!·.follows.isEmpty); if users.isEmpty then "" else s!", uses the answers of others {users.map fun d => (d.label, d.follows)}") ++ (if found.system.isEmpty then "" else s!", system calls {found.system}") ++ (let ends := found.described.filter (·.mayEnd); if ends.isEmpty then "" else s!", may end the program {ends.map (·.label)}") ++ (if found.exits.isEmpty then "" else s!", exits {found.exits}") ++ (if found.errno then s!", errno {found.errnoOf}" else "") ++
          String.join (found.described.filterMap fun d => d.deals.map fun (places, align, at_) => s!", {d.who} at position {at_} deals with blocks: takes {places}, new ones at multiples of {align}") ++
          String.join (found.described.filterMap fun d => d.lends.map fun (at_, pieces) => s!", {d.who} at position {at_} lends {pieces}") ++
          (if found.points.isEmpty then "" else s!", points {found.points}") ++ (if found.loads.isEmpty then "" else s!", loads at any address {found.loads}") ++ (if found.stores.isEmpty then "" else s!", stores at any address {found.stores}") ++ (if found.lands.isEmpty then "" else s!", lands {found.lands}") ++ (if found.contracts.isEmpty then "" else s!", contracts {found.contracts.map fun c => (c.1, c.2.1)}") ++ (if found.holders.isEmpty then "" else s!", described behind a variable {found.holders}") ++ (let its := found.counts.filter (!·.2.isEmpty); if its.isEmpty then "" else s!", counted with 64 bits {its}") ++ (if found.limits.isEmpty then "" else s!", limit with 64 bits {found.limits}") ++ (if found.codes.isEmpty then "" else s!", rule for the end of the bytes at {found.codes.map (·.1)}") ++ (if found.anything.isEmpty then "" else s!", may hold anything {found.anything}") ++
          (if found.cases.isEmpty then "" else s!", not told which {found.cases}") ++ (if found.tells.isEmpty then "" else s!", part of a register {found.tells}") ++ (if found.shifts.isEmpty then "" else s!", never aligned {found.shifts}") ++ (if found.untold.isEmpty then "" else s!", length chosen by the caller {found.untold}") ++ (if found.moved.isEmpty then "" else s!", begins behind a pointer {found.moved}") ++ (if found.outer.isEmpty then "" else s!", variables of other files {found.outer}") ++ (if found.pointed.isEmpty then "" else s!", variables of this file {found.pointed}") ++ (if found.handed.isEmpty then "" else s!", handed {found.handed}{if found.buts.isEmpty then "" else s!", unless {found.buts}"}, taken by {found.takes}{if found.alsoTakes.isEmpty then "" else s!", and by {found.alsoTakes}"}") ++ (if found.lists.isEmpty then "" else s!", lists {(toJson found.lists).compress}") ++ (if found.entries.isEmpty then "" else s!", handed from {(toJson found.entries).compress}, examples for {found.shown.map (·.1)}, taken by {found.takes}{if found.alsoTakes.isEmpty then "" else s!", and by {found.alsoTakes}"}") ++ (if found.gives.isEmpty then "" else s!", new blocks from {found.gives}") ++ (if found.allocators.isEmpty then "" else s!", own allocator {(toJson found.allocators).compress}, beside it {found.named}, taken by {found.takes}{if found.alsoTakes.isEmpty then "" else s!", and by {found.alsoTakes}"}")
      catch e => pure s!"refused: {e}"
    return Json.mkObj [("name", toJson asked), ("said", toJson said)]

/-! ### Linked memory

`Memory.ShapeCertified` describes memory with links by numbers alone (`ShapeDesc`). The kernel computes every number here and check.py writes the
words. Nothing is guessed: a form that is not known here is refused. The author's condition `allowed` is printed as it stands and never judged. -/

/-- The certificate for linked memory: the only statement about linked memory that `check` takes. -/
def shapeCertified : Name := claimNs ++ `Memory.ShapeCertified

/-- What may stand in no other statement: `Shaped` alone is true for every function if nobody can meet its condition. -/
def shapeNames : List Name := [`Memory.Shaped, `Memory.ShapeSatisfiable, `Memory.ShapeCertified].map (claimNs ++ ·)

/-- Does the author's condition use `sizeOf`, itself or through definitions of the author? It counts the numbers that stand in the memory, too, not only how much memory there is.
Proofs are not looked into: they can't change what the condition says. -/
def usesSizeOf (new : Std.HashMap Name ConstantInfo) (e : Expr) : Bool := Id.run do
  let mut todo := e.getUsedConstants.toList
  let mut seen : NameSet := {}
  while true do
    let n :: more := todo | return false
    todo := more
    if seen.contains n then continue
    seen := seen.insert n
    if n == ``SizeOf.sizeOf then return true
    if let some (.defnInfo d) := new[n]? then todo := d.value.getUsedConstants.toList ++ todo
  return false

/-- Does an argument `allowed` of a claim of the library use `sizeOf`, in one of `parts`? `parts`: what is printed and what it reaches, so that a statement behind a name counts, too. -/
def conditionUsesSizeOf (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (parts : Array (Name × Expr)) : Bool :=
  parts.any fun (_, e) => (e.find? fun x => match x.getAppFn with
    | .const c _ => !new.contains c && (((params env c).idxOf? `allowed).bind (x.getAppArgs[·]?)).any (usesSizeOf new)
    | _ => false).isSome

def rangesJson (env : Kernel.Environment) (what : String) (e : Expr) : IO Json := do
  return toJson ((← rangesOf env what e).map fun (a, b) => [a, b])

/-- Fields of data. -/
def shapeParts (env : Kernel.Environment) (what : String) (e : Expr) : IO Json := do
  let parts ← (← listOf env s!"the data of {what}" e).mapM fun p => do
    let of ← fieldsOf env s!"a field of {what}" (claimNs ++ `Memory.Part) [`offset, `size, `count, `valid] p
    return Json.mkObj [("at", toJson (← natOf env what (of `offset))), ("size", toJson (← natOf env what (of `size))),
      ("count", toJson (← natOf env what (of `count))), ("valid", ← rangesJson env what (of `valid))]
  return toJson parts

/-- Where a pointer leads: the kind of node, the byte in it, and how many of its low bits are data. -/
def shapeTarget (env : Kernel.Environment) (what : String) (of : Name → Expr) : IO (List (String × Json)) := do
  return [("target", toJson (← natOf env what (of `target))), ("anchor", toJson (← natOf env what (of `anchor))), ("tag", toJson (← natOf env what (of `tagBits)))]

def shapeLinks (env : Kernel.Environment) (what : String) (e : Expr) : IO Json := do
  let links ← (← listOf env s!"the links of {what}" e).mapM fun l => do
    let of ← fieldsOf env s!"a link of {what}" (claimNs ++ `Memory.LinkSpec) [`offset, `target, `anchor, `tagBits] l
    return Json.mkObj (("at", toJson (← natOf env what (of `offset))) :: (← shapeTarget env what of))
  return toJson links

/-- The records at the end of a node, if its kind has some. -/
def shapeTail (env : Kernel.Environment) (what : String) (e : Expr) : IO Json := do
  let e ← headOf env s!"the records of {what}" e
  if e.isAppOf ``Option.none then return .null
  unless e.isAppOfArity ``Option.some 2 do fail s!"the kernel can't compute the records of {what}"
  let what := s!"the records of {what}"
  let of ← fieldsOf env what (claimNs ++ `Memory.TailSpec) [`offset, `elemSize, `elemAlign, `len, `parts, `links] e.appArg!
  let len ← headOf env what (of `len)
  let form (n : Name) := claimNs ++ `Memory.TailLen ++ n
  let count ← if len.isConstOf (form `any) then pure Json.null else do
    unless len.isAppOfArity (form `inField) 3 do fail s!"{what} have a length of a kind that judge.lean does not know"
    let args := len.getAppArgs
    pure (Json.mkObj [("at", toJson (← natOf env what args[0]!)), ("size", toJson (← natOf env what args[1]!)), ("valid", ← rangesJson env what args[2]!)])
  return .mkObj [("at", toJson (← natOf env what (of `offset))), ("size", toJson (← natOf env what (of `elemSize))), ("align", toJson (← natOf env what (of `elemAlign))),
    ("count", count), ("fields", ← shapeParts env what (of `parts)), ("links", ← shapeLinks env what (of `links))]

/-- One of the pointers of the description, as `doubtfulPointers` names it. -/
def shapePointer (env : Kernel.Environment) (what : String) (e : Expr) : IO Json := do
  let of ← fieldsOf env what (claimNs ++ `Memory.PointerUse) [`site, `target, `anchor, `tagBits] e
  let site ← headOf env what (of `site)
  let form (n : Name) := claimNs ++ `Memory.PointerSite ++ n
  let at_ ← if site.isAppOfArity (form `first) 1 then pure [("first", toJson (← natOf env what site.appArg!))] else do
    let some name := [`fixed, `record].find? fun n => site.isAppOfArity (form n) 2 | fail s!"{what} names a pointer in a form that judge.lean does not know"
    pure [(name.toString, toJson [← natOf env what site.appFn!.appArg!, ← natOf env what site.appArg!])]
  return .mkObj (at_ ++ (← shapeTarget env what of))

/-- With linked memory the statement `stmt` of `what` must be `Memory.ShapeCertified` about `code`, without called functions and without memory that the
function writes. Gives back the numbers of the description. The proof of the certificate has shown that the header is sound and that `anyOf`, `shifts` and
`twoWays` are complete, so they are only read here. -/
def shapeFacts (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (code : Name) (stmt : Expr) (what : Name) : IO Json := do
  let claim := behindUser env new stmt
  let names := params env shapeCertified
  let args := claim.getAppArgs
  unless claim.getAppFn.isConstOf shapeCertified && !new.contains shapeCertified && args.size == names.size do
    fail s!"{what} speaks of linked memory, so its statement must be {shapeCertified} with all its arguments. `Shaped` alone can be true and say nothing: nobody has shown that a call can meet its condition"
  unless names == #[`f, `reaches, `blocks, `D, `inputs, `free18, `kept, `answer, `node, `results, `anyOf, `shifts, `twoWays, `allowed, `steps, `value] do
    fail s!"judge.lean does not know this form of {shapeCertified}: it has the parameters {names}"
  let arg (n : Name) : Expr := ((names.idxOf? n).bind (args[·]?)).getD (mkConst ``False)
  unless (arg `f).consumeMData == mkConst code do fail s!"the claim in {what} must be about {code} itself, written as that name"
  if claim.hasFVar || claim.hasLooseBVars then fail s!"the statement of {what} describes linked memory with a variable. Write numbers"
  unless (← listOf env s!"`reaches` in {what}" (arg `reaches)).isEmpty do
    fail s!"This statement has linked memory, and its function calls others. `check` can't judge the two together yet."
  for item in ← listOf env s!"`blocks` in {what}" (arg `blocks) do
    let (use, text) ← describedBlock env s!"`blocks` in {what}" item
    unless use == "read" do
      fail s!"This statement has linked memory and also memory that the function writes ({text}). `check` can't judge the two together yet."
  let D ← fieldsOf env s!"the description of the memory in {what}" (claimNs ++ `Memory.ShapeDesc) [`kinds, `firsts] (arg `D)
  let kinds ← (← listOf env "the kinds of nodes" (D `kinds)).mapIdxM fun i k => do
    let what := s!"kind {i}"
    let of ← fieldsOf env what (claimNs ++ `Memory.NodeKind) [`size, `align, `parts, `links, `tail] k
    return Json.mkObj [("size", toJson (← natOf env what (of `size))), ("align", toJson (← natOf env what (of `align))), ("fields", ← shapeParts env what (of `parts)),
      ("links", ← shapeLinks env what (of `links)), ("tail", ← shapeTail env what (of `tail))]
  let firsts ← (← listOf env "the first pointers" (D `firsts)).mapM fun p => do
    let what := "a first pointer"
    let of ← fieldsOf env what (claimNs ++ `Memory.FirstPtr) [`place, `target, `anchor, `tagBits] p
    return Json.mkObj (("place", toJson (← placeText env what (of `place))) :: (← shapeTarget env what of))
  let pairs ← (← listOf env s!"`twoWays` in {what}" (arg `twoWays)).mapM fun p => do
    let what := s!"`twoWays` in {what}"
    let (a, b) ← pairOf env what p
    return [← shapePointer env what a, ← shapePointer env what b]
  let cases ← (← listOf env s!"`anyOf` in {what}" (arg `anyOf)).mapM fun item => do
    let what := s!"`anyOf` in {what}"
    let (slice, valid) ← pairOf env what item
    let (r, rest) ← pairOf env what slice
    let (low, bits) ← pairOf env what rest
    return Json.mkObj [("register", toJson (← natOf env what r)), ("low", toJson (← natOf env what low)), ("bits", toJson (← natOf env what bits)), ("valid", ← rangesJson env what valid)]
  let shifts ← (← listOf env s!"`shifts` in {what}" (arg `shifts)).mapM fun item => do
    let what := s!"`shifts` in {what}"
    let (root, rest) ← pairOf env what item
    let (more, multiple) ← pairOf env what rest
    return Json.mkObj [("place", toJson (← rootText env what root)), ("more", toJson (← natOf env what more)), ("multiple", toJson (← natOf env what multiple))]
  let node ← headOf env s!"`node` in {what}" (arg `node)
  let node ← if node.isAppOf ``Option.none then pure Json.null else do
    unless node.isAppOfArity ``Option.some 2 do fail s!"the kernel can't compute `node` in {what}"
    let (r, rest) ← pairOf env "`node`" node.appArg!
    let (kind, anchor) ← pairOf env "`node`" rest
    pure (Json.mkObj [("register", toJson (← natOf env "`node`" r)), ("target", toJson (← natOf env "`node`" kind)), ("anchor", toJson (← natOf env "`node`" anchor))])
  return .mkObj [("kinds", toJson kinds), ("firsts", toJson firsts), ("two_ways", toJson pairs), ("cases", toJson cases), ("shifts", toJson shifts), ("node", node), ("size_of", toJson (usesSizeOf new (arg `allowed)))]

/-- A definition of the user, as it is printed. -/
def definitionText (new : Std.HashMap Name ConstantInfo) (full : Environment) (n : Name) : IO String := do
  let some ci := new[n]? | fail s!"{n} is missing"
  let type ← shown full ci.type (what := n.toString)
  match ci with
    | .defnInfo d => return s!"def {n} : {type} :=\n  {← shown full d.value (beside := true) (what := n.toString)}"
    | .inductInfo _ => return s!"inductive or structure {n} : {type}"
    | .ctorInfo _ => return s!"constructor {n} : {type}"
    | .thmInfo _ => return s!"theorem {n} : {type}"
    | _ => return s!"other constant {n} : {type}"

/-- The answer for a statement with the joint claim. `codes`: the function and all that it reaches, each compared. `found`, `part`: what `jointShape` has read. `runs`: its example. -/
def judgeJoint (library full : Environment) (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (functions : List (String × Nat)) (codes : List Name)
    (found : JointFound) (part : Name → Expr) (result runs : TheoremVal) (axioms : Array Name) : IO Json := do
  let ofCode := codes.foldl (fun acc c => acc ++ reached new (mkConst c)) #[]
  let defs ← ((reached new result.type).filter (!ofCode.contains ·)).mapM (definitionText new full)
  -- What is printed and what it reaches, for signs and numbers with a meaning of the author's own. The example keeps registers and memory in a class of the library: there they are data.
  let parts (n : Name) (type : Expr) : Array (Name × Expr) := (reached new type).foldl (init := #[(n, type)]) fun acc m =>
    if ofCode.contains m then acc else match new[m]? with
      | some (.defnInfo d) => acc ++ #[(m, d.type), (m, d.value)]
      | some ci => acc.push (m, ci.type)
      | none => acc
  let meanings := ownMeanings library env (parts result.name result.type)
  let meanings := meanings ++ (ownMeanings library env (parts runs.name runs.type) [`CertiFFI.Card.Rules.Release.Export.SynCore.Input]).filter (!meanings.contains ·)
  let leaves ← mayLeaveOut env new full {} (behindUser env new result.type) (some part)
  let places (entries : List (Name × Nat)) : IO Json :=
    toJson <$> entries.mapM fun (c, i) => do
      let some (who, _) := (codes.idxOf? c).bind (functions[·]?) | fail s!"{c} is no compared code"
      return Json.mkObj [("function", toJson who), ("instruction", toJson i)]
  return .mkObj [("claim", toJson certifiedJoint.toString), ("may_leave_out", leaves), ("statement", toJson (← shown full result.type)), ("example", toJson (← shown full runs.type)),
    ("example_name", toJson runs.name.toString), ("shown_by", toJson "certified"), ("definitions", toJson defs), ("meanings", toJson meanings), ("size_of", toJson (conditionUsesSizeOf env new (parts result.name result.type))), ("axioms", toJson (axioms.map toString)),
    ("compared", toJson (functions.map fun (n, a) => Json.mkObj [("function", toJson n), ("address", toJson a)])), ("replayed", toJson new.size), ("variables", toJson found.written),
    ("joint", .mkObj [("outer", toJson (found.outer.map fun (name, d, described, beside, structs) => Json.mkObj [("name", toJson name), ("distance", toJson d), ("described", toJson described), ("beside", toJson beside), ("behind", toJson structs)])), ("reached", toJson (found.reached.map fun (who, name, table, place) => Json.mkObj [("function", toJson who), ("name", toJson name), ("table", toJson table), ("place", toJson place)])), ("pointed", toJson (found.pointed.map fun (name, d, beside, structs) => Json.mkObj [("name", toJson name), ("distance", toJson d), ("beside", toJson beside), ("behind", toJson structs)])), ("errno", toJson found.errno), ("errnoOf", toJson found.errnoOf), ("system", toJson found.system), ("vectors", toJson found.vectors), ("one_answer", toJson found.oneAnswer), ("counted", toJson found.counted), ("unlisted", toJson found.unlisted), ("loads", ← places found.loads), ("stores", ← places found.stores), ("begins", toJson found.begins), ("counts", toJson (found.counts.map fun (a, rs) => Json.arr #[toJson a, toJson rs])), ("limits", toJson (found.limits.map fun (a, rs) => Json.arr #[toJson a, toJson rs])), ("codes", toJson (← found.codes.mapM fun (a, long) => return Json.arr #[toJson a, toJson (← shown full long)])), ("anything", toJson found.anything), ("cases", toJson (found.cases.map fun (a, rs) => Json.arr #[toJson a, toJson (rs.map fun (x : Nat × Nat) => [x.1, x.2])])), ("tells", toJson (found.tells.map fun (r, its) => Json.arr #[toJson r, toJson (its.map fun (x : Nat × Nat) => [x.1, x.2])])), ("shifts", toJson (found.shifts.map fun (a, more, n) => Json.arr #[toJson a, toJson more, toJson n])), ("choice", toJson (← choiceText env new full (part `Choice))), ("void", toJson found.void), ("free18", toJson found.free18),
      ("stack", toJson (← shown full (part `stack))), ("max_stack", toJson (← shown full (part `maxStack))), ("any_choice", toJson found.anyChoice), ("described", toJson (← found.described.mapM fun d => return Json.mkObj [
      ("shared", ← match d.shared with
        | none => pure Json.null
        | some (file, says, model) => pure <| Json.mkObj [("file", toJson file), ("says", toJson (toString says)), ("model", toJson (toString model)),
          ("adds", toJson (← d.adds.mapM fun (field, e) => return [field, ← shown full e]))]),
      ("function", toJson d.who), ("calls", toJson d.calls), ("memory", toJson (d.memory.map fun (use, text) => [use, text])), ("deals", (d.deals.map fun (places, align, _) => Json.mkObj [("takes", toJson places), ("align", toJson align)]).getD .null), ("lends", toJson (((d.lends.map (·.2)).getD []).map fun (place, size, align) => Json.mkObj [("place", toJson place), ("size", toJson size), ("align", toJson align)])), ("variables", toJson d.vars), ("double", toJson d.float), ("library", toJson d.library), ("reviewed", toJson d.reviewed), ("chosen", toJson d.chosen), ("follows", toJson d.follows), ("format", toJson d.format), ("saved", toJson d.saved), ("keeps", toJson d.keeps), ("may_end", toJson d.mayEnd)])), ("structs", toJson found.structs), ("lists", toJson found.lists), ("lands", toJson found.lands), ("handed", if !found.entries.isEmpty then toJson found.entries else toJson (found.handed.map fun (p, n) => Json.mkObj [("place", toJson p), ("size", toJson n), ("but", toJson (found.buts.filterMap fun (x : String × String × Nat) => if x.1 == p then some x.2 else none))])),
      ("allocators", toJson found.allocators), ("named", toJson found.named), ("contracts", toJson (found.contracts.map fun (who, contract, holder, at_) => Json.mkObj [("function", toJson who), ("contract", toJson contract), ("variable", toJson holder), ("theorem", toJson (gaveName who at_))])), ("holders", toJson (found.holders.map fun (who, holder) => Json.mkObj [("function", toJson who), ("variable", toJson holder)])), ("untold", toJson (found.untold.map fun (use, what) => [use, what])), ("moved", toJson (found.moved.map fun (what, p, n) => [what, p, n])), ("gives", toJson (found.gives.map (·.1))), ("takes", toJson (found.takes.map fun (n, r) => Json.mkObj [("function", toJson n), ("argument", toJson r)])), ("also_takes", toJson (found.alsoTakes.map fun (n, r) => Json.mkObj [("function", toJson n), ("argument", toJson r)])),
      ("points", toJson (found.points.map fun (n, d) => Json.mkObj [("place", toJson n), ("goes", toJson d)])), ("never", toJson found.never), ("dark_traps", toJson found.darkTraps), ("threads", toJson (found.threads.map fun (d, z, w) => Json.arr #[toJson d, toJson z, toJson w])), ("thread_kept", toJson found.threadKept), ("exits", toJson (found.exits.map fun (n, rs) => Json.mkObj [("function", toJson n), ("registers", toJson (rs.map fun (x : Nat × Nat) => [x.1, x.2]))])), ("pointers", toJson (found.pointers.map fun (n, r, l, s) => Json.mkObj [("function", toJson n), ("room", toJson r), ("library", toJson l),
        ("calls", toJson s.calls), ("inner", toJson s.inner), ("jumps", toJson s.jumps)])),
      ("rooms", toJson (found.rooms.map fun (n, r) => Json.mkObj [("function", toJson n), ("room", toJson r)]))])]

unsafe def judge (name : String) (dir : System.FilePath) (address : Nat) (words widths : List Nat)
    (callees : List Callee) (library' : List Assumption := []) (followed : List Followed := []) (moved : Bool := false) (constants : List Bytes := []) (described : List Described := []) (alone : List (String × String × System.FilePath) := []) (further : List (String × List String) := [])
    (guard : Option Nat := none) (guardReads : List String := []) (calleeReaches : List (String × List String) := []) (variables : List VariableOf := []) (joint : Option JointFacts := none) (inParts : Bool := false) (shared : List (String × System.FilePath) := []) : IO Json := do
  let ns := `OpenDoor ++ Name.mkSimple name
  let more (n : Name) := (further.filter fun (f, _) => `OpenDoor ++ Name.mkSimple f == n).flatMap fun (_, parts) => parts.map (n ++ Name.mkSimple ·)
  let four (n : Name) := [n, n ++ `Paths, n ++ `Memory] ++ more n ++ [n ++ `Proof, n ++ `Example]
  let others := callees.map fun c => `OpenDoor ++ Name.mkSimple c.1
  let two (n : Name) := [n, n ++ `Paths]
  -- Memory.lean is written by the command `memory` and need not be there.
  let mods := (((callees.zip others).flatMap fun (c, o) => if c.2.2.2.2 then four o else two o) ++ four ns).filter fun n =>
    n.getString! != "Memory" || alone.any fun (f, part, _) => part == "Memory" && `OpenDoor ++ Name.mkSimple f ++ `Memory == n
  let mods := (described.flatMap fun (n, _) => [`OpenDoor ++ Name.mkSimple n ++ `Memory, `OpenDoor ++ Name.mkSimple n ++ `Model]) ++ mods
  let mods := shared.map (fun (x, _) => sharedNs ++ .mkSimple x) ++ mods
  let refusal := fun (m i : Name) =>
    if !described.isEmpty then s!"{m} imports {i}. Allowed are the library, {ns}, its Paths, Memory, Proof and further files, and Memory and Model of each function given with --assumed" else
    if callees.isEmpty then s!"{m} imports {i}. Allowed are the library, {ns}, and its Paths, Memory, Proof and further files" else
      s!"{m} imports {i}. Allowed are the library, {ns}, its Paths, Memory, Proof, Example and further files, and the same of each callee given"
  let (library, env, new, stated) ← load dir mods refusal alone inParts
  let common ← sharedIn dir env new shared
  let code := ns ++ `code
  if joint.isNone then
    for (used, claim) in [(guard.isSome || !guardReads.isEmpty || !calleeReaches.isEmpty, `CertifiedGuarded), (!variables.isEmpty, `CertifiedVars)] do
      if used && !claimsOpen.contains claim then fail "this check does not support that claim yet"
  unless callees.isEmpty || joint.isSome do        -- `jointShape` takes exactly one claim, so nothing has to be sorted for it.
    if let some n := (unsorted env)[0]? then
      fail s!"judge.lean does not know {n}, a proposition of the library about a code f: sort it into withCallees or notWithCallees"
  sameCode env code address words widths moved
  for (c, other) in callees.zip others do
    sameCode env (other ++ `code) c.2.1 c.2.2.1 c.2.2.2.1 moved
  let compared := code :: others.map (· ++ `code)
  let theoremAt (n : Name) : IO TheoremVal := do
    let some (.thmInfo v) := (if new.contains n then env.find? n else none) | fail s!"{n} is missing, or it is not a theorem"
    return v
  let mut full := withNames library env
  -- `runs` must have no condition (also behind a definition of the user, and also `¬ P`), and must use `result`.
  let checkOne (n : Name) : IO (TheoremVal × TheoremVal × Array Name × NameSet) := do
    let result ← theoremAt (n ++ `result)
    everySlot env new n result.type
    -- The joint claim holds an example itself (`returns`), so a theorem that only repeats it will do.
    let runs ← theoremAt (n ++ (if joint.isSome && !new.contains (n ++ `Example.runs) && new.contains (n ++ `Example.can_hold) then `Example.can_hold else `Example.runs))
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
  -- The joint claim says everything about the function in one statement, also about the called codes. So it has its own way, and no other way takes it.
  if let some facts := joint then
    unless facts.moved == moved do fail "joint: and anywhere must agree"
    if stated.contains ns then fail s!"{ns} stores a position. That is not supported yet with the joint claim"
    let result ← theoremAt (ns ++ `result)
    if (reaches env shapeNames.contains result.type).1.isSome then fail "This statement has linked memory, and the check has the joint claim. `check` can't judge the two together yet."
    if facts.formOnly then noGap env new result.type result.name
    codesOK env new compared result.type result.name
    let (found, part) ← jointShape env new code constants variables facts (others.map (· ++ `code)) result.type result.name common
    if facts.formOnly then
      headerFits env new result.type result.name
      -- Nobody has asked for the axioms here, so the proof may be missing. The example, and the theorems that new blocks and dealing functions need, aren't looked at either.
      everySlot env new ns result.type
      let answer ← judgeJoint library full env new ((name, address) :: callees.map fun c => (c.1, c.2.1)) compared found part result result #[]
      return (((answer.setObjVal! "claim" (toJson s!"{certifiedJoint}, FORM ONLY")).setObjVal! "form_only" (toJson true)).setObjVal! "axioms" .null).setObjVal! "example" .null
    let (_, runs, axioms, known) ← checkOne ns
    -- `known`: constants whose axioms `checkOne` has checked. The examples below need only what is new in them.
    let lending := found.described.any (·.lends.isSome)
    let known ← gaveNew env new full ns part found.gives ((found.allocators.filter fun a => (a.getObjValAs? Bool "may_end").toOption == some true).filterMap fun a => (a.getObjValAs? String "function").toOption)
      ((found.allocators.filterMap fun a => (movesBlock a).bind fun _ => (a.getObjValAs? String "function").toOption) ++ (facts.far.filter fun f => movingContracts.contains f.contract).map (·.name)) (facts.far.any (·.late.isSome)) lending known
    let known ← dealtNew env new full ns part found.described lending known
    let known ← lentNew env new full ns part found.described known
    handedShown env new full ns part found.shown known
    return ← judgeJoint library full env new ((name, address) :: callees.map fun c => (c.1, c.2.1)) compared found part result runs axioms
  let codesOK := codesOK env new compared
  -- Each callee is checked as a function of its own first.
  let mut calleeStatements : Array (Name × Expr × Name × Bool) := #[]
  let mut calleeHolds : Array (String × String × Array String) := #[]
  let mut owns : Array (Name × LocalContext × Array (Expr × Bool)) := #[]
  let mut positions : Array TheoremVal := #[]
  let codes := others.map (· ++ `code)
  let directGuarders := if guard.isSome && guardReads.isEmpty then [name] else guardReads
  let reachesOf (fn : String) : List String := (calleeReaches.find? (·.1 == fn)).map (·.2) |>.getD []
  let wordsOf (fn : String) : List Nat := (callees.find? (·.1 == fn)).map (·.2.2.1) |>.getD []
  for (c, other) in callees.zip others do
    unless c.2.2.2.2 do continue
    let (r, _, _, known) ← checkOne other
    if moved && stated.contains other then
      fail s!"{other} stores a position. That is not supported yet for a file that is loaded at any address"
    if !constants.isEmpty then
      let (pre, _) ← premises env new r.type
      unless pre.isEmpty do fail s!"the statement of {r.name} has premises. A callee given with --callee must be proved without them; give it with --assumed"
    let cReaches := reachesOf c.1
    let cReadsOwn := directGuarders.contains c.1
    let cNeedsGuard := moved && guard.isSome && (cReadsOwn || cReaches.any directGuarders.contains)
    let cExpectedSigns := c.2.2.1.any signingWords.contains || cReaches.any fun f =>
      (wordsOf f).any signingWords.contains
    let (head, calleeTarget, cSigned) ← if cNeedsGuard then do
        let some slot := guard | fail "missing stack guard slot"
        let cReachesCodes := cReaches.map fun f => `OpenDoor ++ Name.mkSimple f ++ `code
        let s ← guardedShape env new (other ++ `code) slot [] cReachesCodes cExpectedSigns r.type r.name compared cReadsOwn
        pure (certifiedGuarded, r.type, s)
      else if moved then do
        let (h, t) ← behindAnywhere env new (other ++ `code) c.2.1 c.2.2.1.length [] r.type r.name codes
        pure (h, t, cExpectedSigns || signedClaims.contains h)
      else if !constants.isEmpty && (behindUser env new r.type).getAppFn.constName? == some certifiedWith then do
        constantsShape env new (other ++ `code) constants r.type r.name (compared := compared) (exact := false)
        pure (certifiedWith, r.type, cExpectedSigns)
      else do
        let (assumed, _, head) ← shape r.type (other ++ `code) r.name
        unless assumed.isEmpty do fail s!"the statement of {r.name} has premises. A callee given with --callee must be proved without them; give it with --assumed"
        pure (head, r.type, cExpectedSigns || signedClaims.contains head)
    if head != certifiedWith then
      codesOK r.type r.name
      if head != certifiedGuarded then
        noConstants env r.type r.name
    -- Only the refusals count here. A result of the callee in x2 to x30 gives no line: those lines speak of the statement of the function itself.
    let _ ← registersNamed env new full compared r.type r.name
    let (lctx, own) ← ownAssumptions env new r.type r.name
    if moved && !own.isEmpty then
      fail s!"{r.name} assumes what some code does. That is not supported yet for a file that is loaded at any address"
    owns := owns.push (r.name, lctx, own)
    calleeHolds := calleeHolds.push (← if moved then
        conditionsHold env new printing (other ++ `code) r.name (other ++ `Example.can_hold) calleeTarget false false known exampleBase
      else
        holds other r.type (!own.isEmpty) false known)
    if let some p ← position other r.type then positions := positions.push p
    calleeStatements := calleeStatements.push (r.name, r.type, head, cSigned)
  let result ← theoremAt (ns ++ `result)
  everySlot env new ns result.type
  let linked := (reaches env shapeNames.contains result.type).1.isSome
  if linked then
    for (there, flag) in [(!callees.isEmpty, "--callee or --assumed"), (!library'.isEmpty, "--library"), (!described.isEmpty, "--assumed"), (guard.isSome, "a stack guard"),
        (!variables.isEmpty, "variables of the file"), (!constants.isEmpty, "constants of the file"), (moved, "a file that is loaded at any address")] do
      if there then fail s!"This statement has linked memory, and the check has {flag}. `check` can't judge the two together yet."
  let shape' ← if linked then shapeFacts env new code result.type result.name else pure .null
  if let (some n, _) := reaches env (jointNs.isPrefixOf ·) result.type then fail s!"the statement of {result.name} uses the joint claim ({n}). Give --joint"
  if callees.all (·.2.2.2.2) then
    let _ ← theoremAt (ns ++ `Example.runs)
  if moved && stated.contains ns then fail s!"{ns} stores a position. That is not supported yet for a file that is loaded at any address"
  let outerReadsOwn := directGuarders.contains name
  let hasSigning := words.any signingWords.contains || callees.any fun c =>
    c.2.2.1.any signingWords.contains
  let signs ← guard.mapM fun slot => guardedShape env new code slot constants codes hasSigning result.type result.name compared outerReadsOwn
  let behind ← if moved && guard.isNone then some <$> behindAnywhere env new code address words.length constants result.type result.name codes codes else pure none
  if let some p ← position ns result.type then positions := positions.push p
  -- One claim for both comes with `CertifiedJoint`. Until then nothing may pass that only one of the two shapes has read.
  if guard.isSome && !variables.isEmpty then fail "a stack guard and variables of the file together have no claim yet"
  let mayChange ← if variables.isEmpty then pure [] else variablesShape env new code constants variables result.type result.name
  if !variables.isEmpty || guard.isSome then pure () else if constants.isEmpty && described.isEmpty then noConstants env result.type result.name else if !moved then constantsShape env new code constants result.type result.name described compared (others.map (· ++ `code)) true
  -- An assumed library function never goes unnoticed. `CertifiedWith` itself uses `EndedLibrary`; its arguments were read above.
  if library'.isEmpty && constants.isEmpty && described.isEmpty && variables.isEmpty && guard.isNone then
    if let (some n, _) := reaches env (fun n => n == libraryEnd || libraryNs.isPrefixOf n) result.type then
      fail s!"the statement of {result.name} uses names from Claim.Library ({n}). If it assumes something about memcpy, memset or memcmp, give each one, for example: --library memcpy. If the function calls none of them, write the statement without these names"
  unless result.type.getUsedConstants.contains code || !library'.isEmpty || !constants.isEmpty || !described.isEmpty || guard.isSome do fail s!"the statement of {result.name} does not mention {code}"
  codesOK result.type result.name
  let registers ← registersNamed env new full compared result.type result.name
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
  if !(constants.isEmpty && variables.isEmpty) && owns.any (!·.2.2.isEmpty) then fail s!"a statement assumes what some code does. That is not supported together with --constant or --variable"
  if !described.isEmpty && assumes then fail s!"{result.name} assumes what some code does beside its list of assumed functions. Only what stands in that list can be assumed"
  if moved && assumes then fail s!"{result.name} assumes what some code does. That is not supported yet for a file that is loaded at any address"
  let (shownBy, wanted, left) ← match behind with
    | some (_, example') => conditionsHold env new printing code result.name (ns ++ `Example.can_hold) example' false false known exampleBase
    | none => holds ns result.type assumes (!assumed.isEmpty) known
  -- Everything of the user that the statement uses, or that of a callee: both are printed. All that `code` consists of was compared above.
  let ofCode := reached new (mkConst code)
  let ofCode := others.foldl (fun acc o => acc ++ reached new (mkConst (o ++ `code))) ofCode
  let printedCallees := calleeStatements.map fun (n, type, _, _) => (n, type)
  let used := printedCallees.foldl (fun acc (_, type) => acc ++ (reached new type).filter (!acc.contains ·)) (reached new result.type)
  let defs ← (used.filter (!ofCode.contains ·)).mapM fun n => do
    definitionText new full n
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
  -- NAME.Selection is no meaning of the author's: `memory` writes it, and `everySlot` demands the statement for every slot.
  let meanings := ownMeanings library env (withReached printed) [ns ++ `Selection]
  let meanings := meanings ++ inExample.filter (!meanings.contains ·)
  -- The claim text of the library that the statement applies to `code` itself, if it is one.
  let target := if callees.isEmpty then result.type.consumeMData else body
  let (slots, target) := behindSlot new ns target
  let claim := if guard.isSome then certifiedGuarded.toString else if let some (head, _) := behind then head.toString else if !variables.isEmpty then certifiedVars.toString else if !constants.isEmpty || !described.isEmpty then certifiedWith.toString else match target.getAppFn with
    | .const n _ => if claimNs.isPrefixOf n && !new.contains n && target.getAppArgs.contains (mkConst code) then n.toString else ""
    | _ => ""
  -- Its conditions that can leave out inputs, each opened, for the line behind the verdict. For a form of its own there is another line.
  let (lctx, applied) := match behind, target.getAppArgs.back? with
    | some _, some (.lam n t b bi) => (({} : LocalContext).mkLocalDecl ⟨`base⟩ n t bi, (b.instantiate1 (.fvar ⟨`base⟩)).consumeMData)
    | _, _ => (slots, behindUser env new target)
  let leaves ← if applied.getAppFn.constName?.any (·.toString == claim) then mayLeaveOut env new full lctx applied else pure (.mkObj [])
  let shownCallees ← (calleeStatements.zip calleeHolds).mapM fun ((n, ty, head, cSigns), by', _, left) => do
    return Json.mkObj [("theorem", toJson n.toString), ("claim", toJson head.toString), ("signs", toJson cSigns), ("statement", toJson (← shown full ty)), ("shown_by", toJson by'), ("left_out", toJson left)]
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
      ("model", toJson s!"def {model} : {← shown full d.type} :=\n  {← shown full d.value (beside := true)}")]
  let functions := (name, address, true) :: callees.map fun c => (c.1, c.2.1, c.2.2.2.2)
  return .mkObj <| [("guard", signs.elim .null fun s => Json.mkObj [("signs", toJson s)]), ("claim", toJson claim), ("may_leave_out", leaves), ("registers", registers), ("statement", toJson (← shown full result.type)), ("example", toJson (← shown full shownEx.type)),
    ("example_name", toJson shownEx.name.toString), ("assumed", toJson shownAssumed), ("own", toJson shownOwn), ("can_hold", toJson (shownBy == "can_hold")), ("shown_by", toJson shownBy), ("wanted", toJson wanted), ("left_out", toJson left), ("library", toJson shownLibrary), ("described", toJson shownDescribed),
    ("machine", toJson (← part.machine.mapM (shown full · part.lctx))),
    ("callees", toJson shownCallees), ("positions", toJson shownPositions),
    ("compared", toJson (functions.map fun (n, a, p) => Json.mkObj [("function", toJson n), ("address", toJson a),
      ("proved", toJson p)])),
    ("definitions", toJson defs), ("meanings", toJson meanings), ("size_of", toJson (conditionUsesSizeOf env new (withReached printed))), ("axioms", toJson (axioms.map toString)), ("replayed", toJson new.size), ("variables", toJson mayChange)] ++ (if linked then [("shape", shape')] else [])

/-- `variable:NAME:ADDRESS:SIZE:rw`, or `ro` at the end where the program can't write -/
def variableOf (s : String) : IO VariableOf := do
  let ["variable", n, at', size, mode] := s.splitOn ":" | fail s!"a variable is variable:NAME:ADDRESS:SIZE:rw, not {s}"
  let (some a, some b) := (at'.toNat?, size.toNat?) | fail s!"not numbers: {s}"
  unless mode == "rw" || mode == "ro" do fail s!"not rw or ro: {s}"
  return (n, a, b, mode == "rw")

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
unsafe def constantsOnly (dir : System.FilePath) (mods : List Name) (code stmt : Name) (constants : List Bytes) (variables : List VariableOf := []) : IO Json := do
  let (_, env, new, _) ← load dir mods fun m i => s!"{m} imports {i}, which is not of the library and not in the list"
  unless new.contains stmt do fail s!"{stmt} is missing"
  unless variables.isEmpty do return .mkObj [("variables", toJson (← variablesShape env new code constants variables (mkConst stmt) stmt))]
  if constants.isEmpty then noConstants env (mkConst stmt) stmt else constantsShape env new code constants (mkConst stmt) stmt
  return .mkObj [("constants", toJson constants.length)]

/-- The question of `shapeFacts` alone, for tests: `stmt` is a proposition, proved or not. "none" if it doesn't speak of linked memory. `check` never calls this. -/
unsafe def shapeOnly (dir : System.FilePath) (mods : List Name) (code stmt : Name) : IO Json := do
  let (library, env, new, _) ← load dir mods fun m i => s!"{m} imports {i}, which is not of the library and not in the list"
  let some (.defnInfo d) := new[stmt]? | fail s!"{stmt} is missing, or it is not a definition"
  if (reaches env shapeNames.contains d.value).1.isNone then return .mkObj [("shape", "none")]
  let registers ← registersNamed env new (withNames library env) [code] d.value stmt
  return .mkObj [("shape", ← shapeFacts env new code d.value stmt), ("results", (registers.getObjVal? "results").toOption.getD .null)]

/-- The question of `everySlot` alone, for tests: the theorems `N.result` of the namespaces, each with "" or the refusal. `check` never calls this. -/
unsafe def everySlotOnly (dir : System.FilePath) (mods names : List Name) : IO Json := do
  let (_, env, new, _) ← load dir mods fun m i => s!"{m} imports {i}, which is not of the library and not in the list"
  return .mkObj (← names.mapM fun n => do
    let some r := new[n ++ `result]? | fail s!"{n}.result is missing"
    let said ← try everySlot env new n r.type; pure "" catch e => pure (toString e)
    return (toString n, toJson said))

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
    | ["--left-out", dir, mods, n] =>
      IO.println (← leftOutOnly dir ((mods.splitOn ",").map (·.toName)) n.toName).compress
      return 0
    | "--registers" :: dir :: mods :: names =>
      IO.println (← registersOnly dir ((mods.splitOn ",").map (·.toName)) (names.map (·.toName))).compress
      return 0
    | "--every-slot" :: dir :: mods :: names =>
      IO.println (← everySlotOnly dir ((mods.splitOn ",").map (·.toName)) (names.map (·.toName))).compress
      return 0
    | ["--shape", dir, mods, code, stmt] =>
      IO.println (← shapeOnly dir ((mods.splitOn ",").map (·.toName)) code.toName stmt.toName).compress
      return 0
    | "--constants" :: dir :: mods :: code :: stmt :: constants =>
      let (variables, constants) := constants.partition (·.startsWith "variable:")
      IO.println (← constantsOnly dir ((mods.splitOn ",").map (·.toName)) code.toName stmt.toName (← constants.mapM bytesOf) (← variables.mapM variableOf)).compress
      return 0
    | "--joint-forms" :: dir :: mods :: code :: callees :: facts :: rest =>
      let facts ← match Json.parse (facts.drop 6).toString >>= fromJson? with
        | .ok (f : JointFacts) => pure f
        | .error why => fail s!"joint: can't be read: {why}"
      let (constArgs, rest) := rest.partition (·.startsWith "constant:")
      let (varArgs, names) := rest.partition (·.startsWith "variable:")
      IO.println (← jointForms dir ((mods.splitOn ",").map (·.toName)) code.toName (((callees.splitOn ",").filter (· != "")).map (·.toName)) facts (← constArgs.mapM bytesOf) (← varArgs.mapM variableOf) names).compress
      return 0
    | "--guarded" :: dir :: mods :: slotStr :: signsStr :: code :: rest =>
      let some slot := slotStr.toNat? | fail s!"slot is not a number: {slotStr}"
      let expectedSigns ← if signsStr == "true" then pure true else if signsStr == "false" then pure false else fail s!"signs must be true or false: {signsStr}"
      let (indirectArgs, rest) := rest.partition (· == "indirect")
      let (constArgs, rest) := rest.partition (·.startsWith "constant:")
      let (extraArgs, rest) := rest.partition (·.startsWith "allcode:")
      let (calleeArgs, names) := rest.partition (·.startsWith "callee:")
      let constants ← constArgs.mapM bytesOf
      let extraCodes := extraArgs.map fun s => (s.drop 8).toString.toName
      let callees ← calleeArgs.mapM fun s => match s.splitOn ":" with
        | [_, c] => pure (c.toName, none)
        | [_, c, stmt, kind, sgn, rcs] => do
          let cs ← if sgn == "true" then pure true else if sgn == "false" then pure false else fail s!"callee signs must be true or false: {sgn}"
          let rc := ((rcs.splitOn ",").filter (· != "")).map (·.toName)
          pure (c.toName, some (stmt.toName, kind, cs, rc))
        | _ => fail s!"a callee is callee:CODE or callee:CODE:STMT:KIND:SIGNS:REACHES, not {s}"
      IO.println (← guardedForms dir ((mods.splitOn ",").map (·.toName)) code.toName slot expectedSigns constants callees names indirectArgs.isEmpty extraCodes).compress
      return 0
    | "--code" :: dir :: mods :: address :: words :: widths :: names =>
      let list (s : String) := (s.splitOn ",").map (·.toNat!)
      IO.println (← codeForms dir ((mods.splitOn ",").map (·.toName)) address.toNat! (list words) (list widths) names).compress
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
      let (inParts, more) := more.partition (· == "in-parts")
      let (alone, more) := more.partition (·.startsWith "--alone:")
      let alone ← alone.mapM fun a => match a.splitOn ":" with
        | _ :: fn :: part :: file => return (fn, part, (":".intercalate file : System.FilePath))
        | _ => fail "a description is --alone:NAME:FILE:PLACE"
      let (common, more) := more.partition (·.startsWith "--shared:")
      let shared ← common.mapM fun a => match a.splitOn ":" with
        | _ :: x :: file => do
          unless !x.isEmpty && x.all (fun c => c.isAlphanum || c == '_') do fail s!"{x} is no name for a shared file: letters, digits and _ only"
          return (x, (":".intercalate file : System.FilePath))
        | _ => fail "a shared file is --shared:NAME:PLACE"
      let (files, more) := more.partition (·.startsWith "files:")
      let further ← files.mapM furtherOf
      let (jointArgs, more) := more.partition (·.startsWith "joint:")
      let joint ← match jointArgs with
        | [] => pure none
        | [j] => match Json.parse (j.drop 6).toString >>= fromJson? with
          | .ok (facts : JointFacts) => pure (some facts)
          | .error why => fail s!"joint: can't be read: {why}"
        | _ => fail "joint: is given twice"
      if joint.isNone && !shared.isEmpty then fail "--shared: is only for the joint claim"
      if joint.isSome then
        if let some other := more.find? fun a => ["guard", "library:", "described:", "callee-reaches:"].any (a.startsWith ·) then fail s!"joint: together with {other} is not supported"
      let (guardArgs, more) := more.partition (·.startsWith "guard:")
      let guardSlot ← match guardArgs with
        | [] => pure none
        | [g] => do
          let some n := (g.drop 6).toNat? | fail "guard: needs an address"
          pure (some n)
        | _ => fail "guard: is given twice"
      if guardSlot.isSome && anywhere.isEmpty then fail "guard: is only for a file that is loaded at any address"
      let (guardReadsArgs, more) := more.partition (·.startsWith "guard-reads:")
      let guardReads ← match guardReadsArgs with
        | [] => pure []
        | [g] => do
          let rs := ((g.drop 12).toString.splitOn ",").filter (· != "")
          if rs.isEmpty then fail "guard-reads: needs at least one function name"
          pure rs
        | _ => fail "guard-reads: is given twice"
      if !guardReads.isEmpty && guardSlot.isNone then fail "guard-reads: requires guard:"
      let (calleeReachesArgs, more) := more.partition (·.startsWith "callee-reaches:")
      if !calleeReachesArgs.isEmpty && guardSlot.isNone then fail "callee-reaches: requires guard:"
      let calleeReaches ← calleeReachesArgs.mapM fun s => match s.splitOn ":" with
        | [_, fn, rs] => pure (fn, (rs.splitOn ",").filter (· != ""))
        | _ => fail s!"callee-reaches must be callee-reaches:NAME:CALLEE,..., not {s}"
      let (constants, more) := more.partition (·.startsWith "constant:")
      let (variables, more) := more.partition (·.startsWith "variable:")
      unless joint.isSome || variables.isEmpty || !more.any (fun a => !a.startsWith "--alone:") && anywhere.isEmpty do
        fail "variable: together with callees, described:, library: or anywhere is not supported"
      let variables ← variables.mapM variableOf
      let (described, more) := more.partition (·.startsWith "described:")
      let (assumptions, more) := more.partition (·.startsWith "library:")
      unless described.isEmpty || more.isEmpty && assumptions.isEmpty && anywhere.isEmpty && constants.isEmpty do
        fail "described: together with callees, library:, constant: or anywhere is not supported"
      let described ← described.mapM describedOf
      for (n, _) in described do
        if (described.filter (·.1 == n)).length > 1 then fail s!"{n} is given twice as an assumed function"
      unless joint.isSome || constants.isEmpty || assumptions.isEmpty && (anywhere.isEmpty || more.isEmpty) do
        fail "constant: together with library:, or with callees and anywhere, is not supported"
      let constants ← constants.mapM bytesOf
      unless anywhere.isEmpty || assumptions.isEmpty do fail "anywhere together with library: is not supported"
      let assumptions ← assumptions.mapM fun c => match c.splitOn ":" with
        | [_, c, a, s] => pure (c, a.toNat!, list s)
        | _ => fail s!"an assumed library function is library:CONTRACT:ADDRESS:SITE,..., not {c}"
      unless assumptions.isEmpty || more.isEmpty do fail "library: and callees together are not supported"
      let callees : List Callee ← more.mapM fun c => match c.splitOn ":" with
        | [n, a, w, x, "proved"] => pure (n, a.toNat!, list w, list x, true)
        | [n, a, w, x, "code"] => do
          -- The joint claim is proved about this code, too. It brings its listing and Paths and no theorem of its own.
          unless joint.isSome do fail s!"{n} brings no proof. Only the joint claim covers a called function without a theorem of its own"
          pure (n, a.toNat!, list w, list x, false)
        | [n, a, w, x, "assumed", _, _, _] => do
          if joint.isSome then fail s!"joint: together with an assumed callee ({n}) is not supported"
          pure (n, a.toNat!, list w, list x, false)
        | _ => fail s!"a callee is NAME:ADDRESS:WORD,...:WIDTH,...:proved, :code or :assumed:CALLEE,...:REGISTER,...:data or no-data, not {c}"
      unless joint.isSome || constants.isEmpty || callees.all (·.2.2.2.2) do
        fail "constant: together with an assumed callee is not supported"
      unless joint.isSome || anywhere.isEmpty || callees.all (·.2.2.2.2) do fail "anywhere together with assumed callees is not supported"
      let full := name :: (callees.filter (·.2.2.2.2)).map (·.1)
      for (f, _) in further do
        unless full.contains f && (further.filter (·.1 == f)).length == 1 do fail s!"files: names {f}, which has no proof here, or names it twice"
      let some followed := (more.map (·.splitOn ":")).filterMapM fun
          | [n, _, _, _, "assumed", r, w, d] => do
            guard (d == "data" || d == "no-data")
            let writes ← ((w.splitOn ",").filter (· != "")).mapM String.toNat?
            return some (n, (r.splitOn ",").filter (· != ""), writes, d == "data")
          | _ => some none
        | fail "what an assumed callee reaches and writes can't be read"
      let calleeNames := callees.map (·.1)
      let allNames := name :: calleeNames
      for g in guardReads do
        unless allNames.contains g do fail s!"guard-reads: names {g}, which is not {name} or a callee"
      let mut seenReaches : List String := []
      for (fn, rs) in calleeReaches do
        unless calleeNames.contains fn do fail s!"callee-reaches: names {fn}, which is not a callee"
        if seenReaches.contains fn then fail s!"callee-reaches: is given twice for {fn}"
        for r in rs do
          unless calleeNames.contains r && r != fn do fail s!"callee-reaches: for {fn} names {r}, which is not another callee"
        seenReaches := fn :: seenReaches
      if guardSlot.isSome && !callees.isEmpty then
        if guardReads.isEmpty then fail "guard-reads: is required when guard: is used with callees"
        for c in callees do
          unless seenReaches.contains c.1 do fail s!"callee-reaches: is missing for {c.1}"
      IO.println (← judge name dir address.toNat! (list words) (list widths) callees assumptions followed (!anywhere.isEmpty) constants described alone further guardSlot guardReads calleeReaches variables joint (!inParts.isEmpty) shared).compress
      return 0
    | _ => fail "usage: NAME DIR ADDRESS WORD,... WIDTH,... [CALLEE:ADDRESS:WORD,...:WIDTH,...:KIND ...]"
  catch e =>
    IO.println (Json.mkObj [("failed", toJson e.toString)]).compress
    return 1

end OpenDoor.Judge

unsafe def main := OpenDoor.Judge.main
