/- SPDX-License-Identifier: Apache-2.0 -/
import Lean
-- index.py adds one import for each module of the library that the index covers.

/-! Reads the compiled library and writes one JSON line for each name that a proof by hand can use: the full
statement, the doc comment, the head of the conclusion, the names in the statement, and the place in the source.
`index.py` runs this file and sorts the result. Nothing is proved here. -/
open Lean Meta Elab Command

namespace OpenDoor.Index

/-- The parts of the library that the index covers. -/
def covered (m : Name) : Bool :=
  [`CertiFFI.Card.Entry, `CertiFFI.Card.Walk, `CertiFFI.Card.Interrupt, `CertiFFI.Card.Rules.Release.Export.KitLoadVal,
    `CertiFFI.Card.Rules.Release.Export.KitMemDefs,
    -- Facts about Arm alone stand in IsaWitness.
    `IsaWitness.Release.Export.KitMemDefs, `IsaWitness.Release.Export.Walk,
    `IsaWitness.ModelIface.Step.Export.Pac, `IsaWitness.ModelIface.Step.Pac, `IsaWitness.Release.Export.KitLoadVal].any (·.isPrefixOf m) ||
  -- So are called the files there that hold facts of CertiFFI.Card.Entry.CallSafety.
  m.toString.startsWith "IsaWitness.Release.Export.TwoRunEntryCallSafety"

/-- Names that Lean makes by itself. -/
def generated (env : Environment) (n : Name) : Bool :=
  n.isInternal || isPrivateName n || isAuxRecursor env n || isNoConfusion env n || isRecCore env n ||
  (match n with
    | .str _ s => ["injEq", "inj", "sizeOf_spec", "ext_iff", "noConfusionType", "ctorIdx", "ctorElim", "congr_simp"].contains s ||
        s.startsWith "eq_" || s.startsWith "match_" || s.startsWith "_"
    | _ => true)

def kind (env : Environment) (n : Name) : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .inductInfo _ => if isStructure env n then "structure" else "inductive"
  | .ctorInfo _ => "constructor"
  | .defnInfo d => if env.isProjectionFn n then "field" else if d.hints.isAbbrev then "abbrev" else "def"
  | .opaqueInfo _ => "opaque"
  | _ => "other"

/-- The head of the conclusion. For an equation or an `iff`, that and the head of its left side. -/
def conclusion (type : Expr) : MetaM (Array Name) :=
  forallTelescope type fun _ body => do
    let body := body.consumeMData
    let some head := body.getAppFn.constName? | return #[]
    let left := match head, body.getAppArgs with
      | ``Eq, #[_, a, _] => a.getAppFn.constName?
      | ``Iff, #[a, _] => a.getAppFn.constName?
      | _, _ => none
    return #[head] ++ left.toArray

def entry (n : Name) (m : Name) (ci : ConstantInfo) : CommandElabM Json := do
  let env ← getEnv
  let statement ← liftTermElabM <|
    -- Without the last two options Lean leaves out what is nested deep or comes late in a long statement, and writes `⋯` for it. So `⋯` stands for a proof.
    withOptions (fun o => (((o.set `format.width (110 : Nat)).set `pp.proofs false).set `pp.deepTerms true).set `pp.maxSteps (1000000 : Nat)) do
      try return (← PrettyPrinter.ppSignature n).fmt.pretty (width := 110)
      catch why => return s!"{n} can't be printed: {← why.toMessageData.toString}"
  let head ← liftTermElabM <| conclusion ci.type
  let uses := ci.type.getUsedConstants.filter fun c => ((`CertiFFI).isPrefixOf c || (`IsaWitness.Release.Export).isPrefixOf c) && !c.isInternal
  let range := (← findDeclarationRanges? n).map (·.range)
  return Json.mkObj [("name", toJson n.toString), ("module", toJson m.toString), ("line", toJson (range.map (·.pos.line))), ("last", toJson (range.map (·.endPos.line))),
    ("kind", toJson (kind env n ci)), ("statement", toJson statement), ("doc", toJson (← findDocString? env n)),
    ("conclusion", toJson (head.map toString)), ("mentions", toJson (uses.map toString))]

def write (path : System.FilePath) : CommandElabM Unit := do
  let env ← getEnv
  let mut found : Array (Name × Name × ConstantInfo) := #[]
  for m in env.header.moduleNames, data in env.header.moduleData do
    if covered m then
      for n in data.constNames do
        unless generated env n do
          if let some ci := env.find? n then found := found.push (n, m, ci)
  let h ← IO.FS.Handle.mk path .write
  -- Two modules can have an instance with the same automatic name, so the module decides, too.
  let place := fun (x : Name × Name × ConstantInfo) => s!"{x.1} {x.2.1}"
  for (n, m, ci) in found.qsort (fun a b => place a < place b) do
    h.putStrLn (← entry n m ci).compress
  logInfo m!"INDEX DONE {found.size}"

end OpenDoor.Index

-- The names in the statements are short as they are after these lines. `index.py` prints them in the core list.
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.KitMem
open IsaWitness.Release.Export.KitMem IsaWitness.ModelIface.Step.Pac
open IsaWitness.Std IsaWitness.Std.Cycle
set_option maxHeartbeats 0 in
run_cmd OpenDoor.Index.write ((← IO.getEnv "OPEN_DOOR_INDEX").getD "index.raw.jsonl")
