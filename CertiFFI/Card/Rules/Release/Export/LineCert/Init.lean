/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild
/-!
# `Release.Export.LineCert.Init`: `Ready 0` at a line's entry

the example’s `card_init` with the card-specific parts as parameters: from
`S3RebuildStart.start_of_entry`'s entry premises and the first word's `NextWordFacts` (`N`, from
its code bytes, fetch scope and decided static facts) the entry is a rebuild `Start`; the caller's
first site (`hsite0`, from that `Start` and `BTYPE = 0`) then gives `Ready 0 (seeReset s)`, and with
the register predicate at 0, `Inv 0 s` (`lineInit`).
-/
open IsaWitness.Release.Export.S3Rebuild (NextWordFacts)
open IsaWitness.Release.Export.Assumptions (ChipPremises)
open IsaWitness.Release.Export.S3Rebuild (Start)
open IsaWitness.Release.Export.S3RebuildStart (EntryRun)
@[expose] public section
open OSWitness.Deploy.Execution.Assumptions
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.S3RebuildStart
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.S3Rebuild
open IsaWitness.Release.Export.CodeFetchView IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg CertiFFI.Card.Rules.Release.Export.S3RebuildStart
open IsaWitness.Std.Release IsaWitness.Std.Regime

namespace CertiFFI.Card.Rules.Release.Export.LineCert
open IsaWitness.Release.Export.CodeFetchView (codeWord)
set_option linter.unusedSectionVars false
set_option autoImplicit false

section Init
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
  [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)
  (words : Nat → BitVec 32) (Site : Nat → State → Prop)

/-- **`Ready 0` at the entry** of any line. -/
theorem readyInit (s : State) {e0 e1 e2 e3 : BitVec 8}
    (chip : ChipPremises (seeReset s)) (os : OsMaintainedPremises (seeReset s))
    (run : EntryRun (seeReset s)) (hcs : CfgScope (seeReset s))
    (hemu : ModelEmulatorOff (seeReset s))
    (hU : IsaWitness.Release.Export.CycleKeepsUserOk.userP (seeReset s))
    (hls : featureAt (seeReset s).regs .FEAT_LS64 = true → ∀ f ∈ ls64Forms, inv f = none)
    (hcanon : ∀ (f : Form) (w : FormWitness f), inv f = some w →
      IsaWitness.Release.Export.FormInventory.fullInventory f = some w)
    (hw : codeWord e0 e1 e2 e3 = words 0) (N : NextWordFacts inv (seeReset s) e0 e1 e2 e3)
    (hsite0 : ∀ (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
      Start real inv s c acc (words 0) sF → Site 0 (seeReset s))
    (hbt : (seeReset s).regs.PSTATE.BTYPE = 0#2)
    (hbn : Register.BTypeNext.get (seeReset s).regs = 0#2) :
    Ready I hI (real := real) inv words Site 0 (seeReset s) := by
  obtain ⟨c, acc, sF, B⟩ := start_of_entry (real := real) chip os run hcs hemu hU N hls hcanon
  exact ready_of_start I hI inv words Site 0 s B hw N (hsite0 c acc sF (hw ▸ B)) hbn hbt

/-- **`Inv 0` at the entry** of any line, with the register predicate at 0. -/
theorem lineInit (Regs : Nat → Vector (BitVec 64) 31 → Prop) (s : State) {e0 e1 e2 e3 : BitVec 8}
    (chip : ChipPremises (seeReset s)) (os : OsMaintainedPremises (seeReset s))
    (run : EntryRun (seeReset s)) (hcs : CfgScope (seeReset s))
    (hemu : ModelEmulatorOff (seeReset s))
    (hU : IsaWitness.Release.Export.CycleKeepsUserOk.userP (seeReset s))
    (hls : featureAt (seeReset s).regs .FEAT_LS64 = true → ∀ f ∈ ls64Forms, inv f = none)
    (hcanon : ∀ (f : Form) (w : FormWitness f), inv f = some w →
      IsaWitness.Release.Export.FormInventory.fullInventory f = some w)
    (hw : codeWord e0 e1 e2 e3 = words 0) (N : NextWordFacts inv (seeReset s) e0 e1 e2 e3)
    (hsite0 : ∀ (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
      Start real inv s c acc (words 0) sF → Site 0 (seeReset s))
    (hbt : (seeReset s).regs.PSTATE.BTYPE = 0#2)
    (hbn : Register.BTypeNext.get (seeReset s).regs = 0#2) (hr : Regs 0 s.regs.gpr) :
    Inv I hI (real := real) inv words Site Regs 0 s :=
  ⟨hr, readyInit I hI inv words Site s chip os run hcs hemu hU hls hcanon hw N hsite0 hbt hbn⟩

end Init
end CertiFFI.Card.Rules.Release.Export.LineCert
