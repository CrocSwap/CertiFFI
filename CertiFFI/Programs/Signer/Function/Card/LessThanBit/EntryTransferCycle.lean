/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
public import CertiFFI.Card.Rules.Release.Export.S3EntryOfFrame
public import CertiFFI.Card.Rules.Release.Export.SvebBtypeEnd
public import CertiFFI.Card.Walk.Table

open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.S3Rebuild (Start)
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.InstrFrame IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open CertiFFI.Card.Rules.Release.Export
open S3Rebuild S3RebuildCfg CycleKeepsUserSplitPL CycleKeepsUserSplitPT
set_option autoImplicit false

/-- All three entry obligations at the actual successor of a framed user cycle.
No inference about an intervening environment segment or the first state. -/
theorem after_cycle {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {w : BitVec 32} {sF : State}
    (start : Start real inv s c acc w sF)
    (avoid : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w)
    (step : UserCycle real inv s t) :
    IsaWitness.Release.Export.S3RebuildStart.EntryRun (seeReset t) ∧
      Register.BTypeNext.get (seeReset t).regs = 0#2 ∧
      t.regs.«__ThisInstrEnc» ≠ .__T16 := by
  refine ⟨(S3EntryOfFrame.entry_of_frame start avoid step).2.2.1,
    IsaWitness.Release.Export.SvebM1b.next_btypeNext step, ?_⟩
  rw [IsaWitness.Release.Export.TwoRunCycleKeep.enc_a64 start avoid step]
  intro h
  cases h

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
