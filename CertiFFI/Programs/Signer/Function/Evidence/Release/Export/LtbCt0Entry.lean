/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Scope
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitnessStart
import CertiFFI.Card.Bridge.Release.Export.SveV1.Step
import CertiFFI.Card.Bridge.ModelIface.Step.Export.HalfA6
/-!
# [X] The card's entry facts at the two CT0 witness states (CT0 O16, part 1)

For the card's run from `LtbCt0Witness.stK k` (CT0's run existence, O16): the entry facts the
card's start (`card_initV`) takes, at `stK k`. `seeReset (stK k) = stK k`; `EntryRun`, `userP`,
emulator off and `CfgScope` decided on the shared registers; the two states' registers are equal,
so they agree outside user content (`userContentRegsEq_stK`, CT0's start-pair premise);
`DataMemoryBacked` and `OsMaintainedPremises` transported from `stC`'s (same configuration and
walks, the same backed PAs: both memories hold exactly W11's RAM).
-/
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Release
open CertiFFI.Card.Execution.Memory.Translation IsaWitness.ModelIface.Arch.L3A.Chain
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness (stC byteC)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
open IsaWitness.Release IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
attribute [local instance] IsaWitness.Std.SveV1.stepSupplier
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Step.S3DcVa

/-- `stK k` is already a cycle start (`SEE = -1`). -/
theorem seeReset_stK (k : Bool) : seeReset (stK k) = stK k := by
  have h : regsK.bank_Int .SEE = -1 := by decide +kernel
  have e : Register.SEE.set (-1) regsK = regsK := by
    simp only [Register.SEE, Regs.ref_Int_set]
    rw [← h, IsaWitness.Std.UserView.LocAlg.regmap_set_self]
  have e' : Register.SEE.set (-1) (stK k).regs = (stK k).regs := e
  unfold seeReset
  rw [e']

theorem entryRun (k : Bool) : CertiFFI.Card.Rules.Release.Export.S3RebuildStart.EntryRun (stK k) := by
  refine ⟨el, ?_, ?_, ?_, bttNotReset, il⟩ <;> rw [regs_stK] <;> decide +kernel

theorem userP (k : Bool) : CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk.userP (stK k) := by
  unfold CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk.userP; rw [regs_stK]; decide +kernel

theorem emu (k : Bool) : ModelEmulatorOff (stK k) := by
  unfold ModelEmulatorOff; cases k <;> decide +kernel

theorem cfgScope (k : Bool) : CfgScope (stK k) := by
  unfold CfgScope; cases k <;> decide +kernel

/-- The two witness states agree on every register outside user content (they are equal). -/
theorem userContentRegsEq_stK (k k' : Bool) :
    IsaWitness.Std.Leak.UserContentRegsEq (stK k).regs (stK k').regs :=
  (IsaWitness.Std.Leak.userContentOf_self regsK).symm

/-- Both memories hold exactly W11's RAM. -/
theorem present_iff (k : Bool) (x : Nat) :
    ((stK k).mem.get? x).isSome = (stC.mem.get? x).isSome := by
  rw [lookup, LtbWitness.lookup]
  split <;> rfl

theorem backedRam_iff (k : Bool) (x : Nat) : BackedRam (stK k) x ↔ BackedRam stC x := by
  unfold BackedRam; rw [present_iff]

theorem dataBacked (k : Bool) : DataMemoryBacked (stK k) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := LtbWitness.dataBacked
  refine ⟨fun va => by rw [cfgAt_stK]; exact c1 va, ?_, ?_, ?_, ?_⟩
  · intro va c hc a ha d hd i hi
    rw [cfgAt_stK] at hc
    rw [translate_stK k va c hc] at hd
    exact (backedRam_iff k _).2 (c2 va c hc a ha d hd i hi)
  · intro va c hc a ha alt halt pa attrs nG gp hout
    rw [cfgAt_stK] at hc
    rw [translate_stK k va c hc] at halt
    obtain ⟨h1, h2⟩ := c3 va c hc a ha alt halt pa attrs nG gp hout
    exact ⟨h1, fun i hi => (backedRam_iff k _).2 (h2 i hi)⟩
  · intro va c hc a ha hw alt halt pa attrs nG gp hout va' c' hc' a' d hd
    rw [cfgAt_stK] at hc hc'
    rw [translate_stK k va c hc] at halt
    rw [translate_stK k va' c' hc'] at hd
    exact c4 va c hc a ha hw alt halt pa attrs nG gp hout va' c' hc' a' d hd
  · intro t; cases k <;> exact (by have := c5 t; revert this; cases t <;> decide +kernel)

theorem maintained (k : Bool) : OsMaintainedPremises (stK k) := by
  refine ⟨software, off k, ?_, ⟨?_, ?_⟩, ⟨(chip k).intCfg.1, (chip k).intCfg.2.2.1, ?_⟩,
    (by cases k <;> exact ⟨rfl, rfl, rfl⟩), ?_, ?_, dataBacked k⟩
  all_goals first | rfl | (cases k <;> rfl) | (rw [regs_stK]; decide +kernel) |
    (cases k <;> decide +kernel)

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
end
