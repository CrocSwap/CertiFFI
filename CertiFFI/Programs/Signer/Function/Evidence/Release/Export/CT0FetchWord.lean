/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunFetchWord
public import CertiFFI.Card.Rules.Release.TwoRun.SecKeep
public import CertiFFI.Card.Rules.Release.Export.S3Rebuild
public import CertiFFI.Card.Interrupt.FetchAt
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Ready
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0View

/-! Joint witness of the fetch-word rule on the comparison entry. -/

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0FetchWord
open IsaWitness.Release IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.UserView
open IsaWitness.Std.TwoRun
open IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open IsaWitness.Release.Export.CodeFetchView
set_option autoImplicit false

/-! ### D2049 witness -/

open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness in
/-- The hypotheses of `fetch_eq_of_fetchReady` hold together at the CT0 witness state `stK true`
(PC `0x80`, the card's first code word). -/
theorem fetch_eq_of_fetchReady_witness :
    ∃ (pubMem : Nat → Prop) (u t : State) (b0 b1 b2 b3 : BitVec 8)
      (f : __InstrEnc × BitVec 32),
      IsaWitness.Release.TwoRun.FetchReady pubMem u ∧ CodeAtPC u u.regs._PC b0 b1 b2 b3 ∧
        (__FetchInstr u.regs._PC : SailM (__InstrEnc × BitVec 32)) u = .ok f t := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  have hr := fetchReady_stK true (fun _ => True) (fun _ _ => trivial)
  have h0 := codeByte_stK true 0x80 (by decide) (by decide)
  have h1 := codeByte_stK true 0x81 (by decide) (by decide)
  have h2 := codeByte_stK true 0x82 (by decide) (by decide)
  have h3 := codeByte_stK true 0x83 (by decide) (by decide)
  have hc : CodeAtPC (stK true) (stK true).regs._PC (LtbWitness.pageByte 0x80)
      (LtbWitness.pageByte 0x81) (LtbWitness.pageByte 0x82) (LtbWitness.pageByte 0x83) := by
    rw [regs_stK, pc]
    exact ⟨h0.1, h1.1, h2.1, h3.1, h0.2, h1.2, h2.2, h3.2⟩
  obtain ⟨_, ht⟩ := IsaWitness.Release.Export.FetchWord.fetch_of_fetchReady hr hc
  exact ⟨_, _, _, _, _, _, _, _, hr, hc, ht⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0FetchWord
