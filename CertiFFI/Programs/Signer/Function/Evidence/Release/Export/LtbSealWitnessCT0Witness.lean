/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessCT0
public import CertiFFI.Card.Rules.Release.Export.CT0FetchScope
import CertiFFI.Card.Bridge.Release.Export.SveV1.Step
/-!
# [X] D2049 joint witnesses for `LtbSealWitnessCT0` and `CT0FetchScope` (D2427)

Every hypothesis-bearing theorem of the two modules has its premises met together:
* `fetchPA_stS`: code word `0` of `stS` (its configuration and its fetch result);
* `readPA_stS`: VA `8` of `stS` (limb byte 0 of the witness object);
* `tablesPublic_stS`: the public set `fun _ => True`;
* `inScope_fetchInstrRegs`: `stS`'s fetch at its PC (`LtbSealWitness.cfg0`), at the SveV1 step
  supplier.
-/
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessCT0Witness
open IsaWitness.Release IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness (stS byteC)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessCT0

private theorem fetchChk_some (j : Nat) (o : Option Cfg) (h : fetchChk j o = true) :
    ∃ c pa u, o = some c ∧ okResult (translate c byteC ⟨true, false, false, true⟩
      (BitVec.ofNat 64 (0x80 + 4 * j))) = some (pa, u) := by
  cases o with
  | none => cases h
  | some c =>
    rcases hr : okResult (translate c byteC ⟨true, false, false, true⟩
      (BitVec.ofNat 64 (0x80 + 4 * j))) with _ | ⟨pa, u⟩
    · simp [fetchChk, hr] at h
    · exact ⟨c, pa, u, rfl, hr⟩

private theorem chkC_some (i : Nat) (o : Option Cfg) (h : LtbSealWitness.chkC i o = true) :
    ∃ c pa u, o = some c ∧ okResult (translate c byteC ⟨false, true, false, true⟩
      (BitVec.ofNat 64 i)) = some (pa, u) := by
  cases o with
  | none => cases h
  | some c =>
    rcases hr : okResult (translate c byteC ⟨false, true, false, true⟩
      (BitVec.ofNat 64 i)) with _ | ⟨pa, u⟩
    · simp [LtbSealWitness.chkC, hr] at h
    · exact ⟨c, pa, u, rfl, hr⟩

theorem fetchPA_stS_witness :
    ∃ (j : Nat), j < 35 ∧
      ∃ (c : Cfg), cfgAt stS (0x80#64 + BitVec.ofNat 64 (4 * j)) = some c ∧
      ∃ (pa : Nat) (u : Option LeafUpdate), okResult (translate c (memOf stS)
        ⟨true, false, false, true⟩ (0x80#64 + BitVec.ofNat 64 (4 * j))) = some (pa, u) := by
  obtain ⟨c, pa, u, hc, ho⟩ := fetchChk_some 0 _ (List.all_eq_true.1 fetchAll 0 (by decide))
  have e : (0x80#64 : BitVec 64) + BitVec.ofNat 64 (4 * 0) = BitVec.ofNat 64 (0x80 + 4 * 0) := by
    decide
  refine ⟨0, by decide, c, ?_, pa, u, ?_⟩
  · rw [e, LtbSealWitness.cfgAt_low _ (by decide)]; exact hc
  · rw [e, LtbSealWitness.mem]; exact ho

theorem readPA_stS_witness :
    ∃ (i : Nat), i < 0x180 ∧ ∃ (c : Cfg), cfgAt stS (BitVec.ofNat 64 i) = some c ∧
      ∃ (pa : Nat) (u : Option LeafUpdate),
        okResult (translate c (memOf stS) ⟨false, true, false, true⟩ (BitVec.ofNat 64 i)) =
          some (pa, u) := by
  obtain ⟨c, pa, u, hc, ho⟩ :=
    chkC_some 8 _ (List.all_eq_true.1 LtbSealWitness.chkAll 8 (by decide))
  refine ⟨8, by decide, c, ?_, pa, u, ?_⟩
  · rw [LtbSealWitness.cfgAt_low _ (by decide)]; exact hc
  · rw [LtbSealWitness.mem]; exact ho

theorem tablesPublic_stS_witness : ∃ (pubMem : Nat → Prop), ∀ pa, pa < 0x4000 → pubMem pa :=
  ⟨fun _ => True, fun _ _ => trivial⟩

theorem inScope_fetchInstrRegs_witness :
    IsaWitness.ModelIface.Step.StepFacts ∧
      ∃ (s : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg), InScope s va acc c := by
  obtain ⟨c, acc, -, hs, -⟩ := LtbSealWitness.cfg0
  exact ⟨IsaWitness.Std.SveV1.stepSupplier, stS, _, acc, c, hs⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessCT0Witness
