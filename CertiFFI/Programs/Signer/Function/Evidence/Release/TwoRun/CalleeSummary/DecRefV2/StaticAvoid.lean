/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.Code
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.Static0
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.Static1
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.Static2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.Static3
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.Static7
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.Static8
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.Static9
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.Avoid0
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.Avoid1
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.Avoid2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.Avoid6
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.Avoid7
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.AvoidBl
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj.Static1
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj.Static2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj.Static3
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj.Static4
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj.Static5
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj.Avoid3
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj.Avoid4

/-!
# `DecRefV2.StaticAvoid`: `WordStatic` & `FormAvoidsOkPL` for all 46 Local fast-path steps (D2609 K)

All 24 non-BL `lean_dec_ref_cold` fast-path words (`0..16, 39..45`) match `DecRef` (`v1`) bit-for-bit;
all 21 `mi_free` fast-path words (`18..38`) match `FreeObj` (`v2`) bit-for-bit.
Step 17 (`bl mi_free`) is checked directly via `Push.wordStatic_of_ok` and `DecRef.formAvoidsOkPL_bl`,
with exact branch target `decEntry + 4*66 → mfEntry` verified generically.
Coverage: 46 `WordStatic`, 43 non-RET non-MRS `FormAvoidsOkPL` (`rebuildAvoid ++ btLocs`),
2 RET (`rebuildAvoid`: steps 38 and 45); step 28 (`mrs tpidr_el0`) uses `Step.MrsCycle`.
-/

@[expose] public section
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.SvebM1b
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export
set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## Word-Equality Bridges to `DecRef` (`v1`) and `FreeObj` (`v2` `mi_free`) -/

/-- Steps `0..16` and `39..45` of `DecRefV2` execute the exact same 32-bit instruction words
as `DecRef` (`v1`). -/
theorem words_eq_decRef (k : Nat) (hk : k ≤ 16 ∨ (39 ≤ k ∧ k ≤ 45)) :
    words k = DecRef.word (DecRef.idx k) := by
  match k, hk with
  | 0,  _ => decide
  | 1,  _ => decide
  | 2,  _ => decide
  | 3,  _ => decide
  | 4,  _ => decide
  | 5,  _ => decide
  | 6,  _ => decide
  | 7,  _ => decide
  | 8,  _ => decide
  | 9,  _ => decide
  | 10, _ => decide
  | 11, _ => decide
  | 12, _ => decide
  | 13, _ => decide
  | 14, _ => decide
  | 15, _ => decide
  | 16, _ => decide
  | 39, _ => decide
  | 40, _ => decide
  | 41, _ => decide
  | 42, _ => decide
  | 43, _ => decide
  | 44, _ => decide
  | 45, _ => decide
  | k + 46, hk => omega
  | 17, hk | 18, hk | 19, hk | 20, hk | 21, hk | 22, hk | 23, hk | 24, hk | 25, hk | 26, hk
  | 27, hk | 28, hk | 29, hk | 30, hk | 31, hk | 32, hk | 33, hk | 34, hk | 35, hk | 36, hk
  | 37, hk | 38, hk => omega

/-- Steps `18..38` of `DecRefV2` (`mi_free` Local fast path) execute the exact same 21 words
as `FreeObj` steps `9..29`. -/
theorem words_eq_freeObj (j : Nat) (hj : j < 21) :
    words (18 + j) = FreeObj.word (FreeObj.idx (9 + j)) := by
  match j, hj with
  | 0,  _ => rfl
  | 1,  _ => rfl
  | 2,  _ => rfl
  | 3,  _ => rfl
  | 4,  _ => rfl
  | 5,  _ => rfl
  | 6,  _ => rfl
  | 7,  _ => rfl
  | 8,  _ => rfl
  | 9,  _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | 15, _ => rfl
  | 16, _ => rfl
  | 17, _ => rfl
  | 18, _ => rfl
  | 19, _ => rfl
  | 20, _ => rfl
  | j + 21, hj => omega

/-! ## Step 17 (`bl mi_free`) Direct Certificates -/

/-- `WordStatic` for the v2 `bl mi_free` word at step 17 (`idx 17 = 66`). -/
theorem static_17 : LineCert.WordStatic (words 17) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

/-- `FormAvoidsOkPL` for the v2 `bl mi_free` word at step 17 (`idx 17 = 66`). -/
theorem hav_17 : FormAvoidsOkPL @scallPT userPcall
    IsaWitness.Release.Export.FormInventory.fullInventory
    (CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (words 17) :=
  DecRef.formAvoidsOkPL_bl (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Signed 26-bit branch displacement of `bl mi_free` at step 17. -/
def bl17Disp : BitVec 64 :=
  BitVec.signExtend 64 ((words 17).extractLsb' 0 26 ++ 0#2)

/-- For any load base `b`, `bl mi_free` at `b + decEntry + 4*66` jumps exactly to `b + mfEntry`. -/
theorem bl17_target (b : BitVec 64) :
    (b + decEntry + BitVec.ofNat 64 (4 * 66)) + bl17Disp = b + mfEntry := by
  have h : decEntry + BitVec.ofNat 64 (4 * 66) + bl17Disp = mfEntry := by decide
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc decEntry, h]

/-- For any load base `b`, `bl mi_free` sets `LR` to `b + decEntry + 4*67` (step 39). -/
theorem bl17_lr (b : BitVec 64) :
    (b + decEntry + BitVec.ofNat 64 (4 * 66)) + 4#64 =
    b + decEntry + BitVec.ofNat 64 (4 * 67) := by
  bv_omega

/-! ## All 46 `WordStatic` Certificates -/

theorem static_all (k : Nat) (hk : k < fastLen) : LineCert.WordStatic (words k) := by
  match k, hk with
  | 0,  _ => rw [words_eq_decRef 0  (.inl (by decide))]; exact DecRef.static_0
  | 1,  _ => rw [words_eq_decRef 1  (.inl (by decide))]; exact DecRef.static_1
  | 2,  _ => rw [words_eq_decRef 2  (.inl (by decide))]; exact DecRef.static_2
  | 3,  _ => rw [words_eq_decRef 3  (.inl (by decide))]; exact DecRef.static_3
  | 4,  _ => rw [words_eq_decRef 4  (.inl (by decide))]; exact DecRef.static_4
  | 5,  _ => rw [words_eq_decRef 5  (.inl (by decide))]; exact DecRef.static_5
  | 6,  _ => rw [words_eq_decRef 6  (.inl (by decide))]; exact DecRef.static_6
  | 7,  _ => rw [words_eq_decRef 7  (.inl (by decide))]; exact DecRef.static_7
  | 8,  _ => rw [words_eq_decRef 8  (.inl (by decide))]; exact DecRef.static_8
  | 9,  _ => rw [words_eq_decRef 9  (.inl (by decide))]; exact DecRef.static_9
  | 10, _ => rw [words_eq_decRef 10 (.inl (by decide))]; exact DecRef.static_10
  | 11, _ => rw [words_eq_decRef 11 (.inl (by decide))]; exact DecRef.static_11
  | 12, _ => rw [words_eq_decRef 12 (.inl (by decide))]; exact DecRef.static_12
  | 13, _ => rw [words_eq_decRef 13 (.inl (by decide))]; exact DecRef.static_13
  | 14, _ => rw [words_eq_decRef 14 (.inl (by decide))]; exact DecRef.static_14
  | 15, _ => rw [words_eq_decRef 15 (.inl (by decide))]; exact DecRef.static_15
  | 16, _ => rw [words_eq_decRef 16 (.inl (by decide))]; exact DecRef.static_16
  | 17, _ => exact static_17
  | 18, _ => exact FreeObj.static_9
  | 19, _ => exact FreeObj.static_10
  | 20, _ => exact FreeObj.static_11
  | 21, _ => exact FreeObj.static_12
  | 22, _ => exact FreeObj.static_13
  | 23, _ => exact FreeObj.static_14
  | 24, _ => exact FreeObj.static_15
  | 25, _ => exact FreeObj.static_16
  | 26, _ => exact FreeObj.static_17
  | 27, _ => exact FreeObj.static_18
  | 28, _ => exact FreeObj.static_19
  | 29, _ => exact FreeObj.static_20
  | 30, _ => exact FreeObj.static_21
  | 31, _ => exact FreeObj.static_22
  | 32, _ => exact FreeObj.static_23
  | 33, _ => exact FreeObj.static_24
  | 34, _ => exact FreeObj.static_25
  | 35, _ => exact FreeObj.static_26
  | 36, _ => exact FreeObj.static_27
  | 37, _ => exact FreeObj.static_28
  | 38, _ => exact FreeObj.static_29
  | 39, _ => rw [words_eq_decRef 39 (.inr ⟨by decide, by decide⟩)]; exact DecRef.static_39
  | 40, _ => rw [words_eq_decRef 40 (.inr ⟨by decide, by decide⟩)]; exact DecRef.static_40
  | 41, _ => rw [words_eq_decRef 41 (.inr ⟨by decide, by decide⟩)]; exact DecRef.static_41
  | 42, _ => rw [words_eq_decRef 42 (.inr ⟨by decide, by decide⟩)]; exact DecRef.static_42
  | 43, _ => rw [words_eq_decRef 43 (.inr ⟨by decide, by decide⟩)]; exact DecRef.static_43
  | 44, _ => rw [words_eq_decRef 44 (.inr ⟨by decide, by decide⟩)]; exact DecRef.static_44
  | 45, _ => rw [words_eq_decRef 45 (.inr ⟨by decide, by decide⟩)]; exact DecRef.static_45
  | k + 46, hk => simp only [fastLen] at hk; omega

/-! ## All 46 `FormAvoidsOkPL` Certificates -/

/-- `FormAvoidsOkPL` for every non-`ret`, non-`mrs` step (`k < 45`, `k ≠ 28`, `k ≠ 38`) against
`rebuildAvoid ++ btLocs` (step 28 `mrs x9, tpidr_el0` uses `Step.MrsCycle`), and for both `ret`
steps (`k = 38` `mi_free` return, `k = 45` `lean_dec_ref_cold` return) against `rebuildAvoid`. -/
theorem hav_nonRet [IsaWitness.ModelIface.ModelFacts.ForArch] [IsaWitness.ModelIface.Step.StepFacts]
    (k : Nat) (hk : k < fastLen) (h28 : k ≠ 28) (h38 : k ≠ 38) (h45 : k ≠ 45) :
    FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.FormInventory.fullInventory
      (CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (words k) := by
  match k, hk, h28, h38, h45 with
  | 0,  _, _, _, _ => rw [words_eq_decRef 0  (.inl (by decide))]; exact DecRef.hav_0
  | 1,  _, _, _, _ => rw [words_eq_decRef 1  (.inl (by decide))]; exact DecRef.hav_1
  | 2,  _, _, _, _ => rw [words_eq_decRef 2  (.inl (by decide))]; exact DecRef.hav_2
  | 3,  _, _, _, _ => rw [words_eq_decRef 3  (.inl (by decide))]; exact DecRef.hav_3
  | 4,  _, _, _, _ => rw [words_eq_decRef 4  (.inl (by decide))]; exact DecRef.hav_4
  | 5,  _, _, _, _ => rw [words_eq_decRef 5  (.inl (by decide))]; exact DecRef.hav_5
  | 6,  _, _, _, _ => rw [words_eq_decRef 6  (.inl (by decide))]; exact DecRef.hav_6
  | 7,  _, _, _, _ => rw [words_eq_decRef 7  (.inl (by decide))]; exact DecRef.hav_7
  | 8,  _, _, _, _ => rw [words_eq_decRef 8  (.inl (by decide))]; exact DecRef.hav_8
  | 9,  _, _, _, _ => rw [words_eq_decRef 9  (.inl (by decide))]; exact DecRef.hav_9
  | 10, _, _, _, _ => rw [words_eq_decRef 10 (.inl (by decide))]; exact DecRef.hav_10
  | 11, _, _, _, _ => rw [words_eq_decRef 11 (.inl (by decide))]; exact DecRef.hav_11
  | 12, _, _, _, _ => rw [words_eq_decRef 12 (.inl (by decide))]; exact DecRef.hav_12
  | 13, _, _, _, _ => rw [words_eq_decRef 13 (.inl (by decide))]; exact DecRef.hav_13
  | 14, _, _, _, _ => rw [words_eq_decRef 14 (.inl (by decide))]; exact DecRef.hav_14
  | 15, _, _, _, _ => rw [words_eq_decRef 15 (.inl (by decide))]; exact DecRef.hav_15
  | 16, _, _, _, _ => rw [words_eq_decRef 16 (.inl (by decide))]; exact DecRef.hav_16
  | 17, _, _, _, _ => exact hav_17
  | 18, _, _, _, _ => exact FreeObj.hav_9
  | 19, _, _, _, _ => exact FreeObj.hav_10
  | 20, _, _, _, _ => exact FreeObj.hav_11
  | 21, _, _, _, _ => exact FreeObj.hav_12
  | 22, _, _, _, _ => exact FreeObj.hav_13
  | 23, _, _, _, _ => exact FreeObj.hav_14
  | 24, _, _, _, _ => exact FreeObj.hav_15
  | 25, _, _, _, _ => exact FreeObj.hav_16
  | 26, _, _, _, _ => exact FreeObj.hav_17
  | 27, _, _, _, _ => exact FreeObj.hav_18
  | 28, _, h, _, _ => exact absurd rfl h
  | 29, _, _, _, _ => exact FreeObj.hav_20
  | 30, _, _, _, _ => exact FreeObj.hav_21
  | 31, _, _, _, _ => exact FreeObj.hav_22
  | 32, _, _, _, _ => exact FreeObj.hav_23
  | 33, _, _, _, _ => exact FreeObj.hav_24
  | 34, _, _, _, _ => exact FreeObj.hav_25
  | 35, _, _, _, _ => exact FreeObj.hav_26
  | 36, _, _, _, _ => exact FreeObj.hav_27
  | 37, _, _, _, _ => exact FreeObj.hav_28
  | 38, _, _, h, _ => exact absurd rfl h
  | 39, _, _, _, _ => rw [words_eq_decRef 39 (.inr ⟨by decide, by decide⟩)]; exact DecRef.hav_39
  | 40, _, _, _, _ => rw [words_eq_decRef 40 (.inr ⟨by decide, by decide⟩)]; exact DecRef.hav_40
  | 41, _, _, _, _ => rw [words_eq_decRef 41 (.inr ⟨by decide, by decide⟩)]; exact DecRef.hav_41
  | 42, _, _, _, _ => rw [words_eq_decRef 42 (.inr ⟨by decide, by decide⟩)]; exact DecRef.hav_42
  | 43, _, _, _, _ => rw [words_eq_decRef 43 (.inr ⟨by decide, by decide⟩)]; exact DecRef.hav_43
  | 44, _, _, _, _ => rw [words_eq_decRef 44 (.inr ⟨by decide, by decide⟩)]; exact DecRef.hav_44
  | 45, _, _, _, h => exact absurd rfl h
  | k + 46, hk, _, _, _ => simp only [fastLen] at hk; omega

theorem hav_38 : FormAvoidsOkPL @scallPT userPcall
    IsaWitness.Release.Export.FormInventory.fullInventory
    CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.rebuildAvoid (words 38) :=
  FreeObj.hav_29

theorem hav_45 : FormAvoidsOkPL @scallPT userPcall
    IsaWitness.Release.Export.FormInventory.fullInventory
    CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.rebuildAvoid (words 45) := by
  rw [words_eq_decRef 45 (.inr ⟨by decide, by decide⟩)]
  exact DecRef.hav_45

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2
