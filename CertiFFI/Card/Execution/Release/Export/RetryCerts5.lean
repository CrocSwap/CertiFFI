/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.RetryCerts5Defs
public import IsaWitness.Cycle.Export.S3SeeRetry

/-! # User Lane L2 (`#131`): decidable `classifyFormAbove` certificates for the 5 retry targets -/

open IsaWitness.Release.Export.RetryCerts5 (retryTargets5)
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Cycle.Proof.S3V2.SeeRetry
open IsaWitness.Cycle.Proof.S3V2.SeeRetryRaisers
open IsaWitness.Cycle.Proof.S3V2.SeeAboveCert

namespace CertiFFI.Card.Execution.Release.Export.RetryCerts5
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option Elab.async false

private theorem autia_above_none : classifyFormAbove 63 0xD50321BF#32 = none :=
  classifyFormAbove_none_of_cert (M := 0xFFFFFFFF#32) (V := 0xD50321BF#32)
    (by decide) (by decide +kernel)

private theorem autib_above_none : classifyFormAbove 65 0xD50321FF#32 = none :=
  classifyFormAbove_none_of_cert (M := 0xFFFFFFFF#32) (V := 0xD50321FF#32)
    (by decide) (by decide +kernel)

private theorem pacia_word_is_hint :
    classifyForm 0xD503213F#32 = some .hint_aarch64_instrs_system_hints := by decide +kernel

private theorem pacib_word_is_hint :
    classifyForm 0xD503217F#32 = some .hint_aarch64_instrs_system_hints := by decide +kernel

private theorem hint_xpac_above :
    classifyFormAbove 104 0xD50320FF#32 = some .xpac_aarch64_instrs_integer_pac_strip_hint :=
  classifyFormAbove_of_cert (M := 0xFFFFFFFF#32) (V := 0xD50320FF#32)
    (by decide) (by decide +kernel)

private theorem hint_pacia_above :
    classifyFormAbove 104 0xD503211F#32 = some .pacia_aarch64_instrs_integer_pac_pacia_hint ∧
    classifyFormAbove 104 0xD503231F#32 = some .pacia_aarch64_instrs_integer_pac_pacia_hint ∧
    classifyFormAbove 104 0xD503233F#32 = some .pacia_aarch64_instrs_integer_pac_pacia_hint := by
  refine ⟨classifyFormAbove_of_cert (M := 0xFFFFFFFF#32) (V := 0xD503211F#32)
      (by decide) (by decide +kernel),
    classifyFormAbove_of_cert (M := 0xFFFFFFFF#32) (V := 0xD503231F#32)
      (by decide) (by decide +kernel),
    classifyFormAbove_of_cert (M := 0xFFFFFFFF#32) (V := 0xD503233F#32)
      (by decide) (by decide +kernel)⟩

private theorem hint_pacib_above :
    classifyFormAbove 104 0xD503215F#32 = some .pacib_aarch64_instrs_integer_pac_pacib_hint ∧
    classifyFormAbove 104 0xD503235F#32 = some .pacib_aarch64_instrs_integer_pac_pacib_hint ∧
    classifyFormAbove 104 0xD503237F#32 = some .pacib_aarch64_instrs_integer_pac_pacib_hint := by
  refine ⟨classifyFormAbove_of_cert (M := 0xFFFFFFFF#32) (V := 0xD503215F#32)
      (by decide) (by decide +kernel),
    classifyFormAbove_of_cert (M := 0xFFFFFFFF#32) (V := 0xD503235F#32)
      (by decide) (by decide +kernel),
    classifyFormAbove_of_cert (M := 0xFFFFFFFF#32) (V := 0xD503237F#32)
      (by decide) (by decide +kernel)⟩

private theorem msr_xaflag_above :
    classifyFormAbove 703 0xD500403F#32 = some .xaflag_aarch64_instrs_integer_flags_xaflag :=
  classifyFormAbove_of_cert (M := 0xFFFFFFFF#32) (V := 0xD500403F#32)
    (by decide) (by decide +kernel)

private theorem msr_unalloc_none_all :
    ([0#3, 1#3, 2#3] : List (BitVec 3)).all (fun op2 =>
      ([0#4, 1#4, 2#4, 3#4, 4#4, 5#4, 6#4, 7#4, 8#4, 9#4, 10#4, 11#4, 12#4, 13#4, 14#4, 15#4] :
        List (BitVec 4)).all (fun crm =>
        (op2 == 1#3 && crm == 0#4) ||
          certNone 703 0xFFFFFFFF#32
            (IsaWitness.ModelIface.Step.SeeRetryDecode.msrImmWord crm op2))) = true := by
  decide +kernel

private theorem msr_unalloc_none (op2 : BitVec 3) (crm : BitVec 4)
    (hop2 : op2 = 0#3 ∨ op2 = 1#3 ∨ op2 = 2#3) (hne : ¬ (op2 = 1#3 ∧ crm = 0#4)) :
    classifyFormAbove 703
      (IsaWitness.ModelIface.Step.SeeRetryDecode.msrImmWord crm op2) = none := by
  have hop2_mem : op2 ∈ ([0#3, 1#3, 2#3] : List (BitVec 3)) := by
    rcases hop2 with rfl | rfl | rfl <;> decide
  have hcrm_mem : ∀ c : BitVec 4, c ∈ ([0#4, 1#4, 2#4, 3#4, 4#4, 5#4, 6#4, 7#4, 8#4, 9#4, 10#4,
      11#4, 12#4, 13#4, 14#4, 15#4] : List (BitVec 4)) := by decide
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 msr_unalloc_none_all op2 hop2_mem) crm
    (hcrm_mem crm)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
  rcases h1 with h | hcert
  · exact absurd h hne
  · exact classifyFormAbove_none_of_cert (M := 0xFFFFFFFF#32)
      (by change _ &&& BitVec.allOnes 32 = _; exact BitVec.and_allOnes) hcert

private theorem fcvtzs_above {w : BitVec 32} (hw : w &&& 0xBFF8FC00#32 = 0x0F00FC00#32) :
    classifyFormAbove 339 w = some .fmov_advsimd_aarch64_instrs_vector_fp16_movi :=
  classifyFormAbove_of_cert hw (by decide +kernel)

private theorem fcvtzu_none : certNone 341 0xBFF8FC00#32 0x2F00FC00#32 = true := by decide +kernel
private theorem rshrn_none : certNone 744 0xBFF8FC00#32 0x0F008C00#32 = true := by decide +kernel
private theorem sqrshrn_none : certNone 920 0xBFF8FC00#32 0x0F009C00#32 = true := by decide +kernel
private theorem uqrshrn_none : certNone 924 0xBFF8FC00#32 0x2F009C00#32 = true := by decide +kernel
private theorem sqrshrun_none : certNone 928 0xBFF8FC00#32 0x2F008C00#32 = true := by decide +kernel

theorem raiser_target_mem_five {f f' : Form} {w : BitVec 32}
    (hRaiser : f ∈ seeRaiserForms) (hClForm : classifyForm w = some f)
    (hwc : raiserWordCond f w) (hclA : classifyFormAbove f.seeIndex w = some f') :
    f' ∈ retryTargets5 := by
  simp only [seeRaiserForms, List.mem_cons, List.not_mem_nil, or_false] at hRaiser
  rcases hRaiser with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    rw [h] at hwc hclA hClForm
  · change w = 0xD50321BF#32 at hwc; change classifyFormAbove 63 w = _ at hclA
    rw [hwc, autia_above_none] at hclA; cases hclA
  · change w = 0xD50321FF#32 at hwc; change classifyFormAbove 65 w = _ at hclA
    rw [hwc, autib_above_none] at hclA; cases hclA
  · change w ∈ hintSeeWords at hwc; change classifyFormAbove 104 w = _ at hclA
    simp only [hintSeeWords, List.mem_cons, List.not_mem_nil, or_false] at hwc
    rcases hwc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hint_xpac_above] at hclA; rw [← Option.some.inj hclA]; decide
    · rw [hint_pacia_above.1] at hclA; rw [← Option.some.inj hclA]; decide
    · rw [hint_pacib_above.1] at hclA; rw [← Option.some.inj hclA]; decide
    · rw [hint_pacia_above.2.1] at hclA; rw [← Option.some.inj hclA]; decide
    · rw [hint_pacia_above.2.2] at hclA; rw [← Option.some.inj hclA]; decide
    · rw [hint_pacib_above.2.1] at hclA; rw [← Option.some.inj hclA]; decide
    · rw [hint_pacib_above.2.2] at hclA; rw [← Option.some.inj hclA]; decide
  · change w &&& 0xBFF8FC00#32 = 0x0F00FC00#32 at hwc; change classifyFormAbove 339 w = _ at hclA
    rw [fcvtzs_above hwc] at hclA; rw [← Option.some.inj hclA]; decide
  · change w &&& 0xBFF8FC00#32 = 0x2F00FC00#32 at hwc; change classifyFormAbove 341 w = _ at hclA
    rw [classifyFormAbove_none_of_cert hwc fcvtzu_none] at hclA; cases hclA
  · change ∃ (crm : BitVec 4) (op2 : BitVec 3), (op2 = 0#3 ∨ op2 = 1#3 ∨ op2 = 2#3) ∧
      w = IsaWitness.ModelIface.Step.SeeRetryDecode.msrImmWord crm op2 at hwc
    change classifyFormAbove 703 w = _ at hclA
    rcases hwc with ⟨crm, op2, hop2, rfl⟩
    by_cases hxa : op2 = 1#3 ∧ crm = 0#4
    · rcases hxa with ⟨rfl, rfl⟩
      change classifyFormAbove 703 0xD500403F#32 = _ at hclA
      rw [msr_xaflag_above] at hclA; rw [← Option.some.inj hclA]; decide
    · rw [msr_unalloc_none op2 crm hop2 hxa] at hclA; cases hclA
  · change w = 0xD503213F#32 at hwc
    rw [hwc, pacia_word_is_hint] at hClForm; cases hClForm
  · change w = 0xD503217F#32 at hwc
    rw [hwc, pacib_word_is_hint] at hClForm; cases hClForm
  · change w &&& 0xBFF8FC00#32 = 0x0F008C00#32 at hwc; change classifyFormAbove 744 w = _ at hclA
    rw [classifyFormAbove_none_of_cert hwc rshrn_none] at hclA; cases hclA
  · change False at hwc; exact False.elim hwc
  · change False at hwc; exact False.elim hwc
  · change w &&& 0xBFF8FC00#32 = 0x0F009C00#32 at hwc; change classifyFormAbove 920 w = _ at hclA
    rw [classifyFormAbove_none_of_cert hwc sqrshrn_none] at hclA; cases hclA
  · change w &&& 0xBFF8FC00#32 = 0x2F009C00#32 at hwc; change classifyFormAbove 924 w = _ at hclA
    rw [classifyFormAbove_none_of_cert hwc uqrshrn_none] at hclA; cases hclA
  · change w &&& 0xBFF8FC00#32 = 0x2F008C00#32 at hwc; change classifyFormAbove 928 w = _ at hclA
    rw [classifyFormAbove_none_of_cert hwc sqrshrun_none] at hclA; cases hclA

end CertiFFI.Card.Execution.Release.Export.RetryCerts5
end
