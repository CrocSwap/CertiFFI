/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Memory.Translation.Scope357.BitsDefs
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Cycle.Interface.S3.Scope
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.Forms.Export.EsbFormOk

open IsaWitness.Release.Export.Memory.Translation.Scope357 (SysPrefix)
@[expose] public noncomputable section
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Forms.Impl IsaWitness.Forms.System.Missing11
namespace CertiFFI.Card.Execution.Memory.Translation.Scope357
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

private theorem crn_of (k : BitVec 13) (op1 : BitVec 3) (crn crm : BitVec 4) (op2 : BitVec 3) (rt
      : BitVec 5) :
    (k +++ op1 +++ crn +++ crm +++ op2 +++ rt).extractLsb' 12 4 = crn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem bit19 (op1 : BitVec 3) (crn crm : BitVec 4) (op2 : BitVec 3) (rt : BitVec 5) (k :
      BitVec 13)
    (hk : SysPrefix k) : (k +++ op1 +++ crn +++ crm +++ op2 +++ rt).extractLsb' 19 1 = 1#1 := by
  rcases hk with rfl | rfl | rfl <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega

private theorem top10 (op1 : BitVec 3) (crn crm : BitVec 4) (op2 : BitVec 3) (rt : BitVec 5) (k :
      BitVec 13)
    (hk : SysPrefix k) :
    ((k +++ op1 +++ crn +++ crm +++ op2 +++ rt) &&& 0xFFC00000#32 == 0xD5000000#32 ||
      (k +++ op1 +++ crn +++ crm +++ op2 +++ rt) &&& 0xFFC00000#32 == 0xD5400000#32) = true := by
  have h : (k +++ op1 +++ crn +++ crm +++ op2 +++ rt) &&& 0xFFC00000#32 = 0xD5000000#32 ∨
      (k +++ op1 +++ crn +++ crm +++ op2 +++ rt) &&& 0xFFC00000#32 = 0xD5400000#32 := by
    rcases hk with rfl | rfl | rfl
    · left
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_append]
      iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
      omega
    · left
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_append]
      iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
      omega
    · right
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_append]
      iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
      omega
  rcases h with h | h <;> simp [h]

/-- **`ImpDefSysWord` on a system word is the `CRn` test.** -/
theorem impDefSysWord_sys (k : BitVec 13) (hk : SysPrefix k) (op1 : BitVec 3) (crn crm : BitVec 4)
      (op2 : BitVec 3)
    (rt : BitVec 5) : ImpDefSysWord (k +++ op1 +++ crn +++ crm +++ op2 +++ rt) = (crn == 11#4 ||
      crn == 15#4) := by
  unfold ImpDefSysWord
  rw [top10 op1 crn crm op2 rt k hk, bit19 op1 crn crm op2 rt k hk, crn_of]
  rfl

/-- **A DC GVA / GZVA SYS word is a `SysTagZeroWord`.** -/
theorem sysTagZeroWord_sys (op1 : BitVec 3) (crn crm : BitVec 4) (op2 : BitVec 3) (rt : BitVec 5)
    (h : (op1 == 3#3 && crn == 7#4 && crm == 4#4 && (op2 == 3#3 || op2 == 4#3)) = true) :
    SysTagZeroWord (6817#13 +++ op1 +++ crn +++ crm +++ op2 +++ rt) = true := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h2 | h2⟩ := h <;> subst h2 <;> unfold SysTagZeroWord
  · have e : (6817#13 +++ 3#3 +++ 7#4 +++ 4#4 +++ 3#3 +++ rt) &&& 0xFFFFFFE0#32 = 0xD50B7460#32 :=
      by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_append]
      iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
      omega
    rw [e]; rfl
  · have e : (6817#13 +++ 3#3 +++ 7#4 +++ 4#4 +++ 4#3 +++ rt) &&& 0xFFFFFFE0#32 = 0xD50B7480#32 :=
      by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_append]
      iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
      omega
    rw [e]; rfl

/-- **An LDXP / LDAXP word with `sz = 1` and `Rt = Rt2` is an `LdxpOverlap128Word`.** -/
theorem ldxpOverlap128Word_pair (k : BitVec 15) (hk : k = 4350#15 ∨ k = 4351#15) (Rn Rt : BitVec
      5) :
    LdxpOverlap128Word (1#1 +++ 1#1 +++ k +++ Rt +++ Rn +++ Rt) = true := by
  unfold LdxpOverlap128Word
  have e0 : (1#1 +++ 1#1 +++ k +++ Rt +++ Rn +++ Rt).extractLsb' 0 5 = Rt := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have e10 : (1#1 +++ 1#1 +++ k +++ Rt +++ Rn +++ Rt).extractLsb' 10 5 = Rt := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have em : (1#1 +++ 1#1 +++ k +++ Rt +++ Rn +++ Rt) &&& 0xFFFF0000#32 = 0xC87F0000#32 := by
    rcases hk with rfl | rfl <;>
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_append]
      iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
      omega
  rw [e0, e10, em]; simp

end CertiFFI.Card.Execution.Memory.Translation.Scope357
