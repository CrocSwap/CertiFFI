/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.SignedCall
public import CertiFFI.Card.Entry.CallSafety.WorksVectorSigned

/-! Which instructions a function may have that uses vector registers and signs its return address: only those whose decoding is known and
which leave the signing key alone -/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Release.Export.FormInventory (fullInventory)
open IsaWitness.Release.Export.Walk (candidates)
open CertiFFI.Card.Walk CertiFFI.Card.Entry.CallSafety
open SignedCall
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
namespace CertiFFI.Card.Entry.CallSafety.VectorKeys

/-- Require an actual decode. Select hints by exact word because the first
    pass can be a generic HINT. Use the scalar key check on every accepted word. -/
def known (w : BitVec 32) : Bool :=
  match classify fullInventory w with
  | none => false
  | some d =>
    decide (w ∈ [0xd503201f, 0xd503245f, 0xd503233f, 0xd50323bf]) ||
    decide (d.form.name ∈ [
      "decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate",
      "decode_orr_log_shift_aarch64_instrs_integer_logical_shiftedreg",
      "decode_movz_aarch64_instrs_integer_ins_ext_insert_movewide",
      "decode_ret_aarch64_instrs_branch_unconditional_register",
      "decode_bl_aarch64_instrs_branch_unconditional_immediate",
      "decode_stp_gen_aarch64_instrs_memory_pair_general_pre_idx",
      "decode_ldp_gen_aarch64_instrs_memory_pair_general_post_idx",
      "decode_ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned",
      "decode_str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned",
      "decode_ldur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal",
      "decode_stur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal",
      "decode_ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset",
      "decode_stp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset",
      "decode_movi_advsimd_aarch64_instrs_vector_logical",
      "decode_add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd"])

def check (w : BitVec 32) : Bool := known w && Pac.keyCheck w

theorem sound {w : BitVec 32} (h : check w = true) : Pac.KeyOk w :=
  Pac.keyOk_of_check (Bool.and_eq_true_iff.mp h).2

theorem noForm {w : BitVec 32} (h : classify fullInventory w = none) : check w = false := by
  simp [check, known, h]

def code (c : Claim.Code) : Bool :=
  (List.range c.text.count).all fun i =>
    c.text.words i == (c.text.op i).encode && check (c.text.op i).encode

def allCodes (cs : List Claim.Code) : Bool := cs.all code

theorem atIndex {c : Claim.Code} (h : code c = true) {i : Nat} (hi : i < c.text.count) :
    check (c.text.op i).encode = true :=
  (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))).2

theorem toScalar {cs : List Claim.Code} (h : allCodes cs = true) : allKeysOk cs = true := by
  refine List.all_eq_true.mpr fun c hc => List.all_eq_true.mpr fun i hi => ?_
  exact (Bool.and_eq_true_iff.mp (atIndex (List.all_eq_true.mp h c hc) (List.mem_range.mp hi))).2


/-- MSR APIAKeyLo_EL1, X0; an unallocated word; FADD V0.4S,V1.4S,V2.4S; TBL. -/
theorem refused : check 0xd5182100 = false ∧ check 0xffffffff = false ∧ check 0x4e22d420 = false ∧ check 0x4e023820 = false := by decide +kernel

theorem transfers :
    [0x3dc00000, 0x3d800000, 0x3cc00000, 0x3c800000, 0xad400000, 0xad000000,
     0x4f000421, 0x4ea18400].all check = true := by decide +kernel

end CertiFFI.Card.Entry.CallSafety.VectorKeys
end
