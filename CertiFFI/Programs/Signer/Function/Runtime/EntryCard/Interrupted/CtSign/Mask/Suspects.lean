/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Mask.Fast

/-! The forms that fail the simple check, as an explicit list, and the proof that all others pass. The list
needs no trust: a missing form breaks `forms_ok`, and a form too many can only make a word fail.
To make it again: list the forms of `allForms` with `formOk f = false`. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Mask
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Walk
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

def suspects : List Form := [
  .«autda_aarch64_instrs_integer_pac_autda_dp_1src»,
  .«autdb_aarch64_instrs_integer_pac_autdb_dp_1src»,
  .«autia_aarch64_instrs_integer_pac_autia_dp_1src»,
  .«autia_aarch64_instrs_integer_pac_autia_hint»,
  .«autib_aarch64_instrs_integer_pac_autib_dp_1src»,
  .«autib_aarch64_instrs_integer_pac_autib_hint»,
  .«blra_aarch64_instrs_branch_unconditional_register»,
  .«bra_aarch64_instrs_branch_unconditional_register»,
  .«reta_aarch64_instrs_branch_unconditional_register»,
  .«brk_aarch64_instrs_system_exceptions_debug_breakpoint»,
  .«chkfeat_aarch64_instrs_system_hints»,
  .«csdb_aarch64_instrs_system_hints»,
  .«esb_aarch64_instrs_system_hints»,
  .«hint_aarch64_instrs_system_hints»,
  .«sevl_aarch64_instrs_system_hints»,
  .«wfe_aarch64_instrs_system_hints»,
  .«wfi_aarch64_instrs_system_hints»,
  .«cas_aarch64_instrs_memory_atomicops_cas_single»,
  .«casb_aarch64_instrs_memory_atomicops_cas_single»,
  .«cash_aarch64_instrs_memory_atomicops_cas_single»,
  .«dcps1_aarch64_instrs_system_exceptions_debug_exception»,
  .«dcps2_aarch64_instrs_system_exceptions_debug_exception»,
  .«dcps3_aarch64_instrs_system_exceptions_debug_exception»,
  .«dmb_aarch64_instrs_system_barriers_dmb»,
  .«dsb_aarch64_instrs_system_barriers_dsb»,
  .«dsb_aarch64_instrs_system_barriers_dsb_nxs»,
  .«hlt_aarch64_instrs_system_exceptions_debug_halt»,
  .«isb_aarch64_instrs_system_barriers_isb»,
  .«ld64b_aarch64_instrs_memory_atomicops_ld_acc»,
  .«ldadd_aarch64_instrs_memory_atomicops_ld»,
  .«ldaddb_aarch64_instrs_memory_atomicops_ld»,
  .«ldaddh_aarch64_instrs_memory_atomicops_ld»,
  .«ldclr_aarch64_instrs_memory_atomicops_ld»,
  .«ldclrb_aarch64_instrs_memory_atomicops_ld»,
  .«ldclrh_aarch64_instrs_memory_atomicops_ld»,
  .«ldeor_aarch64_instrs_memory_atomicops_ld»,
  .«ldeorb_aarch64_instrs_memory_atomicops_ld»,
  .«ldeorh_aarch64_instrs_memory_atomicops_ld»,
  .«ldset_aarch64_instrs_memory_atomicops_ld»,
  .«ldsetb_aarch64_instrs_memory_atomicops_ld»,
  .«ldseth_aarch64_instrs_memory_atomicops_ld»,
  .«ldsmax_aarch64_instrs_memory_atomicops_ld»,
  .«ldsmaxb_aarch64_instrs_memory_atomicops_ld»,
  .«ldsmaxh_aarch64_instrs_memory_atomicops_ld»,
  .«ldsmin_aarch64_instrs_memory_atomicops_ld»,
  .«ldsminb_aarch64_instrs_memory_atomicops_ld»,
  .«ldsminh_aarch64_instrs_memory_atomicops_ld»,
  .«ldumax_aarch64_instrs_memory_atomicops_ld»,
  .«ldumaxb_aarch64_instrs_memory_atomicops_ld»,
  .«ldumaxh_aarch64_instrs_memory_atomicops_ld»,
  .«ldumin_aarch64_instrs_memory_atomicops_ld»,
  .«lduminb_aarch64_instrs_memory_atomicops_ld»,
  .«lduminh_aarch64_instrs_memory_atomicops_ld»,
  .«ldaxp_aarch64_instrs_memory_exclusive_pair»,
  .«ldxp_aarch64_instrs_memory_exclusive_pair»,
  .«stlxp_aarch64_instrs_memory_exclusive_pair»,
  .«stxp_aarch64_instrs_memory_exclusive_pair»,
  .«ldaxr_aarch64_instrs_memory_exclusive_single»,
  .«ldaxrb_aarch64_instrs_memory_exclusive_single»,
  .«ldaxrh_aarch64_instrs_memory_exclusive_single»,
  .«ldxr_aarch64_instrs_memory_exclusive_single»,
  .«ldxrb_aarch64_instrs_memory_exclusive_single»,
  .«ldxrh_aarch64_instrs_memory_exclusive_single»,
  .«stlxr_aarch64_instrs_memory_exclusive_single»,
  .«stlxrb_aarch64_instrs_memory_exclusive_single»,
  .«stlxrh_aarch64_instrs_memory_exclusive_single»,
  .«stxr_aarch64_instrs_memory_exclusive_single»,
  .«stxrb_aarch64_instrs_memory_exclusive_single»,
  .«stxrh_aarch64_instrs_memory_exclusive_single»,
  .«ldclrp_aarch64_instrs_memory_atomicops_ld_128_ldclrp»,
  .«ldra_aarch64_instrs_memory_single_general_immediate_signed_pac»,
  .«ldsetp_aarch64_instrs_memory_atomicops_ld_128_ldsetp»,
  .«mrs_aarch64_instrs_system_register_system»,
  .«msr_reg_aarch64_instrs_system_register_system»,
  .«msr_imm_aarch64_instrs_system_register_cpsr»,
  .«pacda_aarch64_instrs_integer_pac_pacda_dp_1src»,
  .«pacdb_aarch64_instrs_integer_pac_pacdb_dp_1src»,
  .«pacga_aarch64_instrs_integer_pac_pacga_dp_2src»,
  .«pacia_aarch64_instrs_integer_pac_pacia_dp_1src»,
  .«pacia_aarch64_instrs_integer_pac_pacia_hint»,
  .«pacib_aarch64_instrs_integer_pac_pacib_dp_1src»,
  .«pacib_aarch64_instrs_integer_pac_pacib_hint»,
  .«sb_aarch64_instrs_system_barriers_sb»,
  .«st64b_aarch64_instrs_memory_atomicops_st_acc_st64b»,
  .«st64bv_aarch64_instrs_memory_atomicops_st_acc_st64bv»,
  .«st64bv0_aarch64_instrs_memory_atomicops_st_acc_st64bv0»,
  .«svc_aarch64_instrs_system_exceptions_runtime_svc»,
  .«swp_aarch64_instrs_memory_atomicops_swp»,
  .«swpb_aarch64_instrs_memory_atomicops_swp»,
  .«swph_aarch64_instrs_memory_atomicops_swp»,
  .«swpp_aarch64_instrs_memory_atomicops_swp_128»,
  .«sys_aarch64_instrs_system_sysops»,
  .«sysl_aarch64_instrs_system_sysops»,
  .«sysp_aarch64_instrs_system_sysops_128»,
  .«wfet_aarch64_instrs_system_sysinstwithreg_wfet»,
  .«wfit_aarch64_instrs_system_sysinstwithreg_wfit»,
  .«xpac_aarch64_instrs_integer_pac_strip_dp_1src»,
  .«xpac_aarch64_instrs_integer_pac_strip_hint»]

private theorem part0 : (((allForms.drop 0).take 393).all fun f => formOk f || decide (f ∈ suspects)) = true := by decide +kernel
private theorem part1 : (((allForms.drop 393).take 393).all fun f => formOk f || decide (f ∈ suspects)) = true := by decide +kernel

theorem forms_ok : (allForms.all fun f => formOk f || decide (f ∈ suspects)) = true := by
  refine List.all_eq_true.mpr fun f mem => ?_
  obtain ⟨n, lt, eq⟩ := List.mem_iff_getElem.mp mem
  have len : allForms.length = 786 := by decide +kernel
  have hit : ∀ k, k * 393 ≤ n → n < k * 393 + 393 →
      f ∈ (allForms.drop (k * 393)).take 393 := by
    intro k lo hi
    refine List.mem_iff_getElem.mpr ⟨n - k * 393, by simp; omega, ?_⟩
    simp only [List.getElem_take, List.getElem_drop]
    simpa [Nat.add_sub_cancel' lo] using eq
  have cases : (0 * 393 ≤ n ∧ n < 0 * 393 + 393) ∨ (1 * 393 ≤ n ∧ n < 1 * 393 + 393) := by omega
  rcases cases with ⟨a, b⟩ | ⟨a, b⟩
  · exact List.all_eq_true.mp part0 f (hit 0 a b)
  · exact List.all_eq_true.mp part1 f (hit 1 a b)

/-- The fast check of one word: a system word with its own lemma, or no suspect form. -/
def wordQuick (w : BitVec 32) : Bool := systemOps.any (fun o => o.word == w) || quick suspects w

theorem wordQuick_keeps {w : BitVec 32} (ok : wordQuick w = true) : WordKeeps w := by
  rcases Bool.or_eq_true_iff.mp ok with h | h
  · exact wordOk_keeps (Bool.or_eq_true_iff.mpr (Or.inl h))
  · exact ordinary_keeps (quick_ordinary forms_ok h)

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Mask
