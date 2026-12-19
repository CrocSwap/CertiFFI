/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.CheckedProfileFamilies
public import CertiFFI.Card.Execution.Release.Export.CheckedFaultFamilies
public import CertiFFI.Card.Execution.Release.Export.CheckedFpFamilies
public import CertiFFI.Card.Execution.Release.Export.IntegerCases
public import IsaWitness.Cycle.Export.UserSimdStructL5A

@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Std IsaWitness.Forms.Impl.Forms
open IsaWitness.Cycle.Proof.User.Lanes
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry CertiFFI.Card.Execution.Release.Export.Profile
open IsaWitness.Release.Export.UserAccess CertiFFI.Card.Execution.Release.Export.Access CertiFFI.Card.Execution.Release.Export.Faults
namespace CertiFFI.Card.Execution.Memory.Lanes
set_option autoImplicit false

def formsLiteral : List Form :=
  [LoadStore.LdrLit.form,
   LoadStore.LdrswLit.form,
   LoadStore.PrfmLit.form,
   LoadStore.Rprfm.form,
   LoadStore.PrfmReg.form,
   LoadStore.Prfum.form,
   LoadStore.PrfmImm.form,
   LoadStore.Ldra.form]

def formsPacOrder : List Form :=
  [IntegerPac.Autda.form,
   IntegerPac.Autdb.form,
   IntegerPac.Autia.form,
   IntegerPac.Autib.form,
   IntegerPac.Pacda.form,
   IntegerPac.Pacdb.form,
   IntegerPac.Pacia.form,
   IntegerPac.Pacib.form,
   IntegerPac.Pacga.form,
   IntegerPac.Xpac.form,
   Sve.Cntd.form]

def formsGprPairs : List Form :=
  [
   LoadStore.Ldnp.form,
   LoadStore.Stnp.form,
   LoadStore.LdpOffset.form,
   LoadStore.LdpPost.form,
   LoadStore.LdpPre.form,
   LoadStore.LdpswOffset.form,
   LoadStore.LdpswPost.form,
   LoadStore.LdpswPre.form,
   LoadStore.StpOffset.form,
   LoadStore.StpPost.form,
   LoadStore.StpPre.form]

def formsSimdPairs : List Form :=
  [
   SimdFpPair.Ldnp.form,
   SimdFpPair.Stnp.form,
   SimdFpPair.LdpOffset.form,
   SimdFpPair.LdpPost.form,
   SimdFpPair.LdpPre.form,
   SimdFpPair.StpOffset.form,
   SimdFpPair.StpPost.form,
   SimdFpPair.StpPre.form]

def formsSimdSingles : List Form :=
  [SimdFpImmediate.LdrPost.form,
   SimdFpImmediate.LdrPre.form,
   SimdFpImmediate.StrPost.form,
   SimdFpImmediate.StrPre.form,
   SimdFpImmediate.Ldur.form,
   SimdFpImmediate.Stur.form,
   SimdFpUnsigned.Ldr.form,
   SimdFpUnsigned.Str.form,
   SimdFpRegister.Ldr.form,
   SimdFpRegister.Str.form,
   SimdFpLiteral.form,
   SimdFpOrdered.Ldapur.form,
   SimdFpOrdered.Stlur.form]

def formsGprSingles : List Form :=
  [
   LoadStore.LdrReg.form,
   LoadStore.LdrbReg.form,
   LoadStore.LdrhReg.form,
   LoadStore.LdrsbReg.form,
   LoadStore.LdrshReg.form,
   LoadStore.LdrswReg.form,
   LoadStore.StrReg.form,
   LoadStore.StrbReg.form,
   LoadStore.StrhReg.form,
   LoadStore.LdrImmPost.form,
   LoadStore.LdrImmPre.form,
   LoadStore.LdrbImmPost.form,
   LoadStore.LdrbImmPre.form,
   LoadStore.LdrhImmPost.form,
   LoadStore.LdrhImmPre.form,
   LoadStore.LdrsbImmPost.form,
   LoadStore.LdrsbImmPre.form,
   LoadStore.LdrshImmPost.form,
   LoadStore.LdrshImmPre.form,
   LoadStore.LdrswImmPost.form,
   LoadStore.LdrswImmPre.form,
   LoadStore.StrImmPost.form,
   LoadStore.StrImmPre.form,
   LoadStore.StrbImmPost.form,
   LoadStore.StrbImmPre.form,
   LoadStore.StrhImmPost.form,
   LoadStore.StrhImmPre.form,
   LoadStore.LdrImmU.form,
   LoadStore.LdrbImmU.form,
   LoadStore.LdrhImmU.form,
   LoadStore.LdrsbImmU.form,
   LoadStore.LdrshImmU.form,
   LoadStore.LdrswImmU.form,
   LoadStore.StrImmU.form,
   LoadStore.StrbImmU.form,
   LoadStore.StrhImmU.form,
   LoadStore.Ldur.form,
   LoadStore.Ldurb.form,
   LoadStore.Ldurh.form,
   LoadStore.Ldursb.form,
   LoadStore.Ldursh.form,
   LoadStore.Ldursw.form,
   LoadStore.Stur.form,
   LoadStore.Sturb.form,
   LoadStore.Sturh.form,
   LoadStore.Ldtr.form,
   LoadStore.Ldtrb.form,
   LoadStore.Ldtrh.form,
   LoadStore.Ldtrsb.form,
   LoadStore.Ldtrsh.form,
   LoadStore.Ldtrsw.form,
   LoadStore.Sttr.form,
   LoadStore.Sttrb.form,
   LoadStore.Sttrh.form]

def formsStructureLane : List Form :=
  [
   SimdStructure.Ld1Lane.form,
   SimdStructure.Ld1LanePost.form,
   SimdStructure.Ld1Replicate.form,
   SimdStructure.Ld1ReplicatePost.form,
   SimdStructure.St1Lane.form,
   SimdStructure.St1LanePost.form,
   SimdStructure.St2Lane.form,
   SimdStructure.St2LanePost.form,
   SimdStructure.St3Lane.form,
   SimdStructure.St3LanePost.form,
   SimdStructure.St4Lane.form,
   SimdStructure.St4LanePost.form]

def formsStructureStores : List Form :=
  [
   SimdStructure.St1.form,
   SimdStructure.St2.form,
   SimdStructure.St3.form,
   SimdStructure.St4.form,
   SimdStructure.St1MultiplePost.form,
   SimdStructure.St2MultiplePost.form,
   SimdStructure.St3MultiplePost.form,
   SimdStructure.St4MultiplePost.form]

def formsWide : List Form :=
  [
   LoadStore.Ld64b.form,
   LoadStore.St64b.form,
   LoadStore.St64bv.form,
   LoadStore.St64bv0.form]

def formsBranch : List Form :=
  [
   Branch.B.form,
   Branch.BL.form,
   Branch.BLR.form,
   Branch.BR.form,
   Branch.RET.form,
   Branch.BCond.form,
   Branch.CBNZ.form,
   Branch.CBZ.form,
   Branch.TBNZ.form,
   Branch.TBZ.form,
   Branch.BCCond.form,
   Branch.GCSB.form,
   Branch.BTI.form,
   Branch.DRPS.form,
   Branch.ERET.form,
   Branch.ERETA.form,
   Branch.BLRA.form,
   Branch.BRA.form,
   Branch.RETA.form]

def formsExclPair : List Form := [
   LoadStore.Exclusive.LDXP.form,
   LoadStore.Exclusive.LDAXP.form]

def formsSaturating0 : List Form :=
  [VectorArithmetic.SqrdmlahScalar.form,
   VectorArithmetic.SqrdmlahVector.form,
   VectorArithmetic.SqrdmlshScalar.form,
   VectorArithmetic.SqrdmlshVector.form,
   VectorArithmetic.SqdmulhScalar.form,
   VectorArithmetic.SqdmulhVector.form,
   VectorArithmetic.SqrdmulhScalar.form,
   VectorArithmetic.SqrdmulhVector.form,
   VectorArithmetic.SqaddScalar.form,
   VectorArithmetic.SqaddVector.form,
   VectorArithmetic.UqaddScalar.form,
   VectorArithmetic.UqaddVector.form,
   VectorArithmetic.SuqaddScalar.form,
   VectorArithmetic.SuqaddVector.form,
   VectorArithmetic.UsqaddScalar.form,
   VectorArithmetic.UsqaddVector.form,
   VectorArithmetic.SqabsScalar.form,
   VectorArithmetic.SqabsVector.form,
   VectorArithmetic.SqnegScalar.form,
   VectorArithmetic.SqnegVector.form,
   VectorArithmetic.SqsubScalar.form]

def formsSaturating1 : List Form :=
  [VectorArithmetic.SqsubVector.form,
   VectorArithmetic.UqsubScalar.form,
   VectorArithmetic.UqsubVector.form,
   VectorArithmetic.SqrshlScalar.form,
   VectorArithmetic.SqrshlVector.form,
   VectorArithmetic.SqshlScalar.form,
   VectorArithmetic.SqshlVector.form,
   VectorArithmetic.SrshlScalar.form,
   VectorArithmetic.SrshlVector.form,
   VectorArithmetic.SshlScalar.form,
   VectorArithmetic.SshlVector.form,
   VectorArithmetic.UqrshlScalar.form,
   VectorArithmetic.UqrshlVector.form,
   VectorArithmetic.UqshlScalar.form,
   VectorArithmetic.UqshlVector.form,
   VectorArithmetic.UrshlScalar.form,
   VectorArithmetic.UrshlVector.form,
   VectorArithmetic.UshlScalar.form,
   VectorArithmetic.SqshlImmediateScalar.form,
   VectorArithmetic.SqshlImmediateVector.form,
   VectorArithmetic.SqshluImmediateScalar.form]

def formsSaturating2 : List Form :=
  [VectorArithmetic.SqshluImmediateVector.form,
   VectorArithmetic.UqshlImmediateScalar.form,
   VectorArithmetic.UqshlImmediateVector.form,
   VectorArithmetic.SqdmulhElementScalar.form,
   VectorArithmetic.SqdmulhElementVector.form,
   VectorArithmetic.SqrdmulhElementScalar.form,
   VectorArithmetic.SqrdmulhElementVector.form,
   VectorArithmetic.SqrdmlahElementScalar.form,
   VectorArithmetic.SqrdmlahElementVector.form,
   VectorArithmetic.SqrdmlshElementScalar.form,
   VectorArithmetic.SqrdmlshElementVector.form,
   VectorArithmetic.SqdmullScalar.form,
   VectorArithmetic.SqdmullVector.form,
   VectorArithmetic.SqdmlalScalar.form,
   VectorArithmetic.SqdmlalVector.form,
   VectorArithmetic.SqdmlslScalar.form,
   VectorArithmetic.SqdmlslVector.form,
   VectorArithmetic.SqdmullIndexedScalar.form,
   VectorArithmetic.SqdmullIndexedVector.form,
   VectorArithmetic.SqdmlalIndexedScalar.form,
   VectorArithmetic.SqdmlalIndexedVector.form]

def formsSaturating3 : List Form :=
  [VectorArithmetic.SqdmlslIndexedScalar.form,
   VectorArithmetic.SqdmlslIndexedVector.form,
   VectorArithmetic.SqrshrnScalar.form,
   VectorArithmetic.SqrshrnVector.form,
   VectorArithmetic.SqrshrunScalar.form,
   VectorArithmetic.SqrshrunVector.form,
   VectorArithmetic.SqshrnScalar.form,
   VectorArithmetic.SqshrnVector.form,
   VectorArithmetic.SqshrunScalar.form,
   VectorArithmetic.SqshrunVector.form,
   VectorArithmetic.SqxtnScalar.form,
   VectorArithmetic.SqxtnVector.form,
   VectorArithmetic.SqxtunScalar.form,
   VectorArithmetic.SqxtunVector.form,
   VectorArithmetic.UqrshrnScalar.form,
   VectorArithmetic.UqrshrnVector.form,
   VectorArithmetic.UqshrnScalar.form,
   VectorArithmetic.UqshrnVector.form,
   VectorArithmetic.UqxtnScalar.form,
   VectorArithmetic.UqxtnVector.form]

def formsCensusFamilies : List Form :=
  formsLiteral ++
  formsPacOrder ++
  formsGprPairs ++
  formsSimdPairs ++
  formsSimdSingles ++
  formsGprSingles ++
  formsStructureLane ++
  formsStructureStores ++
  formsWide

def residualOther : List Form :=
  [.«autia_aarch64_instrs_integer_pac_autia_hint»,
   .«autib_aarch64_instrs_integer_pac_autib_hint»,
   .«brk_aarch64_instrs_system_exceptions_debug_breakpoint»,
   .«chkfeat_aarch64_instrs_system_hints»,
   .«clrbhb_aarch64_instrs_system_hints»,
   .«csdb_aarch64_instrs_system_hints»,
   .«dgh_aarch64_instrs_system_hints»,
   .«esb_aarch64_instrs_system_hints»,
   .«hint_aarch64_instrs_system_hints»,
   .«nop_aarch64_instrs_system_hints»,
   .«psb_aarch64_instrs_system_hints»,
   .«sev_aarch64_instrs_system_hints»,
   .«sevl_aarch64_instrs_system_hints»,
   .«tsb_aarch64_instrs_system_hints»,
   .«wfe_aarch64_instrs_system_hints»,
   .«wfi_aarch64_instrs_system_hints»,
   .«yield_aarch64_instrs_system_hints»,
   .«dcps1_aarch64_instrs_system_exceptions_debug_exception»,
   .«dcps2_aarch64_instrs_system_exceptions_debug_exception»,
   .«dcps3_aarch64_instrs_system_exceptions_debug_exception»,
   .«dmb_aarch64_instrs_system_barriers_dmb»,
   .«dsb_aarch64_instrs_system_barriers_dsb»,
   .«dsb_aarch64_instrs_system_barriers_dsb_nxs»,
   .«hlt_aarch64_instrs_system_exceptions_debug_halt»,
   .«hvc_aarch64_instrs_system_exceptions_runtime_hvc»,
   .«isb_aarch64_instrs_system_barriers_isb»,
   .«mrs_aarch64_instrs_system_register_system»,
   .«msr_reg_aarch64_instrs_system_register_system»,
   .«msr_imm_aarch64_instrs_system_register_cpsr»,
   .«pacia_aarch64_instrs_integer_pac_pacia_hint»,
   .«pacib_aarch64_instrs_integer_pac_pacib_hint»,
   .«sb_aarch64_instrs_system_barriers_sb»,
   .«smc_aarch64_instrs_system_exceptions_runtime_smc»,
   .«svc_aarch64_instrs_system_exceptions_runtime_svc»,
   .«sys_aarch64_instrs_system_sysops»,
   .«sysl_aarch64_instrs_system_sysops»,
   .«sysp_aarch64_instrs_system_sysops_128»,
   .«udf_perm_undef_aarch64_instrs_udf»,
   .«wfet_aarch64_instrs_system_sysinstwithreg_wfet»,
   .«wfit_aarch64_instrs_system_sysinstwithreg_wfit»,
   .«xpac_aarch64_instrs_integer_pac_strip_hint»]


def unsupported : List Form := [.fsqrt_float_aarch64_instrs_float_arithmetic_unary]

def residualForms : List Form := residualOther ++ formsBranch ++ formsStructureLoads

def checkedUnion : List Form :=
  formsCensusFamilies ++ formsProfileFamilies ++ formsFaultFamilies ++ integerForms ++
    formsFpFamilies ++ formsSaturating0 ++ formsSaturating1 ++ formsSaturating2 ++ formsSaturating3
      ++ formsExclPair

def maskOf : List Nat → Nat
  | [] => 0
  | j :: l => maskOf l ||| 2 ^ j

theorem mem_of_testBit_maskOf : ∀ (l : List Nat) (i : Nat), (maskOf l).testBit i = true → i ∈ l
  | [], i, h => by simp [maskOf] at h
  | j :: l, i, h => by
    simp only [maskOf, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | rfl
    · exact List.mem_cons.2 (Or.inr (mem_of_testBit_maskOf l i h))
    · exact List.mem_cons.2 (Or.inl rfl)

-- CORE: one linear pass computes the mask of all 786 constructor indices.
private theorem cover_mask :
    maskOf ((checkedUnion ++ residualForms ++ unsupported).map Form.ctorIdx) = 2 ^ 786 - 1 := by
  decide +kernel

set_option exponentiation.threshold 800 in
theorem checkedTable_cover (f : Form) : f ∈ checkedUnion ∨ f ∈ residualForms ∨ f ∈ unsupported := by
  have hb : (maskOf ((checkedUnion ++ residualForms ++ unsupported).map Form.ctorIdx)).testBit
      f.ctorIdx = true := by
    rw [cover_mask, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by cases f <;> decide)
  obtain ⟨g, hg, he⟩ := List.mem_map.1 (mem_of_testBit_maskOf _ _ hb)
  have hgf : g = f := by rw [← Form.ofNat_ctorIdx g, he, Form.ofNat_ctorIdx]
  subst hgf
  simpa only [List.mem_append, or_assoc] using hg

theorem checkedTable (f : Form) (h : f ∉ unsupported) : f ∈ checkedUnion ∨ f ∈ residualForms :=
  (checkedTable_cover f).imp_right fun r => r.resolve_right h


theorem unsupported_none : ∀ f ∈ unsupported, fullInventory f = none := by
  decide +kernel

theorem other_forms {f : Form} {w : FormWitness f} (canon : fullInventory f = some w)
    (outside : f ∉ residualOther) (ordinary : f ∉ formsStructureLoads) :
    f ∈ formsCensusFamilies ∨ f ∈ formsProfileFamilies ∨ f ∈ formsFaultFamilies ∨
    f ∈ integerForms ∨ f ∈ formsFpFamilies ∨ f ∈ formsSaturating0 ∨ f ∈ formsSaturating1 ∨
    f ∈ formsSaturating2 ∨ f ∈ formsSaturating3 ∨ f ∈ formsExclPair ∨ f ∈ formsBranch := by
  have supported : f ∉ unsupported := by
    intro bad
    rw [unsupported_none _ bad] at canon
    contradiction
  have both : f ∈ checkedUnion ∨ f ∈ formsBranch := by
    rcases checkedTable f supported with hy | hy
    · exact .inl hy
    · simp only [residualForms, List.mem_append] at hy
      exact .inr ((hy.resolve_right ordinary).resolve_left outside)
  simpa only [checkedUnion, List.mem_append, or_assoc] using both

theorem residualOther_length : residualOther.length = 41 := by decide +kernel
theorem checkedUnion_length : checkedUnion.length = 705 := by decide +kernel
end CertiFFI.Card.Execution.Memory.Lanes
