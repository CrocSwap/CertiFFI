/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Memory.Translation.Scope357.Cases

open IsaWitness.Release.Export.Memory.Translation.Scope357 (Scoped safe_call safe_cases safe_eod)
@[expose] public noncomputable section
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Forms.Impl IsaWitness.Forms.System.Missing11
namespace CertiFFI.Card.Execution.Memory.Translation.Scope357
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

theorem mrs_key (x : Mrs.Fields) (h : WordOK357S (Mrs.encode x)) :
    read357S (2 + x.o0.toNat : Nat) x.op1.toNat x.crn.toNat x.crm.toNat x.op2.toNat := by
  have e : Mrs.encode x &&& 0xfff00000#32 = 0xd5300000#32 := by
    unfold Mrs.encode
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_append]
    iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have k := h.2.1 e
  unfold regFields357S at k
  have e0 : (Mrs.encode x).extractLsb' 19 1 = x.o0 := by
    unfold Mrs.encode
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have e1 : (Mrs.encode x).extractLsb' 16 3 = x.op1 := by
    unfold Mrs.encode
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have e2 : (Mrs.encode x).extractLsb' 12 4 = x.crn := by
    unfold Mrs.encode
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have e3 : (Mrs.encode x).extractLsb' 8 4 = x.crm := by
    unfold Mrs.encode
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have e4 : (Mrs.encode x).extractLsb' 5 3 = x.op2 := by
    unfold Mrs.encode
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rw [e0, e1, e2, e3, e4] at k
  exact k

theorem mrs_scoped : Scoped Mrs.data := by
  refine safe_cases Mrs.body _ _ Mrs.encode ?_
  intro b x h
  have key := mrs_key x h
  refine safe_eod b (safe_call (fun _ => ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩) ?_)
  intro _
  exact safe_call (fun _ => ⟨⟨⟨trivial, trivial⟩, key.1⟩, key.2⟩) (fun _ _ => trivial)

theorem msr_key (x : Msr.Fields) (h : WordOK357S (Msr.encode x)) :
    write357S (2 + x.o0.toNat : Nat) x.op1.toNat x.crn.toNat x.crm.toNat x.op2.toNat := by
  have e : Msr.encode x &&& 0xfff00000#32 = 0xd5100000#32 := by
    unfold Msr.encode
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_append]
    iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have k := h.2.2 e
  unfold regFields357S at k
  have e0 : (Msr.encode x).extractLsb' 19 1 = x.o0 := by
    unfold Msr.encode
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have e1 : (Msr.encode x).extractLsb' 16 3 = x.op1 := by
    unfold Msr.encode
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have e2 : (Msr.encode x).extractLsb' 12 4 = x.crn := by
    unfold Msr.encode
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have e3 : (Msr.encode x).extractLsb' 8 4 = x.crm := by
    unfold Msr.encode
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have e4 : (Msr.encode x).extractLsb' 5 3 = x.op2 := by
    unfold Msr.encode
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rw [e0, e1, e2, e3, e4] at k
  exact k

theorem msr_scoped : Scoped Msr.data := by
  refine safe_cases Msr.body _ _ Msr.encode ?_
  intro b x h
  have key := msr_key x h
  refine safe_eod b (safe_call (fun _ => ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩) ?_)
  intro _
  exact safe_call (fun _ => ⟨⟨⟨trivial, trivial⟩, key⟩, trivial⟩) (fun _ _ => trivial)

end CertiFFI.Card.Execution.Memory.Translation.Scope357
