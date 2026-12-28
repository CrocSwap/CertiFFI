/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.MultBudget

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.EC
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open OSWitness.Machine KitMem
set_option autoImplicit false
set_option maxHeartbeats 800000
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms

open Gen
variable {E : Env} {b : BitVec 64}

/-- The initial table pointer depends only on the compiled address-loading pair. -/
def tableAddress (b : BitVec 64) : BitVec 64 :=
  (CtTableSelectBlocks.b0_g_5 b (Vector.replicate 31 0#64) 0#64 none (fun _ => none))[21]

private theorem lowPC (good : E.Safe) {pc : BitVec 64} (h : ∃ w, E.code pc w) :
    pc.toNat < 2^55 := by
  obtain ⟨w,hw⟩ := h
  have := good.low pc w hw
  omega

theorem tableBinding (good : E.Safe) (code : CtTableSelectBlocks.CodeAt E b) :
    TableBinding b (tableAddress b) := by
  constructor
  · intro s
    unfold tableAddress CtTableSelectBlocks.b0_g_5
    rw [getElem_setIfInBounds_eq _ (by decide),getElem_setIfInBounds_eq _ (by decide),
      addImm_gpr_val _ _ _ _ _ _ (by decide),addImm_gpr_val _ _ _ _ _ _ (by decide)]
    unfold CtTableSelectBlocks.b0_g_4
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide),
      getElem_setIfInBounds_eq' _ (by decide) (by decide)]
    unfold IsaWitness.Release.Export.KitL1.addrRelU snapRegs; rfl
  · rw [Table.destination,CtTableSelectBlocks.pcAt,BitVec.add_assoc]
    exact lowPC good (code.2 15 (by decide))

theorem multBranches (good : E.Safe) (code : CtEcmultBlocks.CodeAt E b) : MultBranches b := by
  constructor
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl <;> rw [Table.destination,CtEcmultBlocks.pcAt,BitVec.add_assoc]
  · exact lowPC good (code.2 18 (by decide))
  · exact lowPC good (code.2 35 (by decide))
  · exact lowPC good (code.2 52 (by decide))
  · exact lowPC good (code.2 69 (by decide))

theorem genBranches (good : E.Safe) (code : CtEcmultGenBlocks.CodeAt E b) : GenBranches b := by
  constructor
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl <;> rw [Table.destination,CtEcmultGenBlocks.pcAt,BitVec.add_assoc]
  · exact lowPC good (code.2 16 (by decide))
  · exact lowPC good (code.2 41 (by decide))
  · exact lowPC good (code.2 66 (by decide))
  · exact lowPC good (code.2 91 (by decide))

end CertiFFI.Programs.Signer.Function.CTKernel.EC
end
