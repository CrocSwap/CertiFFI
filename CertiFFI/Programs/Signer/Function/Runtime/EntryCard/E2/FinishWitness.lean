/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.E2.WrapperWitness
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.E2.Finish

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.E2.Witness
open Seal Seal.ProgramWitness Seal.ArchWitness Seal.Evidence Seal.Evidence.Join
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open Canonical (cs)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem finishValid : finishSite.Valid :=
  ⟨by unfold InText; decide +kernel, by unfold InText; decide +kernel, by decide +kernel⟩

def output : Payload := fun i => canonicalByte (args 1 + BitVec.ofNat 64 i.val)

theorem finishJoint (status : BitVec 32) :
    FinishInput wide afterSeal (machine finishSite (args 1) (status.zeroExtend 64))
      status (args 1) output := by
  refine ⟨entry _ _ _ (by decide) finishValid _ (.inr rfl), ⟨rfl,rfl,rfl,rfl,rfl⟩, rfl,
    ⟨⟨1,false,true⟩,rfl,rfl,rfl,rfl⟩, ?_, ?_, by decide +kernel, .inr ?_, ?_⟩
  · change (regs finishSite (args 1) (status.zeroExtend 64))[0].extractLsb' 0 32 = _
    change (status.zeroExtend 64).extractLsb' 0 32 = status
    apply BitVec.eq_of_toNat_eq
    simp
    omega
  · change (regs finishSite (args 1) (status.zeroExtend 64))[1] = _
    rfl
  · change cs.regs.SP_EL0.toNat ≤ (args 1).toNat
    decide +kernel
  · have h : ∀ i : Fin 64, (pageClass (page (args 1 + BitVec.ofNat 64 i.val))).isSome = true :=
      by decide +kernel
    intro i
    exact (bytes _ _ _ _).trans (Canonical.mem (h i))

theorem badStdout :
    ¬ FinishInput wide { afterSeal with discards := fun _ => true }
      (machine finishSite (args 1) 1) 1 (args 1) output := by
  intro bad
  obtain ⟨_, _, _, _, h⟩ := bad.out
  exact Bool.noConfusion (show true = false from h)

end CertiFFI.Programs.Signer.Runtime.EntryCard.E2.Witness
end
