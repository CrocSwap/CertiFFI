/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Defs
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Route.Finish
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Route.EndpointProof

public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open Seal Seal.ProgramWitness Seal.ArchWitness Seal.Evidence Seal.Evidence.Join
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private theorem link : Places.p585.gpr[30].toNat % 4 = 0 := by decide +kernel

/-- Inhabit all entry hypotheses on the same state. The generated route
supplies one input only. The universal card does not require this route. -/
theorem entryWitness : ∃ r e k s, XL r e k s := by
  obtain ⟨_,s,_,_,_,visit,pc,enc⟩ := Places.journey
  have ep := Places.finalEndpoint
  obtain ⟨level,pending,sys,quiet,a,b,c,d,e,f,g,h,ent⟩ :=
    entryFactsAtGoal visit pc enc ep
  have proc := joint.2.1
  have flags : readLE (userMem s) (record.rseqArea + 16) 4 = some 0 := by
    have bytes : ∀ i : Fin 4, let v := ProcessChecks.base + 16 + BitVec.ofNat 64 i.val;
                               (pageClass (page v)).isSome ∧ Places.m585 v = 0 := by decide +kernel
    apply ProcessChecks.zeroRead
    intro i hi
    exact (atByte visit (bytes ⟨i,hi⟩).1).trans (congrArg some (bytes ⟨i,hi⟩).2)
  have env : Environment record (SignerFootprint record) kernel s :=
    ⟨level,pending,proc.policy.1,proc.policy.2.2.2.1,proc.filter,proc.policy.2.2.2.2,
      proc.mode,quiet,isolated,proc.registered,flags,proc.tagged⟩
  have align : s.regs.SP_EL0.toNat % 16 = 0 := by rw [visit.sp]; decide +kernel
  exact ⟨record,⟨⟨⟨a⟩,⟨b⟩,⟨c⟩,⟨d⟩⟩,⟨⟨e⟩,⟨f⟩,⟨g⟩,⟨h⟩⟩,
    Places.p585.gpr[0],Places.p585.gpr[1],Places.p585.gpr[30]⟩,kernel,s,
    env,footprint ep.lowA ep.lowB,ep.left,ep.right,link,align,ent,sys,
    EntryTransfer.resident_of_entry ent⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
