/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.WalkAccess
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Arch.Chip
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

open IsaWitness.ModelIface.Model IsaWitness.Chip
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (witnessPe)

/-- Both hardware ID registers and the feature vector survive the entry path. -/
private theorem visitedCore {s : State}
    (visit : Visit (SealWitness.Path.layout goalPC) state Places.p585 Places.m585 s) :
    CoreMatches (GB10.core witnessPe) s.regs := by
  have init (m : Memory) : CoreMatches (GB10.core witnessPe) (initial .seal m).regs :=
    (core (bt := .seal)).1
  have root := init (memoryOf .seal)
  have eq := congrArg ArmFull.Regs.FeatureImpl
    (visit.track.controls (.field .FeatureImpl) (by decide +kernel))
  change state.regs.FeatureImpl = s.regs.FeatureImpl at eq
  refine ⟨?_,?_,?_⟩
  · intro b h
    have id : ArmFull.Register.MIDR_EL1.get s.regs = ArmFull.Register.MIDR_EL1.get state.regs :=
      visit.fp .MIDR_EL1 (by decide)
    rw [id]
    exact root.1 b h
  · intro b h
    have id : ArmFull.Register.REVIDR_EL1.get s.regs = ArmFull.Register.REVIDR_EL1.get state.regs :=
      visit.fp .REVIDR_EL1 (by decide)
    rw [id]
    exact root.2.1 b h
  · intro f v h
    unfold IsaWitness.Std.featureAt
    rw [← eq]
    exact root.2.2 f v h

private theorem link : Places.p585.gpr[30].toNat % 4 = 0 := by decide +kernel

/-- Inhabit all entry hypotheses on the same state. The generated route
supplies one input only. The universal card does not require this route. -/
theorem entryAccessWitness : ∃ r e k s, XL r e k s ∧
    (∃ i : Fin 20, CoreMatches (GB10.core i) s.regs) ∧
    EntryY.AccessOK (CertiFFI.Card.Rules.Release.Export.KitMem.TagClosed (SignerFootprint r)) k s := by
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
    ⟨env,footprint ep.lowA ep.lowB,ep.left,ep.right,link,align,ent,sys,
    EntryTransfer.resident_of_entry ent⟩,⟨witnessPe,visitedCore visit⟩,
    accessOfResetWalk (bt := .seal) visit.track.walks⟩

theorem entryWithCore : ∃ r e k s, XL r e k s ∧
    ∃ i : Fin 20, CoreMatches (GB10.core i) s.regs := by
  obtain ⟨r,e,k,s,x,core,_⟩ := entryAccessWitness
  exact ⟨r,e,k,s,x,core⟩

theorem entryWitness : ∃ r e k s, XL r e k s := by
  obtain ⟨r,e,k,s,x,_⟩ := entryWithCore
  exact ⟨r,e,k,s,x⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
