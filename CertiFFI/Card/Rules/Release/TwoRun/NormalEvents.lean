/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.LdpNormal
public import CertiFFI.Card.Rules.Release.TwoRun.MemoryEvents
public import CertiFFI.Card.Rules.Release.TwoRun.ScalarIndexFacts
public import IsaWitness.Release.Export.TwoRunMemReadUnalignedWH

/-! Read observations for a wide pair or a four-byte scalar in normal memory. -/
open IsaWitness.Release.Export.KitLdpExact (after_eq after_occ)
open IsaWitness.Release.Export.KitTwoRunStep (skipState_choiceState skipState_events skipState_mem)
open IsaWitness.Release.TwoRun (writeRelated)
open IsaWitness.Release.TwoRun.LdpExact (NormalFacts scopeAddress)
open IsaWitness.Release.TwoRun.ScalarIndex.Read (Normal NormalEvents)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.TwoRun.LdpExact
open IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.TwoRun
open IsaWitness.ModelIface.Step.TwoRun IsaWitness.Std.Leak
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore
open CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export.KitLdpExact IsaWitness.Release.Export.KitTwoRunStep IsaWitness.Release.Export.SvebM1b LdpWord
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 40000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads

theorem normalEvents : NormalEvents := by
  letI := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch.Kit_LoadStore_Reads
  intro pub pubMem r₀ I inv ctl sub igp s t x y va tc D a b lo sys ls lt res ret left right
  by_cases aligned : va.toNat % 8 = 0
  · unfold NormalFacts scopeAddress at ls lt
    rw [ite_eq_left aligned] at ls lt
    exact observe inv ctl sub igp (Or.inr rfl) lo sys (ls.aligned tc (Or.inr rfl)) (lt.aligned tc (Or.inr rfl)) res ret left right
  let J := fun s => I s ∧ NormalFacts pubMem va s
  have agree : SLow ⟨aluLab pub pubMem,J⟩ s t := ⟨lo.1,⟨lo.2.1,ls⟩,lo.2.2,lt⟩
  have pair := memReadP_spairAtE_unalignedWH (sinv := J) (pub := pub) (pubMem := pubMem)
    (inv := (aluLab pub pubMem).inv)
    (fun s h => inv.loadReady s h.1)
    (fun s t h => walk_of_inv inv sub igp s t ⟨h.1,h.2.1.1,h.2.2.1⟩)
    (fun s t hr hm h => ⟨inv.sameRegs s t hr hm h.1,CertiFFI.Card.Rules.Release.TwoRun.LdpExact.FactsAt.same h.2 hr hm⟩)
    (fun s z c acc alt h hc hw ha =>
      ⟨inv.leafUpdate s z c acc alt h.1 hc hw ha,CertiFFI.Card.Rules.Release.TwoRun.LdpExact.FactsAt.updated h.2 hc hw ha⟩)
    va tc _ ⟨D,s.regs,rfl,inv.accRegs s lo.2.1⟩ agree aligned
    (fun u hu _ => by unfold PairByteScope; exact hu.2.byteScope tc D s.regs (inv.accRegs s lo.2.1))
  rw [← IsaWitness.Release.Export.KitStpExact.load_descriptor_eq sys tc D] at right
  unfold SPairAtE at pair
  rw [show IsaWitness.Std.Mem.accGPR0 .MemOp_LOAD false false tc D s.regs =
    IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false tc D s.regs from rfl,left,right] at pair
  obtain ⟨_,obs,low⟩ := pair
  have oc := after_occ low.1.occ (show Agree sysReadsNs x.regs y.regs by rw [res,ret]; exact sys)
  refine ⟨?_,?_,oc,?_⟩
  · unfold SameObs
    rw [after_eq,after_eq,skipState_events,skipState_events]
    exact obs
  · rw [after_eq,after_eq,skipState_choiceState,skipState_choiceState]
    exact low.1.choice
  rw [after_eq,after_eq,skipState_mem,skipState_mem]
  exact low.1.mem

end CertiFFI.Card.Rules.Release.TwoRun.LdpExact

namespace CertiFFI.Card.Rules.Release.TwoRun.ScalarIndex.Read
open IsaWitness.Release.TwoRun IsaWitness.ModelIface.Model IsaWitness.Std
open IsaWitness.Std.Mem.Store IsaWitness.ModelIface.Step.TwoRun
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 40000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads

/-- Preserve the four-byte window across each possible translation update. -/
private theorem ready4 {pub : Nat → Prop} {va : BitVec 64} {acc : AccessDescriptor}
    {s : State} (h : Normal pub va acc s) : UnalignedRead.Ready4 pub s va acc := by
  refine ⟨fun q => h.quantity q _, fun _ => ⟨Normal pub va acc,h,?_⟩⟩
  constructor
  · intro u v hu f
    exact CertiFFI.Card.Rules.Release.TwoRun.ScalarIndex.Read.Normal.same hu f.1 f.2.1
  intro u hu i hi flag
  obtain ⟨c,scope,k⟩ := hu.byteScope i hi flag
  refine ⟨c,scope,hu.scope.1.tables _ c _ scope.cfg,?_⟩
  intro alt ha
  obtain ⟨pa,a,g,p,e,m,b,back⟩ := k alt ha
  refine ⟨pa,a,g,p,e,?_,b,?_,?_⟩
  · intro j hj
    rw [show j = 0 by omega,Nat.add_zero]
    exact m
  · intro j hj
    rw [show j = 0 by omega,Nat.add_zero]
    exact back
  intro v hr hm
  have load : DataLoadAcc acc := by
    obtain ⟨tag,D,rfl⟩ := hu.access
    exact IsaWitness.Release.Export.ReadReadyViewTc.dataLoadAcc_accGPR0T tag D u.regs
  exact CertiFFI.Card.Rules.Release.TwoRun.ScalarIndex.Read.Normal.same (CertiFFI.Card.Rules.Release.TwoRun.ScalarIndex.Read.Normal.updated hu scope.cfg load.write ha) hr hm

theorem normalEvents : NormalEvents := by
  intro L s t va acc lo walk h k a b _
  obtain ⟨tag,D,rfl⟩ := a.access
  exact UnalignedRead.scalar4 (writeRelated lo walk h k) h.tables (ready4 a) (ready4 b)
    (IsaWitness.Release.Export.ReadReadyViewTc.dataLoadAcc_accGPR0T tag D s.regs) rfl rfl

end CertiFFI.Card.Rules.Release.TwoRun.ScalarIndex.Read
end
