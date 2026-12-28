/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunScalarIndex
import IsaWitness.ModelIface.Arch.Export.WriteCallPlan
public import CertiFFI.Card.Rules.Release.TwoRun.ScalarLoad
public import CertiFFI.Card.Rules.Release.TwoRun.LdpExactFacts
public import IsaWitness.Release.Export.TwoRunScalarStore
public import IsaWitness.Release.Export.TwoRunKitScalarExact

/-! Exact execution of scalar offsets and post-index accesses, including the state entering the memory call. -/
open IsaWitness.Release.Export.KitTwoRunStep (skipState_events)
open IsaWitness.Release.TwoRun.ScalarIndex (Op Shape addr seen start word)
open IsaWitness.Release.TwoRun.ScalarIndex.Read (Prepared desc finish pair prog run)
open IsaWitness.Release.TwoRun.ScalarLoad (Backed ReadEvents)
open IsaWitness.Release.TwoRun.ScalarStore (WriteEvents calls)
open IsaWitness.Release.Export.SvebM1b (run_setRegs run_test)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.TwoRun.ScalarIndex
open IsaWitness.Release.TwoRun
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem.Store IsaWitness.Std.Leak IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.TwoRun IsaWitness.Forms.Impl
open CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export.KitStore IsaWitness.Release.Export.KitLoad IsaWitness.Release.Export.KitStoreExact IsaWitness.Release.Export.KitTwoRunStep
open IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 20000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads

open IsaWitness.Forms
open IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore
open IsaWitness.Release.Export.SvebM1b

open IsaWitness.Forms.Impl.Forms.LoadStore

namespace Read
open ScalarLoad (Backed ReadEvents)

end Read

namespace Write
open ScalarStore (WriteEvents calls)

end Write

namespace Read
open ScalarLoad (Backed ReadEvents)

open CertiFFI.Card.Rules.Std.Cycle IsaWitness.Std.Cycle
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open LdpHcallReady

theorem decode [Reads.Facts] (events : ReadEvents) (out : List Loc)
    {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    {x : Op} (hv : FormValid x.data Q V) (shape : Shape x (prog x)) {L : Lab} {I J : State → Prop}
    (ready : ∀ s, I s → Prepared x s L.pubMem)
    (load : ∀ s, I s → LoadReady L.pubMem (start x s))
    (pre : ∀ s t, SLow ⟨L,I⟩ s t → Low L (seen x s) (seen x t) ∧
      Agree sysReadsNs (seen x s).regs (seen x t).regs ∧
      WalkCongr.WalkRegsEqHDE (start x s).regs (start x t).regs ∧ addr x s = addr x t)
    (post : ∀ s t, SLow ⟨L,I⟩ s t → ∀ a b u v, u.regs = (seen x s).regs →
      v.regs = (seen x t).regs → Agree out (finish x s a u).regs (finish x t b v).regs)
    (init : ∀ s, I s → L.inv s.regs)
    (inv : ∀ s, I s → ∀ a u, u.regs = (seen x s).regs →
      L.inv (finish x s a u).regs ∧ J (finish x s a u)) :
    SPairM eraseValue ⟨L,I⟩ ⟨L,I⟩ ⟨⟨out,L.pubMem,L.inv⟩,J⟩ Eq
      (__DecodeExecute (real := Rat) .__A64 (word x) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (word x)) ∧
    ∀ s, I s → ∃ u, (__DecodeExecute (real := Rat) .__A64 (word x) : SailM Unit) s =
      .ok () u := by
  have both (s t : State) (low : SLow ⟨L,I⟩ s t) :
      ∃ u v, (__DecodeExecute (real := Rat) .__A64 (word x) : SailM Unit) s = .ok () u ∧
        (__DecodeExecute (real := Rat) .__A64 (word x) : SailM Unit) t = .ok () v ∧
        SameObs eraseValue s u t v ∧ SLow ⟨⟨out,L.pubMem,L.inv⟩,J⟩ u v := by
    obtain ⟨front,sys,walk,va⟩ := pre s t low
    have mid : Low L (start x s) (start x t) := IsaWitness.Release.Export.KitScalarExact.start_low x.l1 x.l2 _ front sys
    obtain ⟨D,ds,dt⟩ := IsaWitness.Release.Export.KitScalarExact.pairedAt x.l1 x.l2 front.choice front.occ
    have same : desc x s D = desc x t D := IsaWitness.Release.Export.KitStpExact.load_descriptor_eq sys _ _
    have hs := ready s low.2.1
    have ht := ready t low.2.2
    have br := ht.read D
    rw [← va, ← same] at br
    obtain ⟨a,u,b,v,left,right,ru,rv,choice,occ,mem,obs⟩ :=
      pair events mid walk (load s low.2.1) (load t low.2.2) (hs.read D) br
        ⟨Or.inl rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl hs.size
    rw [va,same] at right
    have eu : u.regs = (seen x s).regs := ru.trans (IsaWitness.Release.Export.KitScalarExact.regs _ _ _ _)
    have ev : v.regs = (seen x t).regs := rv.trans (IsaWitness.Release.Export.KitScalarExact.regs _ _ _ _)
    obtain ⟨iu,ju⟩ := inv s low.2.1 a u eu
    obtain ⟨iv,jv⟩ := inv t low.2.2 b v ev
    refine ⟨_,_,run hv shape hs ds left,run hv shape ht dt right,?_,
      ⟨post s t low a b u v eu ev,choice,occ,mem,iu,iv⟩,ju,jv⟩
    unfold SameObs start IsaWitness.Release.Export.KitScalarExact.start IsaWitness.Release.Export.KitScalarExact.front seen at obs
    simp only [skipState_events] at obs
    exact obs
  constructor
  · intro s t low
    obtain ⟨u,v,ex,ey,obs,out⟩ := both s t low
    unfold SPairAt
    rw [ex,ey]
    exact ⟨rfl,obs,out⟩
  · intro s hs
    obtain ⟨u,_,ex,_⟩ := both s s (slow_refl (init s hs) hs)
    exact ⟨u,ex⟩

end Read

namespace Write
open ScalarStore (WriteEvents calls)

end Write

end CertiFFI.Card.Rules.Release.TwoRun.ScalarIndex
end
