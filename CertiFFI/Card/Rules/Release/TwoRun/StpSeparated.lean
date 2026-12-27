/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.StpFacts
public import CertiFFI.Card.Rules.Release.TwoRun.MemoryEvents
public import CertiFFI.Card.Rules.Release.Export.KitMemDefs
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Export

/-! For an STP to public bytes, restrict only the event argument to the
translation tables. The full memory frame still requires equal payloads. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.TwoRun.StpWord
open IsaWitness.Release.TwoRun IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.MemModel.Bridge.WalkDisj.Export
open CertiFFI.Card.Rules.Release.Export
open StoreFrame
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch

def TableFacts (pub : Nat → Prop) (va : BitVec 64) (s : State) :=
  ∃ tab : Nat → Prop, (∀ p, tab p → pub p) ∧ Facts tab va s

/-- The existing no-alias check excludes every store destination from
every walk. This property can now travel via the ordinary STP frames. -/
theorem Facts.tables {pub allow : Nat → Prop} {va : BitVec 64} {s : State}
    (h : Facts pub va s allow) (dis : IsaWitness.Release.Export.KitMem.WriteNoAlias s va 16) : TableFacts pub va s := by
  let tab := fun p => pub p ∧ ∀ j < 16, el0ReadPA? s (va + BitVec.ofNat 64 j) ≠ some p
  have reads : TablesPublic tab s := by
    intro q c ac cfg a ha i hi
    refine ⟨h.scope.1.tables q c ac cfg a ha i hi,?_⟩
    intro j hj hit
    exact dis.2.1 j hj _ hit q c ac cfg a ha (by omega)
  have r := h.scope.1
  have ready : LoadReady tab s :=
    ⟨reads,r.el20,r.mde,r.hde,r.tlbOff,r.rmeOff,r.memPrem,r.abortReady⟩
  refine ⟨tab,fun _ hp => hp.1,⟨⟨ready,h.scope.2⟩,h.backed,?_,h.low,h.normal,h.align⟩⟩
  intro j hj
  obtain ⟨pa,u,wr,_⟩ := h.dest j hj
  refine ⟨pa,u,wr,fun hp => hp.2 j hj ?_⟩
  exact el0ReadPA_of_el0WritePA _ _ (by unfold IsaWitness.Std.Leak.el0WritePA?; rw [wr] <;> rfl)

def OutsideTables : Gate := fun pub s va n =>
  ∃ tab : Nat → Prop, (∀ p, tab p → pub p) ∧ TablesPublic tab s ∧ Private tab s va n

theorem separatedEvents : GuardedEvents OutsideTables 16 8 := by
  intro L s t va acc lo walk h k sep ws wt gpr plain align a b
  obtain ⟨tab,sub,reads,priv⟩ := sep
  have rel : PrivateWrite.Related tab s t :=
    ⟨⟨h.el20,h.mde,h.hde,h.tlbOff,h.rmeOff,h.memPrem⟩,
      ⟨k.el20,k.mde,k.hde,k.tlbOff,k.rmeOff,k.memPrem⟩,
      walk,lo.choice,lo.occ,fun p hp => lo.mem p (sub p hp)⟩
  exact PrivateWrite.ready rel reads priv ws wt gpr plain align a b

end CertiFFI.Card.Rules.Release.TwoRun.StpWord
end
