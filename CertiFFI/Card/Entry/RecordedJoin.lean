/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.RecordedContract
public import CertiFFI.Card.Walk.TerminalRet

/-! Structural rules for generated walks. Internal continuations have a
cursor. Returning outside the image instead ends at the return sentinel. -/
open IsaWitness.Release.Export.Walk.CalleeFrame (retX30Fields)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.RecordedContract
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open KitMem S3RebuildCfg SvebM1b CycleKeepsUser
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 20000

variable {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop}
  {pc next target : BitVec 64} {P Q : State → Prop} {align : Nat}

theorem branch (cond : State → Prop)
    (yes : RecordedContract plan E scope pc next (fun s => P s ∧ cond s) Q)
    (no : RecordedContract plan E scope pc next (fun s => P s ∧ ¬ cond s) Q) :
    RecordedContract plan E scope pc next P Q := by
  intro s start h
  by_cases test : cond s
  · exact yes s start ⟨h,test⟩
  · exact no s start ⟨h,test⟩

theorem chain (atPC : Nat → BitVec 64) (inv : Nat → State → Prop) (n : Nat)
    (edge : ∀ i < n, RecordedContract plan E scope (atPC i) (atPC (i+1)) (inv i) (inv (i+1))) :
    RecordedContract plan E scope (atPC 0) (atPC n) (inv 0) (inv n) := by
  induction n with
  | zero => exact refl _ _ _ _ _
  | succ n ih => exact seq (ih fun i lt => edge i (Nat.lt_succ_of_lt lt)) (edge n (by omega))

theorem loop (inv : Nat → State → Prop) (n : Nat)
    (back : ∀ i < n, RecordedContract plan E scope pc pc (inv (i+1)) (inv i)) :
    RecordedContract plan E scope pc pc (inv n) (inv 0) := by
  induction n with
  | zero => exact refl _ _ _ _ _
  | succ n ih => exact seq (back n (by omega)) (ih fun i lt => back i (Nat.lt_succ_of_lt lt))

theorem dowhile (inv : Nat → State → Prop) (n : Nat)
    (back : ∀ i < n, RecordedContract plan E scope pc pc (inv (i+1)) (inv i))
    (last : RecordedContract plan E scope pc next (inv 0) Q) :
    RecordedContract plan E scope pc next (inv n) Q :=
  seq (loop inv n back) last

theorem guarded (skip : State → Prop) (inv : Nat → State → Prop) (n : Nat)
    (zero : RecordedContract plan E scope pc next (fun s => P s ∧ skip s) Q)
    (enter : RecordedContract plan E scope pc target (fun s => P s ∧ ¬ skip s) (inv n))
    (back : ∀ i < n, RecordedContract plan E scope target target (inv (i+1)) (inv i))
    (last : RecordedContract plan E scope target next (inv 0) Q) :
    RecordedContract plan E scope pc next P Q :=
  branch skip zero (seq enter (dowhile inv n back last))

/-- The successful attempt bypasses the latch. Fuel zero takes the exhaustion path. -/
theorem bounded (inv tried : Nat → State → Prop) (exit : Nat → State → Prop) (n : Nat)
    (exhausted : RecordedContract plan E scope pc next (inv 0) Q)
    (attempt : ∀ i < n, RecordedContract plan E scope pc target (inv (i+1)) (tried i))
    (success : ∀ i < n, RecordedContract plan E scope target next (fun s => tried i s ∧ exit i s) Q)
    (retry : ∀ i < n, RecordedContract plan E scope target pc (fun s => tried i s ∧ ¬ exit i s) (inv i)) :
    RecordedContract plan E scope pc next (inv n) Q := by
  induction n with
  | zero => exact exhausted
  | succ n ih =>
    have tail := ih (fun i h => attempt i (Nat.lt_succ_of_lt h))
      (fun i h => success i (Nat.lt_succ_of_lt h)) (fun i h => retry i (Nat.lt_succ_of_lt h))
    exact seq (attempt n (by omega))
      (branch (exit n) (success n (by omega)) (seq (retry n (by omega)) tail))

/-- The child precondition and frame may depend on both sides of BL.
The caller never supplies a record for the child. -/
theorem call {w : BitVec 32} {imm : BitVec 26}
    {childPre childPost : State → State → State → Prop}
    (good : E.Safe) (det : CodeDet E.code) (site : BlSite E pc target w imm)
    (placed : plan pc = some (.bl imm,align)) (plain : w.extractLsb' 12 20 ≠ 0xD69F0#20)
    (enter : ∀ u v, At E pc u → P u → BlPost u v imm → Run E 1 u v → At E target v → childPre u v v)
    (child : ∀ u v, At E pc u → P u → BlPost u v imm → Run E 1 u v → At E target v →
      RecordedContract plan E scope target (pc + 4#64) (childPre u v) (childPost u v))
    (resume : ∀ u v t, At E pc u → P u → BlPost u v imm → Run E 1 u v → At E target v →
      ∀ n, Run E n v t → At E (pc + 4#64) t → childPost u v t → Q t) :
    RecordedContract plan E scope pc (pc + 4#64) P Q := by
  intro u start h
  obtain ⟨v,step,atChild,bp,bl⟩ := Recorded.stepBl (P := scope) good det site start placed plain
  have ready := enter u v start h bp step atChild
  obtain ⟨n,t,run,exit,post,log⟩ := child u v start h bp step atChild v atChild ready
  exact ⟨1+n,t,step.append run,exit,resume u v t start h bp step atChild n run exit post,bl.append log⟩

theorem ret (good : E.Safe) (det : CodeDet E.code) (site : RetSite E pc next)
    (placed : plan pc = some (.ret retX30Fields,align))
    (link : ∀ s, P s → s.regs.gpr[30] = next)
    (post : ∀ s t, P s → RetPost s t retX30Fields → Run E 1 s t → Q t) :
    RecordedContract plan E scope pc next P Q := by
  intro s start h
  obtain ⟨t,run,exit,rp,log⟩ := Recorded.stepRet (P := scope) good det site start (link s h) placed
  exact ⟨1,t,run,exit,post s t h rp run,log⟩

section
open OSWitness.Machine
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-- Carry the caller's snapshot anchor through a placed internal RET. -/
theorem returnThroughLR {w : BitVec 32} {s₀ : State} {A : StateSnap → Prop}
    (good : E.Safe) (det : CodeDet E.code)
    (placed : plan pc = some (.ret retX30Fields,align))
    (mem : E.code pc retX30Word)
    (resume : E.code next w) (low : next.toNat < 2 ^ 55)
    (lr : ∀ u, A u → u.g[30] = next)
    (forget : ∀ u, A u → A {u with fl := none}) :
    RecordedContract plan E scope pc next (holds s₀ A) (holds s₀ A) := by
  refine ret good det ⟨mem,⟨w,resume⟩,low⟩ placed ?_ ?_
  · rintro s ⟨u,post,h⟩
    rw [h.2.1]
    exact lr u post
  · rintro s t ⟨u,post,h⟩ rp last
    refine ⟨_,forget u post,h.1.trans last.walk,rp.gpr.trans h.2.1,rp.sp.trans h.2.2.1,trivial,?_⟩
    intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset,rp.frame q]
    exact h.2.2.2.2 q hq

end

/-- External RET preserves the snapshot and cannot require At E E.ret. -/
theorem terminal {s₀ : State} {A : StateSnap → Prop}
    (body : RecordedContract plan E scope pc target P (holds s₀ A))
    (good : E.Safe) (det : CodeDet E.code) (mem : E.code target retX30Word)
    (placed : plan target = some (.ret retX30Fields,align))
    (low : E.ret.toNat < 2^55) (link : ∀ v, A v → v.g[30] = E.ret)
    {s : State} (start : At E pc s) (h : P s) :
    ∃ n t, Run E n s t ∧ t.regs._PC = E.ret ∧ holds s₀ A t ∧ Recorded plan E scope n s t := by
  obtain ⟨n,u,front,atRet,⟨v,hv,snap⟩,log⟩ := body s start h
  have lr := link v hv
  obtain ⟨t,last,done,out⟩ := terminalRet (s₀ := s₀) (v := v) good det mem
    (by rwa [lr]) u atRet snap
  have row := Recorded.noData (P := scope) (op := .ret retX30Fields)
    last det atRet mem placed (by decide) (by decide) rfl
  exact ⟨n+1,t,front.append last,done.trans lr,⟨v,hv,out⟩,log.append row⟩

end CertiFFI.Card.Entry.RecordedContract
end
