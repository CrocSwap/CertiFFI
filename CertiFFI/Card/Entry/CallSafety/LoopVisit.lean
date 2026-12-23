/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Visit

/-! A fixed-trip loop with one call per iteration. The first segment reaches
the BL. Each nonfinal tail advances from the actual return to the next BL.
The last tail falls through to the exit. All counts include executed calls. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.LoopVisit
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry.CallSafety.Rows CertiFFI.Card.Entry.CallSafety.Return
open CertiFFI.Card.Entry.CallSafety.Assembly
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
set_option autoImplicit false
set_option maxHeartbeats 1500000

structure Schedule where
  plan : AccessPlan
  E : Env
  scope : VA → Prop
  entry : State
  row : Row
  base : Context
  values : Nat → Nat → VA
  active : Nat → Nat → Prop
  pre : Nat → State → State → Prop
  post : Nat → State → State → StateSnap → Prop
  inv : Nat → StateSnap → State → Prop
  first : Nat
  length : Nat
  back : Nat
  last : Nat
  finish : VA
  result : State → Prop

namespace Schedule
variable (d : Schedule)

def ctx (i : Nat) : Context := {d.base with values := d.values i, active := d.active i}
def pc := d.row.pc (d.base.locate d.row.caller)
def cost (i : Nat) := d.first + i * (d.length + d.back)
def total := d.cost (d.row.count - 1) + d.length + d.last
def invariant (i : Nat) (u : State) := ∃ t, atSnap d.entry t u ∧ d.inv i t u

structure Here (i : Nat) (t : StateSnap) (u : State) : Prop where
  run : Run d.E (d.cost i) d.entry u
  log : Recorded d.plan d.E d.scope (d.cost i) d.entry u
  cursor : At d.E d.pc u
  snap : atSnap d.entry t u
  facts : d.inv i t u

variable {d} {i : Nat} {t : StateSnap} {u : State}

theorem Here.reached (h : d.Here i t u) : Prefix d.E (d.cost i) d.pc d.entry t u :=
  ⟨h.run.toSysRun, h.cursor, h.snap⟩

def Here.call (h : d.Here i t u) :=
  Visit (d.ctx i) d.row i h.reached d.plan d.scope d.length (d.pre i u) (d.post i u)

variable (d)

def Seen (i : Nat) := ∃ t u, ∃ h : d.Here i t u, ∃ src dst out, h.call src dst out

theorem Seen.completed {d : Schedule} (h : d.Seen i) :
    ∃ u, Completed (d.ctx i) d.row i d.plan d.E d.scope (d.cost i) d.length d.entry (d.post i u) := by
  obtain ⟨_,u,_,_,_,_,v⟩ := h
  exact ⟨u,Visit.completed v⟩

structure Done : Prop where
  seen : ∀ i < d.row.count, d.Seen i
  exit : ∃ z, Run d.E d.total d.entry z ∧ At d.E d.finish z ∧ d.result z ∧
    Recorded d.plan d.E d.scope d.total d.entry z

/-- Segment obligations consumed by the join. Both tails start in the exact
state supplied by the visit. The invariant can include the value and live
memory of an accumulator at that iteration. -/
structure Steps : Prop where
  start : ∃ u, Run d.E d.first d.entry u ∧ At d.E d.pc u ∧ d.invariant 0 u ∧
    Recorded d.plan d.E d.scope d.first d.entry u
  invoke : ∀ i, i < d.row.count → ∀ t u (h : d.Here i t u), ∃ src dst out, h.call src dst out
  again : ∀ i, i+1 < d.row.count → ∀ t u (h : d.Here i t u) src dst out, h.call src dst out →
    RecordedContractN d.plan d.E d.scope d.back (d.pc+4#64) d.pc
      (fun x => x = dst) (d.invariant (i+1))
  leave : ∀ i, i+1 = d.row.count → ∀ t u (h : d.Here i t u) src dst out, h.call src dst out →
    RecordedContractN d.plan d.E d.scope d.last (d.pc+4#64) d.finish
      (fun x => x = dst) d.result

theorem cost_succ (i : Nat) : d.cost (i+1) = d.cost i + d.length + d.back := by
  simp only [cost, Nat.succ_mul, Nat.add_assoc]

end Schedule

open Schedule

theorem join (d : Schedule) (positive : 0 < d.row.count) (body : d.Steps) : d.Done := by
  have reach : ∀ i, i < d.row.count → (∀ j < i, d.Seen j) ∧ ∃ t u, d.Here i t u := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨u,run,cur,⟨t,snap,init⟩,log⟩ := body.start
      refine ⟨fun j hj => by omega, t, u, ?_, ?_, cur, snap, init⟩
      · simpa only [cost, Nat.zero_mul, Nat.add_zero] using run
      · simpa only [cost, Nat.zero_mul, Nat.add_zero] using log
    | succ i ih =>
      intro lt
      obtain ⟨seen,t,u,h⟩ := ih (by omega)
      obtain ⟨src,dst,out,v⟩ := body.invoke i (by omega) t u h
      have res := Visit.resumed v
      obtain ⟨w,tailRun,cur,⟨next,snap,facts⟩,tailLog⟩ :=
        body.again i lt t u h src dst out v dst res.next.cursor rfl
      refine ⟨?_,next,w,?_,?_,cur,snap,facts⟩
      · intro j hj
        by_cases eq : j = i
        · subst j
          exact ⟨t,u,h,src,dst,out,v⟩
        exact seen j (by omega)
      · rw [cost_succ]
        exact (h.run.append res.run).append tailRun
      · rw [cost_succ]
        exact (res.record h.log).append tailLog
  let i := d.row.count - 1
  have eq : i + 1 = d.row.count := by unfold i; omega
  obtain ⟨seen,t,u,h⟩ := reach i (by omega)
  obtain ⟨src,dst,out,v⟩ := body.invoke i (by omega) t u h
  have res := Visit.resumed v
  obtain ⟨z,tailRun,cur,result,tailLog⟩ :=
    body.leave i eq t u h src dst out v dst res.next.cursor rfl
  refine ⟨?_,z,(h.run.append res.run).append tailRun,cur,result,(res.record h.log).append tailLog⟩
  intro j hj
  by_cases same : j = i
  · subst j
    exact ⟨t,u,h,src,dst,out,v⟩
  exact seen j (by omega)

/-- When the guard skips the loop, count only the prefix through the
guard. There are then no obligations for a call or a final latch. -/
def Schedule.duration (d : Schedule) (skip : Nat) : Nat :=
  if d.row.count = 0 then skip else d.total

structure Schedule.Guarded (d : Schedule) (skip : Nat) : Prop where
  seen : ∀ i < d.row.count, d.Seen i
  exit : ∃ z, Run d.E (d.duration skip) d.entry z ∧ At d.E d.finish z ∧ d.result z ∧
    Recorded d.plan d.E d.scope (d.duration skip) d.entry z

theorem guarded (d : Schedule) (skip : Nat)
    (zero : d.row.count = 0 → ∃ z, Run d.E skip d.entry z ∧ At d.E d.finish z ∧
      d.result z ∧ Recorded d.plan d.E d.scope skip d.entry z)
    (body : 0 < d.row.count → d.Steps) : d.Guarded skip := by
  by_cases eq : d.row.count = 0
  · refine ⟨fun i hi => by omega, ?_⟩
    rw [Schedule.duration, if_pos eq]
    exact zero eq
  · have pos := Nat.pos_of_ne_zero eq
    have h := join d pos (body pos)
    refine ⟨h.seen, ?_⟩
    rw [Schedule.duration, if_neg eq]
    exact h.exit

end CertiFFI.Card.Entry.CallSafety.LoopVisit
end
