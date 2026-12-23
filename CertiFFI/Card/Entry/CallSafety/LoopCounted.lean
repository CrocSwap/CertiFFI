/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Counted

/-! A counted loop whose child supplies its duration at the reached call.
The duration may change between visits. Charge the BL and the actual
returned run to the trace, retaining the relational post at that length. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.LoopCounted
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
  /-- The pre-link state supplies live register arguments. The next state
  in pre is the actual linked entry to the child. -/
  pre : Nat → State → State → Prop
  relation : Nat → State → Nat → State → State → Prop
  inv : Nat → StateSnap → State → Prop
  first : Nat
  back : Nat
  last : Nat
  finish : VA
  result : State → Prop

namespace Schedule
variable (d : Schedule)

def ctx (i : Nat) : Context := {d.base with values := d.values i, active := d.active i}
def pc := d.row.pc (d.base.locate d.row.caller)
def cost (i spent : Nat) := d.first + spent + i * d.back
def total (spent : Nat) := d.cost (d.row.count - 1) spent + d.last
def invariant (i : Nat) (u : State) := ∃ t, atSnap d.entry t u ∧ d.inv i t u

structure Here (i spent : Nat) (t : StateSnap) (u : State) : Prop where
  run : Run d.E (d.cost i spent) d.entry u
  log : Recorded d.plan d.E d.scope (d.cost i spent) d.entry u
  cursor : At d.E d.pc u
  snap : atSnap d.entry t u
  facts : d.inv i t u

variable {d} {i spent : Nat} {t : StateSnap} {u : State}

theorem Here.reached (h : d.Here i spent t u) :
    Prefix d.E (d.cost i spent) d.pc d.entry t u := ⟨h.run.toSysRun,h.cursor,h.snap⟩

def Here.call (h : d.Here i spent t u) (n : Nat) :=
  Visit (d.ctx i) d.row i h.reached d.plan d.scope (n+1) (d.pre i u)
    (Outcome d.E n (d.relation i u n))

variable (d)

/-- The second index counts only the calls, including BL and RET.
No charge can be added without the corresponding visit. -/
inductive Trace : Nat → Nat → Prop where
  | nil : Trace 0 0
  | snoc {i spent n : Nat} {t out : StateSnap} {u src dst : State}
      (prev : Trace i spent) (h : d.Here i spent t u) (v : h.call n src dst out) :
      Trace (i+1) (spent+(n+1))

def Seen (i : Nat) :=
  ∃ spent t u, ∃ h : d.Here i spent t u, ∃ n src dst out, h.call n src dst out

theorem Trace.seen {d : Schedule} (hist : d.Trace i spent) : ∀ j < i, d.Seen j := by
  induction hist with
  | nil => intro j hj; omega
  | @snoc i spent n t out u src dst prev h v ih =>
    intro j hj
    by_cases eq : j = i
    · subst j
      exact ⟨spent,t,u,h,n,src,dst,out,v⟩
    exact ih j (by omega)

theorem Seen.completed {d : Schedule} (h : d.Seen i) :
    ∃ m u n, Completed (d.ctx i) d.row i d.plan d.E d.scope (d.cost i m) (n+1)
      d.entry (Outcome d.E n (d.relation i u n)) := by
  obtain ⟨m,_,u,_,n,_,_,_,v⟩ := h
  exact ⟨m,u,n,Visit.completed v⟩

def Done := ∃ m, d.Trace d.row.count m ∧ ∃ z, Run d.E (d.total m) d.entry z ∧
  At d.E d.finish z ∧ d.result z ∧ Recorded d.plan d.E d.scope (d.total m) d.entry z

theorem Done.seen {d : Schedule} (h : d.Done) : ∀ j < d.row.count, d.Seen j := by
  obtain ⟨_,hist,_⟩ := h
  exact hist.seen

structure Steps : Prop where
  start : ∃ u, Run d.E d.first d.entry u ∧ At d.E d.pc u ∧ d.invariant 0 u ∧
    Recorded d.plan d.E d.scope d.first d.entry u
  invoke : ∀ i, i < d.row.count → ∀ m t u (h : d.Here i m t u), ∃ n src dst out, h.call n src dst out
  again : ∀ i, i+1 < d.row.count → ∀ m t u (h : d.Here i m t u) n src dst out, h.call n src dst out →
    RecordedContractN d.plan d.E d.scope d.back (d.pc+4#64) d.pc
      (fun x => x = dst) (d.invariant (i+1))
  leave : ∀ i, i+1 = d.row.count → ∀ m t u (h : d.Here i m t u) n src dst out, h.call n src dst out →
    RecordedContractN d.plan d.E d.scope d.last (d.pc+4#64) d.finish
      (fun x => x = dst) d.result

theorem cost_succ (i m n : Nat) : d.cost (i+1) (m+(n+1)) = d.cost i m + (n+1) + d.back := by
  unfold cost
  rw [Nat.succ_mul]
  omega

end Schedule

open Schedule

theorem join (d : Schedule) (positive : 0 < d.row.count) (body : d.Steps) : d.Done := by
  have reach : ∀ i, i < d.row.count → ∃ m, d.Trace i m ∧ ∃ t u, d.Here i m t u := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨u,run,cur,⟨t,snap,init⟩,log⟩ := body.start
      refine ⟨0,.nil,t,u,?_,?_,cur,snap,init⟩
      · simpa only [cost, Nat.zero_mul, Nat.add_zero] using run
      · simpa only [cost, Nat.zero_mul, Nat.add_zero] using log
    | succ i ih =>
      intro lt
      obtain ⟨m,hist,t,u,h⟩ := ih (by omega)
      obtain ⟨n,src,dst,out,v⟩ := body.invoke i (by omega) m t u h
      have res := Visit.resumed v
      obtain ⟨w,path,cur,⟨next,snap,facts⟩,log⟩ :=
        body.again i lt m t u h n src dst out v dst res.next.cursor rfl
      refine ⟨m+(n+1),.snoc hist h v,next,w,?_,?_,cur,snap,facts⟩
      · rw [cost_succ]
        exact (h.run.append res.run).append path
      · rw [cost_succ]
        exact (res.record h.log).append log
  let i := d.row.count - 1
  have eq : i+1 = d.row.count := by unfold i; omega
  obtain ⟨m,hist,t,u,h⟩ := reach i (by omega)
  obtain ⟨n,src,dst,out,v⟩ := body.invoke i (by omega) m t u h
  have res := Visit.resumed v
  obtain ⟨z,path,cur,result,log⟩ :=
    body.leave i eq m t u h n src dst out v dst res.next.cursor rfl
  have final : d.Trace (i+1) (m+(n+1)) := .snoc hist h v
  rw [eq] at final
  have duration : d.total (m+(n+1)) = d.cost i m + (n+1) + d.last := by
    unfold total i cost
    omega
  refine ⟨m+(n+1),final,z,?_,cur,result,?_⟩
  · rw [duration]
    exact (h.run.append res.run).append path
  · rw [duration]
    exact (res.record h.log).append log

end CertiFFI.Card.Entry.CallSafety.LoopCounted
end
