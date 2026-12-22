/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Assembly
public import CertiFFI.Card.Entry.CallSafety.ReturnPath

/-! A call at a particular reached state and iteration. Excluding the
continuation from the subplan proves first return independently of the
caller's continuation code. The entry predicate comes from the actual
callee contract, including any alias and live-byte requirements. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Assembly
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry.CallSafety.Rows CertiFFI.Card.Entry.CallSafety.Return
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine OSWitness.Linux
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {E : Env} {k n i length : Nat} {pc finish : VA}
  {s₀ u src dst : State} {t out : StateSnap}
  {c : Context} {r : Row} {plan : AccessPlan} {scope : VA → Prop}
  {p : Prefix E k pc s₀ t u} {A : State → Prop} {Q : State → StateSnap → Prop}

structure Visit (c : Context) (r : Row) (i : Nat) (p : Prefix E k pc s₀ t u)
    (plan : AccessPlan) (scope : VA → Prop) (length : Nat) (A : State → Prop)
    (Q : State → StateSnap → Prop) (src dst : State) (out : StateSnap) : Prop where
  ready : Ready c r i p
  entered : Entered (omitPC plan (pc+4#64)) E scope pc (c.locate r.target) s₀ t u src
  pre : A src
  run : Run E (length-1) src dst
  body : Recorded (omitPC plan (pc+4#64)) E scope (length-1) src dst
  post : Q src out
  first : FirstHit E length (pc+4#64) u dst
  resumed : Resumed plan E scope k length pc s₀ u out dst

theorem Visit.sameSource (_h : Visit c r i p plan scope length A Q src dst out)
    (kernel : LinuxK) {v : State} (path : SysRun E k s₀ v) : u = v :=
  p.unique kernel path

theorem Visit.completed (h : Visit c r i p plan scope length A Q src dst out) :
    Completed c r i plan E scope k length s₀ Q := by
  have widen : ∀ a row, omitPC plan (pc+4#64) a = some row → plan a = some row := by
    intro a row placed
    unfold omitPC at placed
    split at placed
    · contradiction
    exact placed
  have enter := h.entered
  refine ⟨pc,t,u,p,src,dst,out,h.ready,?_,h.run,
    h.body.extend widen,h.post,h.resumed⟩
  · exact ⟨enter.run,enter.log.extend widen,enter.cursor,enter.snap,enter.bl⟩

/-- The precondition is required on every actual post-link state before
applying the child contract. In particular it cannot be mined from the
child's later memory record. -/
theorem visitBefore (kernel : LinuxK) (good : E.Safe) (det : CodeDet E.code)
    (row : CallRow plan E pc (c.locate r.target)) (h : Ready c r i p)
    (ret : RetRow plan E finish) (clear : finish ≠ pc + 4#64)
    (fetch : ∃ w, E.code (pc + 4#64) w)
    (args : ∀ v, Entered (omitPC plan (pc+4#64)) E scope pc (c.locate r.target) s₀ t u v → A v)
    (child : ∀ v, A v → RecordedContractN (omitPC plan (pc+4#64)) E scope n
      (c.locate r.target) finish (fun x => x = v) (holds v (Q v)))
    (lr : ∀ v w, Q v w → w.g[30] = (link pc t).g[30]) :
    ∃ v z dst out,
      Visit c r i p plan scope (n+2) A Q v dst out ∧
      Recorded (omitPC plan (pc+4#64)) E scope n v z ∧
      At E finish z ∧ atSnap s₀ out z ∧ Run E 1 z dst ∧
      Recorded (omitPC plan (pc+4#64)) E scope 1 z dst := by
  obtain ⟨v,z,dst,out,ent,run,log,cur,snap,post,step,last,res⟩ :=
    joinBefore good det row.omitResume (ret.omit clear) fetch p
      (Body.ofLocal fun v e => child v (args v e)) lr
  obtain ⟨first,full⟩ := res.first kernel
  exact ⟨v,z,dst,out,⟨h,ent,args v ent,run.append step,log.append last,post,first,full⟩,
    log,cur,snap,step,last⟩

theorem visitReturned (kernel : LinuxK) (good : E.Safe) (det : CodeDet E.code)
    (row : CallRow plan E pc (c.locate r.target)) (h : Ready c r i p)
    (args : ∀ v, Entered (omitPC plan (pc+4#64)) E scope pc (c.locate r.target) s₀ t u v → A v)
    (child : ∀ v, A v → RecordedContractN (omitPC plan (pc+4#64)) E scope n
      (c.locate r.target) (pc+4#64) (fun x => x = v) (holds v (Q v))) :
    ∃ v dst out, Visit c r i p plan scope (n+1) A Q v dst out := by
  obtain ⟨v,dst,out,ent,run,log,post,res⟩ :=
    joinReturned good det row.omitResume p (Body.ofLocal fun v e => child v (args v e))
  obtain ⟨first,full⟩ := res.first kernel
  exact ⟨v,dst,out,h,ent,args v ent,run,log,post,first,full⟩

end CertiFFI.Card.Entry.CallSafety.Assembly
end
