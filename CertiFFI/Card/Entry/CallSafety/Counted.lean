/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Outcome

/-! A child may supply its count only at an actual linked entry. The same
count indexes the result and its execution record. This rule supplies no
uniform bound or equality of counts between different entry states. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Assembly
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry.CallSafety.Return CertiFFI.Card.Entry.CallSafety.Rows
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine OSWitness.Linux
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {E : Env} {k i : Nat} {pc : VA} {plan : AccessPlan}
  {scope : VA → Prop} {s₀ u : State} {t : StateSnap}
  {R : Nat → State → State → Prop} {c : Context} {r : Row} {A : State → Prop}
  {p : Prefix E k pc s₀ t u}

theorem visitCounted (kernel : LinuxK) (good : E.Safe) (det : CodeDet E.code)
    (row : CallRow plan E pc (c.locate r.target)) (h : Ready c r i p)
    (args : ∀ v, Entered (omitPC plan (pc+4#64)) E scope pc (c.locate r.target) s₀ t u v → A v)
    (child : ∀ v, A v → At E (c.locate r.target) v →
      ∃ n d, Run E n v d ∧ At E (pc+4#64) d ∧ R n v d ∧
        Recorded (omitPC plan (pc+4#64)) E scope n v d) :
    ∃ n src dst out, Visit c r i p plan scope (n+1) A (Outcome E n (R n)) src dst out := by
  obtain ⟨src,ent⟩ := enter (scope := scope) good det row.omitResume p
  have pre := args src ent
  obtain ⟨n,d,body,stop,post,log⟩ := child src pre ent.cursor
  have res : Resumed (omitPC plan (pc+4#64)) E scope k (n+1) pc s₀ u (returnedSnap d) d := by
    rw [Nat.add_comm n 1]
    have run := ent.run.append body
    exact ⟨⟨p.run.append run.toSysRun,stop,p.snap.1.trans run.walk,rfl,rfl,
      True.intro,fun _ _ => rfl⟩,run,ent.log.append log⟩
  obtain ⟨first,full⟩ := res.first kernel
  exact ⟨n,src,d,returnedSnap d,h,ent,pre,body,log,⟨d,body,post,rfl⟩,first,full⟩

end CertiFFI.Card.Entry.CallSafety.Assembly
end
