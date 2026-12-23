/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Outcome

/-! An exact counted return contract can provide the frame, while a separate
walk proves the value relation before RET. Require both to reach the same
continuation for the first time from the very same linked state. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Return
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Std OSWitness.Machine OSWitness.Linux
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {E : Env} {m n : Nat} {finish resume : BitVec 64} {plan : AccessPlan}
  {scope : BitVec 64 → Prop} {src mid dst other : State}

theorem FirstHit.sameCount (h : FirstHit E n resume src dst)
    (g : FirstHit E m resume src other) : n = m := by
  have a : ¬ n < m := fun lt => g.earlier _ lt _ h.run h.stop
  have b : ¬ m < n := fun lt => h.earlier _ lt _ g.run g.stop
  omega

theorem recover (kernel : LinuxK) (good : E.Safe) (det : CodeDet E.code)
    (ret : RetRow (omitPC plan resume) E finish) (fetch : ∃ w, E.code resume w)
    (actual : Run E (n+1) src dst) (stop : At E resume dst)
    (record : Recorded (omitPC plan resume) E scope (n+1) src dst)
    (front : Run E m src mid) (cur : At E finish mid) (lr : mid.regs.gpr[30] = resume)
    (log : Recorded (omitPC plan resume) E scope m src mid) :
    Run E n src mid ∧ Run E 1 mid dst := by
  have snap : atSnap src (Assembly.returnedSnap mid) mid :=
    ⟨front.walk,rfl,rfl,True.intro,fun _ _ => rfl⟩
  obtain ⟨d,last,back,_,tailLog⟩ := internal (scope := scope) good det ret fetch cur snap lr
  have eq := (firstHit kernel record stop.1).sameCount
    (firstHit kernel (log.append tailLog) back.1)
  have same : n = m := Nat.succ.inj eq
  subst m
  have p : Prefix E (n+1) resume src (Assembly.returnedSnap dst) dst :=
    ⟨actual.toSysRun,stop,actual.walk,rfl,rfl,True.intro,fun _ _ => rfl⟩
  have endpoint := p.unique kernel (front.append last).toSysRun
  subst d
  exact ⟨front,last⟩

end CertiFFI.Card.Entry.CallSafety.Return
end
