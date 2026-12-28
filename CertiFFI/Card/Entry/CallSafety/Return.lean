/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.ReturnSite

/-! Internal calls resume at a backed instruction. External returns stop at
the sentinel. Each step and its access record have identical endpoints. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Return
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open IsaWitness.Forms.Impl.Forms
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {plan : AccessPlan} {E : Env} {scope : VA → Prop}
  {pc target finish : VA} {s₀ u v z dst : State} {t out : StateSnap} {k n : Nat}

variable {Q : State → StateSnap → Prop}

/-- Only the state actually reached by the link is passed to the callee.
The adapter may derive its ordinary precondition from the entry evidence. -/
def Body (plan : AccessPlan) (E : Env) (scope : VA → Prop) (n : Nat)
    (pc target stop : VA) (s₀ : State) (t : StateSnap) (u : State)
    (Q : State → StateSnap → Prop) : Prop :=
  ∀ v, Entered plan E scope pc target s₀ t u v →
    RecordedContractN plan E scope n target stop (fun x => x = v) (holds s₀ (Q v))

/-- A resumed prefix with a count local to the call. The run and the
record start immediately before BL, so both append to the caller. -/
structure Resumed (plan : AccessPlan) (E : Env) (scope : VA → Prop)
    (k n : Nat) (pc : VA) (s₀ u : State) (out : StateSnap) (dst : State) : Prop where
  next : Prefix E (k+n) (pc + 4#64) s₀ out dst
  run : Run E n u dst
  log : Recorded plan E scope n u dst

theorem Resumed.record (h : Resumed plan E scope k n pc s₀ u out dst)
    (before : Recorded plan E scope k s₀ u) : Recorded plan E scope (k+n) s₀ dst :=
  before.append h.log

theorem internal (good : E.Safe) (det : CodeDet E.code)
    (row : RetRow plan E finish) (fetch : ∃ w, E.code target w)
    (atRet : At E finish z) (snap : atSnap s₀ out z) (lr : out.g[30] = target) :
    ∃ dst, Run E 1 z dst ∧ At E target dst ∧ atSnap s₀ out dst ∧
      Recorded plan E scope 1 z dst := by
  obtain ⟨d,placed⟩ := row.placed
  have low : target.toNat < 2^55 := by
    obtain ⟨w,code⟩ := fetch
    have := good.low _ _ code
    omega
  obtain ⟨t',run,stop,rp,trace⟩ := Recorded.stepRet (P := scope)
    good det ⟨row.code,fetch,low⟩ atRet (by rw [snap.2.1,lr]) placed
  refine ⟨t',run,stop,⟨snap.1.trans run.walk,rp.gpr.trans snap.2.1,rp.sp.trans snap.2.2.1,
    flagsMatch_of_eq snap.2.2.2.1 rp.flags.1 rp.flags.2.1 rp.flags.2.2.1 rp.flags.2.2.2,?_⟩,trace⟩
  intro q hq
  rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset,rp.frame q]
  exact snap.2.2.2.2 q hq

private theorem resume (p : Prefix E k pc s₀ t u) (run : Run E n u dst)
    (atDst : At E (pc + 4#64) dst) (post : atSnap s₀ out dst)
    (log : Recorded plan E scope n u dst) :
    Resumed plan E scope k n pc s₀ u out dst :=
  ⟨⟨p.run.append run.toSysRun,atDst,post⟩,run,log⟩

/-- The child already charged its own RET. -/
theorem joinReturned (good : E.Safe) (det : CodeDet E.code)
    (row : CallRow plan E pc target) (p : Prefix E k pc s₀ t u)
    (child : Body plan E scope n pc target (pc + 4#64) s₀ t u Q) :
    ∃ v dst out, Entered plan E scope pc target s₀ t u v ∧
      Run E n v dst ∧ Recorded plan E scope n v dst ∧ Q v out ∧
      Resumed plan E scope k (n+1) pc s₀ u out dst := by
  obtain ⟨src,ent⟩ := enter (scope := scope) good det row p
  obtain ⟨d,body,stop,⟨w,post,snap⟩,trace⟩ := child src ent src ent.cursor rfl
  refine ⟨src,d,w,ent,body,trace,post,?_⟩
  rw [Nat.add_comm n 1]
  exact resume p (ent.run.append body) stop snap (ent.log.append trace)

/-- The child ends immediately before its RET. Keep the pre-RET endpoint
and the same NZCV, byte and register view on resumption. -/
theorem joinBefore (good : E.Safe) (det : CodeDet E.code) (row : CallRow plan E pc target)
    (ret : RetRow plan E finish) (fetch : ∃ w, E.code (pc + 4#64) w)
    (p : Prefix E k pc s₀ t u) (child : Body plan E scope n pc target finish s₀ t u Q)
    (lr : ∀ v w, Q v w → w.g[30] = (link pc t).g[30]) :
    ∃ v z dst out, Entered plan E scope pc target s₀ t u v ∧
      Run E n v z ∧ Recorded plan E scope n v z ∧ At E finish z ∧ atSnap s₀ out z ∧
      Q v out ∧ Run E 1 z dst ∧ Recorded plan E scope 1 z dst ∧
      Resumed plan E scope k (n+2) pc s₀ u out dst := by
  obtain ⟨src,ent⟩ := enter (scope := scope) good det row p
  obtain ⟨last,body,atRet,⟨w,post,snap⟩,trace⟩ := child src ent src ent.cursor rfl
  obtain ⟨d,step,stop,afterRet,retLog⟩ := internal (scope := scope)
    good det ret fetch atRet snap ((lr src w post).trans (link_lr pc t))
  refine ⟨src,last,d,w,ent,body,trace,atRet,snap,post,step,retLog,?_⟩
  rw [show n + 2 = 1 + n + 1 by omega]
  exact resume p ((ent.run.append body).append step) stop afterRet
    ((ent.log.append trace).append retLog)

/-- At the external return address the walk stops before fetching.
Every earlier step excludes the sentinel by SysRun.path. -/
theorem terminal (good : E.Safe) (det : CodeDet E.code) (ret : RetRow plan E finish)
    (p : Prefix E k finish s₀ t u) (low : E.ret.toNat < 2^55) (lr : t.g[30] = E.ret) :
    ∃ dst, SysRun E (k+1) s₀ dst ∧ dst.regs._PC = E.ret ∧ atSnap s₀ t dst ∧
      Run E 1 u dst ∧ Recorded plan E scope 1 u dst := by
  obtain ⟨d,placed⟩ := ret.placed
  obtain ⟨last,run,stop,snap,log⟩ := Recorded.stepReturn (P := scope)
    good det ret.code (by rwa [lr]) lr p.cursor p.snap placed
  exact ⟨last,p.run.append run.toSysRun,stop,snap,run,log⟩

end CertiFFI.Card.Entry.CallSafety.Return
end
