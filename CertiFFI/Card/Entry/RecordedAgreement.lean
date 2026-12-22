/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.RecordedContract
public import CertiFFI.Card.Walk.FormReplay
public import CertiFFI.Card.Walk.TerminalRet

/-! Compare actual executions up to a common first return. The functional
proof may use a smaller code image than the recorded caller. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard.SealStep
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Translate CalleeFrame
set_option autoImplicit false

variable {E F : Env} {n m : Nat} {s t u : State} {dst pc : BitVec 64}

private def Before (k : LinuxK) (s t : State) (dst : BitVec 64) :=
  ∃ xs ks os, PathOf (cycleEdge 0) k s xs ks os k t ∧ ∀ q ∈ xs, q.pre.regs._PC ≠ dst

private theorem throughRet (k : LinuxK) (r : Before k s t dst) (ne : pc ≠ dst)
    (safe : E.Safe) (det : CodeDet E.code) (mem : E.code pc retX30Word)
    (atRet : At E pc t) (lr : t.regs.gpr[30] = dst) (low : dst.toNat < 2^55) :
    ∃ xs p ks os v, PathOf (cycleEdge 0) k s (xs ++ [p]) ks os k v ∧
      (∀ q ∈ xs ++ [p], q.pre.regs._PC ≠ dst) ∧ v.regs._PC = dst ∧ p.pre = t := by
  let snap : StateSnap := ⟨t.regs.gpr,t.regs.SP_EL0,none,el0ReadByte? (seeReset t)⟩
  have h : atSnap t snap t := ⟨.refl _,rfl,rfl,True.intro,fun _ _ => rfl⟩
  obtain ⟨v,last,done,_⟩ := terminalRet safe det mem (by change t.regs.gpr[30].toNat < _; rwa [lr]) t atRet h
  obtain ⟨xs,_,_,a,each⟩ := r
  obtain ⟨ys,_,_,b,len,one⟩ := last.path 0 k
  cases ys with
  | nil => cases len
  | cons p tail =>
    have nil : tail = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj len)
    subst tail
    obtain ⟨_,_,path⟩ := Table.concat a b
    have pre : p.pre = t := by cases b with | cons pos _ _ => exact pos
    refine ⟨xs,p,_,_,v,path,?_,done.trans lr,pre⟩
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact each q hq
      · rw [List.mem_singleton.mp hq,pre,atRet.1]
        exact ne

/-- Equality before RET, without assuming equal durations or an executable sentinel. -/
private theorem sameBeforeRet (k : LinuxK) (left : Before k s t dst) (right : Before k s u dst)
    (ne : pc ≠ dst)
    (safe : E.Safe) (safe' : F.Safe) (det : CodeDet E.code) (det' : CodeDet F.code)
    (mem : E.code pc retX30Word) (mem' : F.code pc retX30Word)
    (a : At E pc t) (b : At F pc u)
    (lr : t.regs.gpr[30] = dst) (lr' : u.regs.gpr[30] = dst) (low : dst.toNat < 2^55) :
    t = u := by
  obtain ⟨xs,p,_,_,_,x,hx,dx,px⟩ := throughRet k left ne safe det mem a lr low
  obtain ⟨ys,q,_,_,_,y,hy,dy,qy⟩ := throughRet k right ne safe' det' mem' b lr' low
  have eq := congrArg List.reverse (sameStoppingSteps x y hx hy dx dy)
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.cons_append,List.cons.injEq] at eq
  exact px.symm.trans ((congrArg RunStep.pre eq.1).trans qy)

/-- Hide only the caller continuation from the functional proof. All code
and permissions seen by the actual recorded run stay unchanged. -/
def stopAt (E : Env) (dst : BitVec 64) : Env :=
  { E with code := fun p w => E.code p w ∧ p ≠ dst, ret := dst }

theorem stopAt_safe (safe : E.Safe) (dst : BitVec 64) : (stopAt E dst).Safe :=
  ⟨fun p w h => safe.region p w h.1,fun _ _ h => h.2,
   fun p w h => safe.low p w h.1,fun p w h => safe.clear p w h.1⟩

theorem stopAt_det (det : CodeDet E.code) (dst : BitVec 64) :
    CodeDet (stopAt E dst).code :=
  fun p w v h g => det p w v h.1 g.1

theorem stopAt_at (a : At E pc s) (ne : pc ≠ dst) : At (stopAt E dst) pc s := by
  obtain ⟨pos,w,mem,cur⟩ := a
  exact ⟨pos,w,⟨mem,ne⟩,cur.ready,cur.small,cur.bt,cur.sep,fun p v h => cur.image p v h.1⟩

/-- The recorded body restores LR and uses a local plan that omits the
continuation. Recover the functional post on that very run, then embed
the local plan into the common plan. -/
theorem RecordedContract.withFunctional {body plan : AccessPlan} {scope : BitVec 64 → Prop}
    {entry : BitVec 64} {P A Q R : State → Prop} (k : LinuxK)
    (safe : E.Safe) (det : CodeDet E.code) (mem : E.code pc retX30Word)
    (startNe : entry ≠ dst) (exitNe : pc ≠ dst) (low : dst.toNat < 2^55)
    (absent : body dst = none)
    (embed : ∀ addr row, body addr = some row → plan addr = some row)
    (walk : RecordedContract body E scope entry pc P R)
    (correct : Contract (stopAt E dst) entry pc A Q)
    (input : ∀ s, P s → A s)
    (link : ∀ t, R t → t.regs.gpr[30] = dst)
    (restored : ∀ u, Q u → u.regs.gpr[30] = dst) :
    RecordedContract plan E scope entry pc P (fun t => R t ∧ Q t) := by
  intro s start h
  obtain ⟨n,t,r,a,rt,log⟩ := walk s start h
  obtain ⟨m,u,f,b,qu⟩ := correct s (stopAt_at start startNe) (input s h)
  have left : Before k s t dst := by
    obtain ⟨xs,_,_,path,_,each⟩ := log.visits 0 k
    refine ⟨xs,_,_,path,?_⟩
    intro p hp eq
    obtain ⟨_,_,_,_,pos,_⟩ := each p hp
    rw [eq,absent] at pos
    contradiction
  have right : Before k s u dst := by
    obtain ⟨xs,_,_,path,_,each⟩ := f.path 0 k
    exact ⟨xs,_,_,path,fun p hp => (each p hp).1⟩
  have eq := sameBeforeRet k left right exitNe safe (stopAt_safe safe dst)
    det (stopAt_det det dst) mem ⟨mem,exitNe⟩ a b (link t rt) (restored u qu) low
  exact ⟨n,t,r,a,⟨rt,eq.symm ▸ qu⟩,log.extend embed⟩
end CertiFFI.Card.Entry
end
