/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupt

public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard.V1ProcessFrame (Source)
open OSWitness.Standard.SealStep (PathOf)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (CardReturned)
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open IsaWitness.Std (State)
set_option autoImplicit false

variable {P : VA → Prop} {Config : LinuxK → State → Prop}
  {k l q : LinuxK} {s t : State} {ps xs : List RunStep} {ks : List LinuxK} {os : List Source}

variable {W : List RunStep → VA → Prop}

theorem stable_constant (A : VA → Prop) : StableWrites (fun _ => A) :=
  fun _ _ _ _ h => h

/-- An earlier completed allocation remains in the interrupted prefix. -/
theorem Includes.priorPost {priorP bs : List RunStep} (e : Includes priorP bs)
    {p : RunStep} (hp : p ∈ priorP) :
    ∃ u ∈ bs, u.pre.regs.PSTATE.EL = 0#2 ∧ userRegs p.pre = userRegs u.pre ∧
      userRegs p.post = userRegs u.post := by
  induction e with
  | nil => simp at hp
  | skip st _ ih =>
    obtain ⟨u,mem,h⟩ := ih hp
    exact ⟨u,List.mem_append_left _ mem,h⟩
  | @add priorP bs a b _ regs el post ih =>
    rcases List.mem_append.mp hp with m|m
    · obtain ⟨u,mem,h⟩ := ih m
      exact ⟨u,List.mem_append_left _ mem,h⟩
    · cases List.mem_singleton.mp m
      exact ⟨b,by simp,el,regs,post⟩

theorem Includes.prior {priorP bs : List RunStep} (e : Includes priorP bs)
    {p : RunStep} (hp : p ∈ priorP) :
    ∃ u ∈ bs, u.pre.regs.PSTATE.EL = 0#2 ∧ userRegs p.pre = userRegs u.pre := by
  obtain ⟨u,mem,el,regs,_⟩ := e.priorPost hp
  exact ⟨u,mem,el,regs⟩

private theorem bounds {priorP bs : List RunStep} (stable : StableWrites W)
    (matchPath : Matches P k ps xs ks os) (hist : Includes priorP bs)
    (safe : boundedWrites W (priorP ++ ps)) :
    ∀ i st o, xs[i]? = some st → os[i]? = some o →
      ∀ v, delta st o v → TagClosed (W (bs ++ xs.take i)) v := by
  induction matchPath generalizing priorP bs with
  | nil => intro i st o h; simp at h
  | @pause ps xs ks os l q st o _ change _ ih =>
    rintro (_|i) p src hp ho v ch
    · simp only [List.getElem?_cons_zero,Option.some.injEq] at hp ho
      subst p src
      obtain ⟨a,rest,rfl,ne⟩ := change v ch
      simpa using stable _ _ hist v (safe priorP a rest rfl v ch.1 ne)
    · simpa using ih (hist.skip st) safe i p src hp ho v ch
  | @commit ps xs ks os l q a st o _ el regs change same _ ih =>
    rintro (_|i) p src hp ho v ch
    · simp only [List.getElem?_cons_zero,Option.some.injEq] at hp ho
      subst p src
      simpa using stable _ _ hist v (safe priorP a ps rfl v ch.1 (change v ch))
    · have shifted : boundedWrites W ((priorP ++ [a]) ++ ps) := by simpa using safe
      simpa using ih (hist.add regs el same.regs) shifted i p src hp ho v ch

/-- Bound each observed user byte change, even on a fault. Same-value
stores are invisible. The grant uses the actual preceding actions. -/
theorem Matches.writes (m : Matches P k ps xs ks os) (stable : StableWrites W)
    (safe : boundedWrites W ps) : attempts W xs os := by
  intro i st o hp ho v ch
  simpa using bounds stable m .nil safe i st o hp ho v ch

/-- Each uninterrupted position has a committed counterpart at a raw
index at least as large. At that exact kernel index every protected byte
(including each destination in P) has the committed logical value. -/
theorem Matches.atCommit (m : Matches P k ps xs ks os) {i : Nat} {p : RunStep}
    (pos : ps[i]? = some p) :
    ∃ j st o q, i ≤ j ∧ xs[j]? = some st ∧ os[j]? = some o ∧ ks[j+1]? = some q ∧
      (o = .user ∨ ∃ t, o = .entry t) ∧ userRegs p.pre = userRegs st.pre ∧
      subchange p st o ∧ Same P k p.post q st.post := by
  induction m generalizing i with
  | nil => simp at pos
  | pause _ _ _ ih =>
    obtain ⟨j,st,o,q,le,h⟩ := ih pos
    exact ⟨j+1,st,o,q,Nat.le.step le,h⟩
  | commit kind _ regs sub eq _ ih =>
    cases i with
    | zero =>
      cases Option.some.inj pos
      exact ⟨0,_,_,_,Nat.le_refl _,rfl,rfl,rfl,kind,regs,sub,eq⟩
    | succ i =>
      obtain ⟨j,st,o,q,le,h⟩ := ih (i := i) pos
      exact ⟨j+1,st,o,q,Nat.succ_le_succ le,h⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
