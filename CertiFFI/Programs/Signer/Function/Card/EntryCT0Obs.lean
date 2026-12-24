/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.EntryCT0
public import CertiFFI.Card.Interrupt.Entry.Simulation
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.Launch

/-! # CT0 (b), step B2: retirements of an actual path

`simulate` (`EntryCard.Simulation`) pairs an actual first-return path with its uninterrupted
reference by `Matches`, which keeps user registers only at committed steps. `CMatch` refines it:
every pause step retires nothing (`retiredAt = none`), and every commit step retires at a state
`e` with its configuration, candidate action and register synchronisation kept. `progPCs_of_cmatch`
then turns a per-commit PC fact into the whole path's retired-PC sequence. -/

public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.CT0
open CertiFFI.Card.Interrupt.Entry
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard OSWitness.Standard.SealStep OSWitness.Deploy.MemLink
open OSWitness.Standard.V1ProcessFrame (Source)
open OSWitness.Standard.SealStep (PathOf)
open IsaWitness.Std (State)
set_option autoImplicit false

variable {r : LaunchRecord} {D : DeploymentConstraints r.os} {P : VA → Prop}
  {Config : LinuxK → State → Prop}

/-- What a committed actual step keeps about itself: its configuration and action, the register
synchronisation with its reference step, and the state its retirement ends in. -/
@[expose] def CommitAt (r : LaunchRecord) (D : DeploymentConstraints r.os) (P : VA → Prop)
    (Config : LinuxK → State → Prop) (k : LinuxK) (p : RunStep) (l : LinuxK) (st : RunStep)
    (o : Source) (q : LinuxK) (e : State) : Prop :=
  Config l st.pre ∧ candidate r D P Config l st o q ∧ FetchAttempt st o ∧
    st.pre.regs.PSTATE.EL = 0#2 ∧ Near P k p.pre [p] l st.pre ∧
    retiredAt st o = some e ∧ (∃ m, Same P k p.post m e) ∧ Same P k p.post q st.post

/-- `Matches` with each step's retirement classified. -/
inductive CMatch (r : LaunchRecord) (D : DeploymentConstraints r.os) (P : VA → Prop)
    (Config : LinuxK → State → Prop) (k : LinuxK) :
    List RunStep → List RunStep → List LinuxK → List Source → Prop
  | nil (l) : CMatch r D P Config k [] [] [l] []
  | pause {ps xs ks os l q st o} :
      retiredAt st o = none → CMatch r D P Config k ps xs (q :: ks) os →
      CMatch r D P Config k ps (st :: xs) (l :: q :: ks) (o :: os)
  | commit {ps xs ks os l q e} {p st : RunStep} {o} :
      CommitAt r D P Config k p l st o q e → CMatch r D P Config k ps xs (q :: ks) os →
      CMatch r D P Config k (p :: ps) (st :: xs) (l :: q :: ks) (o :: os)

private theorem pcOf {s : State} (el : s.regs.PSTATE.EL = 0#2) : (userRegs s).pc = s.regs._PC := by
  simp only [userRegs, IsaWitness.Std.UserView.projRegs, el, beq_self_eq_true, ite_true]

/-- Per-commit PCs give the path's retired-PC sequence, one per reference step. -/
theorem progPCs_of_cmatch {k : LinuxK} {G : RunStep → BitVec 64}
    {ps xs : List RunStep} {ks : List LinuxK} {ls : List (Option CycleObs × Source)}
    (m : CMatch r D P Config k ps xs ks (ls.map Prod.snd))
    (obs : ∀ p l st o q e, p ∈ ps → CommitAt r D P Config k p l st o q e →
      st.pre.regs._PC = G p) :
    progPCs xs ls = ps.map G := by
  generalize hos : ls.map Prod.snd = os at m
  induction m generalizing ls with
  | nil => cases ls with
    | nil => rfl
    | cons _ _ => simp at hos
  | @pause ps xs ks os l q st o none _ ih =>
    cases ls with
    | nil => simp at hos
    | cons lb ls =>
      simp only [List.map_cons, List.cons.injEq] at hos
      obtain ⟨h1, h2⟩ := hos
      have tail := ih obs h2
      simp only [progPCs] at tail ⊢
      rw [List.zip_cons_cons, List.filterMap_cons, h1, none]
      exact tail
  | @commit ps xs ks os l q e p st o c _ ih =>
    cases ls with
    | nil => simp at hos
    | cons lb ls =>
      simp only [List.map_cons, List.cons.injEq] at hos
      obtain ⟨h1, h2⟩ := hos
      have tail := ih (fun p' l' st' o' q' e' hp => obs p' l' st' o' q' e' (List.mem_cons_of_mem _ hp)) h2
      simp only [progPCs, List.map_cons] at tail ⊢
      rw [List.zip_cons_cons, List.filterMap_cons, h1, c.2.2.2.2.2.1]
      simp only [Option.map_some]
      rw [obs p l st o q e (List.mem_cons_self ..) c]
      exact congrArg _ tail

variable {k l q : LinuxK} {s t : State} {ps xs : List RunStep} {ks : List LinuxK}
  {os : List Source} {p st : RunStep} {o : Source} {ret : VA}

private theorem pcEq' (regs : userRegs s = userRegs t)
    (a : s.regs.PSTATE.EL = 0#2) (b : t.regs.PSTATE.EL = 0#2) :
    s.regs._PC = t.regs._PC := by
  rw [← pcOf a, ← pcOf b, regs]

/-- `Simulation.advance` with the retirement of the step kept. -/
private theorem advanceC (h : candidate r D P Config l st o q) (attempt : FetchAttempt st o)
    (base : Config k s) (valid : Config l st.pre) (sync : Near P k s ps l st.pre)
    (supply : Supported P Config k ps)
    (head : st.pre.regs.PSTATE.EL = 0#2 → ∃ p rest, ps = p :: rest ∧ p.pre = s)
    (refHead : ∀ p rest, ps = p :: rest → p.pre.regs.PSTATE.EL = 0#2 ∧
      p.post.regs.PSTATE.EL = 0#2 ∧ p.post.regs._PC ≠ p.pre.regs._PC) :
    Config q st.post ∧
    ((o ≠ .user ∧ reflects ps st o ∧ Near P k s ps q st.post ∧ retiredAt st o = none) ∨
      ∃ p rest, ps = p :: rest ∧ (o = .user ∨ ∃ t, o = .entry t) ∧
        st.pre.regs.PSTATE.EL = 0#2 ∧ subchange p st o ∧ Same P k p.post q st.post ∧
        ∃ e, retiredAt st o = some e ∧ ∃ m, Same P k p.post m e) := by
  rcases h with ⟨rfl,_,_,_,rfl,cyc,el,last⟩ | ⟨ne,_,_,laws,restore⟩
  · obtain ⟨p,rest,rfl,rfl⟩ := head el
    obtain ⟨post,change,cfg⟩ :=
      (supply p (by simp)).cycle base l st valid (.inr (attempt (.inl rfl))) sync.head cyc el last
    exact ⟨cfg,.inr ⟨p,rest,rfl,.inl rfl,el,change,post,st.post,rfl,_,post⟩⟩
  refine ⟨restore.config,?_⟩
  cases o with
  | user => exact (ne rfl).elim
  | entry t =>
    have ent : EntryStep Rat st.pre t := laws.2.1
    obtain ⟨p,rest,rfl,rfl⟩ := head ent.2.1
    obtain ⟨pel,qel,moves⟩ := refHead p rest rfl
    have stPC : st.pre.regs._PC = p.pre.regs._PC := (pcEq' sync.regs pel ent.2.1).symm
    obtain ⟨effect,change⟩ := (supply p (by simp)).entry base l st t valid (.inr (attempt (.inr ⟨t,rfl⟩))) sync.head ent
    have kept : Same P l t q st.post := restore.kept
    rcases effect with ok|retry
    · have tPC : (userRegs t).pc = p.post.regs._PC := by rw [← ok.regs, pcOf qel]
      have ret : retiredAt st (.entry t) = some t := by
        simp only [retiredAt, tPC, stPC]
        exact ite_eq_left moves
      exact .inr ⟨p,rest,rfl,.inr ⟨t,rfl⟩,ent.2.1,change,ok.trans kept,t,ret,_,ok⟩
    · have tPC : (userRegs t).pc = p.pre.regs._PC := by rw [← retry.regs, pcOf pel]
      have ret : retiredAt st (.entry t) = none := by
        simp only [retiredAt, tPC, stPC]
        exact ite_eq_right (fun h => h rfl)
      exact .inl ⟨ne,fun v hv => ⟨p,rest,rfl,change v hv⟩,retry.head.move kept,ret⟩
  | wake | repark | environment =>
    exact .inl ⟨ne,fun _ hv => False.elim hv.2,sync.move restore.kept,rfl⟩

private theorem configuredCons {C : LinuxK → State → Prop} {st : RunStep}
    {xs : List RunStep} {l : LinuxK} {ks : List LinuxK}
    (head : C l st.pre) (tail : Configured C xs ks) : Configured C (st :: xs) (l :: ks) := by
  rintro (_|i) p m hp hm
  · simp only [List.getElem?_cons_zero,Option.some.injEq] at hp hm
    subst_vars
    exact head
  · exact tail i p m hp hm

/-- `Simulation.simulate` with every step's retirement classified (`CMatch`). The reference
steps must each move the PC (no instruction of the card branches to itself). -/
theorem simulateC {z u : State} {refK : List LinuxK} {refO : List Source} {m : LinuxK}
    (actual : PathOf (atConfig r D P Config) l t xs ks os m u)
    (finish : CardReturned ret u) (before : ∀ a ∈ xs, ¬ CardReturned ret a.pre)
    (ref : PathOf (user r.main) k s ps refK refO k z)
    (last : CardReturned ret z) (early : ∀ p ∈ ps, ¬ CardReturned ret p.pre)
    (moves : ∀ p ∈ ps, p.post.regs._PC ≠ p.pre.regs._PC)
    (supply : Supported P Config k ps) (base : Config k s) (cfg : Config l t)
    (sync : Near P k s ps l t) :
    CMatch r D P Config k ps xs ks os ∧ Same P k z m u ∧ Configured Config xs ks := by
  induction actual generalizing s ps refK refO with
  | nil =>
    cases ref with
    | nil => exact ⟨.nil _,sync.done,by simp [Configured]⟩
    | @cons _ _ _ _ _ p _ _ _ _ eq step _ =>
      subst_vars
      exact (early p (by simp) ⟨step.2.2.2.2.2.2.1,
        (pcEq' sync.regs step.2.2.2.2.2.2.1 finish.1).trans finish.2⟩).elim
  | @cons l q m t u st o tail kern labels eq action next ih =>
    subst t
    have notYet := before st (by simp)
    have later : ∀ a ∈ tail, ¬ CardReturned ret a.pre :=
      fun a ha => before a (List.mem_cons_of_mem st ha)
    have head : st.pre.regs.PSTATE.EL = 0#2 → ∃ p rest, ps = p :: rest ∧ p.pre = s := by
      intro el
      cases ref with
      | nil => exact (notYet ⟨el,(pcEq' sync.regs last.1 el).symm.trans last.2⟩).elim
      | cons eq _ _ => exact ⟨_,_,rfl,eq⟩
    have refHead : ∀ p rest, ps = p :: rest → p.pre.regs.PSTATE.EL = 0#2 ∧
        p.post.regs.PSTATE.EL = 0#2 ∧ p.post.regs._PC ≠ p.pre.regs._PC := by
      intro p rest hps
      subst hps
      cases ref with
      | cons _ step _ =>
        exact ⟨step.2.2.2.2.2.2.1,step.2.2.2.2.2.2.2,moves p (by simp)⟩
    have ksHead : ∃ rest, kern = q :: rest := by cases next <;> exact ⟨_,rfl⟩
    obtain ⟨_,rfl⟩ := ksHead
    obtain ⟨attempt,cand⟩ := action cfg
    have need : FetchNeed st o := by
      intro hu el
      obtain ⟨p,rest,rfl,rfl⟩ := head el
      exact (supply p (by simp)).fetch base l st cfg (.inr (attempt (.inl hu))) sync.head el
    obtain ⟨valid,move⟩ := advanceC (cand need) attempt base cfg sync supply head refHead
    rcases move with ⟨_,_,aligned,none⟩|⟨p,rest,rfl,_,el,_,aligned,e,ret,same⟩
    · obtain ⟨matched,final,validTail⟩ := ih finish later ref early moves supply base valid aligned
      exact ⟨.pause none matched,final,configuredCons cfg validTail⟩
    · cases ref with
      | cons eq step path =>
        have same' := step.2.2.2.2.1
        subst_vars
        have nextBase : Config _ p.post :=
          ((supply p (by simp)).cycle base _ p base (.inl rfl) ⟨rfl,fun _ _ => .inl rfl⟩ step.2.2.2.2.2.1
            step.2.2.2.2.2.2.1 step.2.2.2.2.2.2.2).2.2
        obtain ⟨matched,final,validTail⟩ := ih finish later path
          (fun a ha => early a (List.mem_cons_of_mem p ha))
          (fun a ha => moves a (List.mem_cons_of_mem p ha))
          (fun a ha => supply a (List.mem_cons_of_mem p ha)) nextBase valid aligned.near
        exact ⟨.commit ⟨cfg,cand need,attempt,el,sync.head,ret,same,aligned⟩ matched,
          final,configuredCons cfg validTail⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.CT0
end
