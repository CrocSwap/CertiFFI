/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupt
public import CertiFFI.Card.Interrupt.FetchOffGICDefs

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

variable {p st : RunStep} {o : Source} {ret : VA} {r : LaunchRecord}
    {D : DeploymentConstraints r.os}

theorem Same.trans (h : Same P k s l t) {u : State} (g : Same P l t q u) :
    Same P k s q u :=
  ⟨h.regs.trans g.regs,fun v hv => (h.bytes v hv).trans (g.bytes v hv)⟩

theorem Same.near (h : Same P k s l t) : Near P k s ps l t :=
  ⟨h.regs,fun v hv => .inl (h.bytes v hv).symm⟩

theorem Near.move {u : State} (h : Near P k s ps l t) (g : Same P l t q u) :
    Near P k s ps q u := by
  refine ⟨h.regs.trans g.regs,fun v hv => ?_⟩
  rw [← g.bytes v hv]
  exact h.bytes v hv

theorem Near.head {ys : List RunStep} (h : Near P k s (p :: ps) l t) :
    Near P k s (p :: ys) l t := by
  refine ⟨h.regs,fun v hv => ?_⟩
  rcases h.bytes v hv with e|⟨a,b,eq,e⟩
  · exact .inl e
  · cases eq
    exact .inr ⟨_,_,rfl,e⟩

theorem Near.done (h : Near P k s [] l t) : Same P k s l t := by
  refine ⟨h.regs,fun v hv => ?_⟩
  rcases h.bytes v hv with e|⟨_,_,eq,_⟩
  · exact e.symm
  · cases eq

private theorem pcEq (regs : userRegs s = userRegs t)
    (a : s.regs.PSTATE.EL = 0#2) (b : t.regs.PSTATE.EL = 0#2) :
    s.regs._PC = t.regs._PC := by
  have eq := congrArg (fun u => u.pc) regs
  simpa only [userRegs,IsaWitness.Std.UserView.projRegs,a,b,beq_self_eq_true,ite_true] using eq

/-- A current-PC check for either kind of instruction attempt. -/
@[expose] def FetchAttempt (st : RunStep) (o : Source) : Prop :=
  (o = .user ∨ ∃ t, o = .entry t) → NoResidual.AtFetch st.pre

private theorem advance (h : candidate r D P Config l st o q) (attempt : FetchAttempt st o)
    (base : Config k s) (valid : Config l st.pre) (sync : Near P k s ps l st.pre)
    (supply : Supported P Config k ps)
    (head : st.pre.regs.PSTATE.EL = 0#2 → ∃ p rest, ps = p :: rest ∧ p.pre = s) :
    Config q st.post ∧
    ((o ≠ .user ∧ reflects ps st o ∧ Near P k s ps q st.post) ∨
      ∃ p rest, ps = p :: rest ∧ (o = .user ∨ ∃ t, o = .entry t) ∧
        st.pre.regs.PSTATE.EL = 0#2 ∧ subchange p st o ∧ Same P k p.post q st.post) := by
  rcases h with ⟨rfl,_,_,_,rfl,cyc,el,last⟩ | ⟨ne,_,_,laws,restore⟩
  · obtain ⟨p,rest,rfl,rfl⟩ := head el
    obtain ⟨post,change,cfg⟩ :=
      (supply p (by simp)).cycle base l st valid (.inr (attempt (.inl rfl))) sync.head cyc el last
    exact ⟨cfg,.inr ⟨p,rest,rfl,.inl rfl,el,change,post⟩⟩
  refine ⟨restore.config,?_⟩
  cases o with
  | user => exact (ne rfl).elim
  | entry t =>
    have ent : EntryStep Rat st.pre t := laws.2.1
    obtain ⟨p,rest,rfl,rfl⟩ := head ent.2.1
    obtain ⟨effect,change⟩ := (supply p (by simp)).entry base l st t valid (.inr (attempt (.inr ⟨t,rfl⟩))) sync.head ent
    have kept : Same P l t q st.post := restore.kept
    rcases effect with ok|retry
    · exact .inr ⟨p,rest,rfl,.inr ⟨t,rfl⟩,ent.2.1,change,ok.trans kept⟩
    · exact .inl ⟨ne,fun v hv => ⟨p,rest,rfl,change v hv⟩,retry.head.move kept⟩
  | wake | repark | environment =>
    exact .inl ⟨ne,fun _ hv => False.elim hv.2,sync.move restore.kept⟩

/-- D2785: a user step at EL0 needs the fetch at its pre-state PC to be off
the GIC window before its cycle is classified (the architecture's origin
theorem takes it at the cycle's start state). -/
@[expose] def FetchNeed (st : RunStep) (o : Source) : Prop :=
  o = .user → st.pre.regs.PSTATE.EL = 0#2 → CertiFFI.Card.Interrupt.FetchNoGIC.FetchOffGIC st.pre

/-- Every step of a simulated path met its fetch need. -/
@[expose] def FetchesOK (xs : List RunStep) (os : List Source) : Prop :=
  ∀ (i : Nat) st o, xs[i]? = some st → os[i]? = some o → FetchNeed st o

private theorem FetchesOK.cons {st : RunStep} {o : Source} {xs : List RunStep} {os : List Source}
    (head : FetchNeed st o) (tail : FetchesOK xs os) : FetchesOK (st :: xs) (o :: os) := by
  rintro (_|i) p m hp hm
  · simp only [List.getElem?_cons_zero,Option.some.injEq] at hp hm
    subst_vars
    exact head
  · exact tail i p m hp hm

/-- The pre-state and kernel index at each position satisfy the same
configuration that was threaded through the simulation. -/
@[expose] def Configured (C : LinuxK → State → Prop) (xs : List RunStep) (ks : List LinuxK) : Prop :=
  ∀ (i : Nat) (st : RunStep) (k : LinuxK), xs[i]? = some st → ks[i]? = some k → C k st.pre

private theorem Configured.cons {C : LinuxK → State → Prop} {st : RunStep}
    {xs : List RunStep} {l : LinuxK} {ks : List LinuxK}
    (head : C l st.pre) (tail : Configured C xs ks) : Configured C (st :: xs) (l :: ks) := by
  rintro (_|i) p m hp hm
  · simp only [List.getElem?_cons_zero,Option.some.injEq] at hp hm
    subst_vars
    exact head
  · exact tail i p m hp hm

/-- Classify an edge only after reaching its pre-state. The simulation
supplies this input before consuming the edge, even on retries. -/
@[expose] def atConfig (r : LaunchRecord) (D : DeploymentConstraints r.os)
    (P : VA → Prop) (Config : LinuxK → State → Prop) : Edge :=
  fun k st o l => Config k st.pre → FetchAttempt st o ∧ (FetchNeed st o → candidate r D P Config k st o l)

/-- Compare a returning execution to a first-return uninterrupted run.
The latter can end while the former is parked. Only silent actions can
then precede the actual return. -/
theorem simulate {z u : State} {refK : List LinuxK} {refO : List Source} {m : LinuxK}
    (actual : PathOf (atConfig r D P Config) l t xs ks os m u)
    (finish : CardReturned ret u) (before : ∀ a ∈ xs, ¬ CardReturned ret a.pre)
    (ref : PathOf (user r.main) k s ps refK refO k z)
    (last : CardReturned ret z) (early : ∀ p ∈ ps, ¬ CardReturned ret p.pre)
    (supply : Supported P Config k ps) (base : Config k s) (cfg : Config l t)
    (sync : Near P k s ps l t) :
    Matches P k ps xs ks os ∧ Same P k z m u ∧ Configured Config xs ks ∧ FetchesOK xs os := by
  induction actual generalizing s ps refK refO with
  | nil =>
    cases ref with
    | nil => exact ⟨.nil _,sync.done,by simp [Configured],by simp [FetchesOK]⟩
    | @cons _ _ _ _ _ p _ _ _ _ eq step _ =>
      subst_vars
      exact (early p (by simp) ⟨step.2.2.2.2.2.2.1,
        (pcEq sync.regs step.2.2.2.2.2.2.1 finish.1).trans finish.2⟩).elim
  | @cons l q m t u st o tail kern labels eq action next ih =>
    subst t
    have notYet := before st (by simp)
    have later : ∀ a ∈ tail, ¬ CardReturned ret a.pre :=
      fun a ha => before a (List.mem_cons_of_mem st ha)
    have head : st.pre.regs.PSTATE.EL = 0#2 → ∃ p rest, ps = p :: rest ∧ p.pre = s := by
      intro el
      cases ref with
      | nil => exact (notYet ⟨el,(pcEq sync.regs last.1 el).symm.trans last.2⟩).elim
      | cons eq _ _ => exact ⟨_,_,rfl,eq⟩
    have ksHead : ∃ rest, kern = q :: rest := by cases next <;> exact ⟨_,rfl⟩
    obtain ⟨_,rfl⟩ := ksHead
    obtain ⟨attempt,cand⟩ := action cfg
    have need : FetchNeed st o := by
      intro hu el
      obtain ⟨p,rest,rfl,rfl⟩ := head el
      exact (supply p (by simp)).fetch base l st cfg (.inr (attempt (.inl hu))) sync.head el
    obtain ⟨valid,move⟩ := advance (cand need) attempt base cfg sync supply head
    rcases move with ⟨pause,change,aligned⟩|⟨p,rest,rfl,kind,el,change,aligned⟩
    · obtain ⟨matched,final,validTail,okTail⟩ := ih finish later ref early supply base valid aligned
      exact ⟨.pause pause change matched,final,validTail.cons cfg,okTail.cons need⟩
    · cases ref with
      | cons eq step path =>
        have same := step.2.2.2.2.1
        subst_vars
        have nextBase : Config _ p.post :=
          ((supply p (by simp)).cycle base _ p base (.inl rfl) ⟨rfl,fun _ _ => .inl rfl⟩ step.2.2.2.2.2.1
            step.2.2.2.2.2.2.1 step.2.2.2.2.2.2.2).2.2
        obtain ⟨matched,final,validTail,okTail⟩ := ih finish later path
          (fun a ha => early a (List.mem_cons_of_mem p ha))
          (fun a ha => supply a (List.mem_cons_of_mem p ha)) nextBase valid aligned.near
        exact ⟨.commit kind el sync.regs change aligned matched,final,validTail.cons cfg,
          okTail.cons need⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
