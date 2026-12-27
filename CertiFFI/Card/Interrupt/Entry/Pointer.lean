/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Early
public import CertiFFI.Card.Interrupt.Entry.Supply
public import CertiFFI.Card.Interrupt.Entry.Actual

/-! Interrupted runs of a function entered through a pointer. Until the first instruction commits,
an attempt may start with the BTYPE of the reference or with 0. After it the runs are paired as for
a direct call. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Entry
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard.V1ProcessFrame (Source)
open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open IsaWitness.Std (State)
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
set_option autoImplicit false

/-- `Matches` for a reference `p :: ps` whose first instruction may be retried with BTYPE 0. -/
inductive PointerMatches (P : VA → Prop) (k : LinuxK) (p : _root_.OSWitness.Machine.RunStep) (ps : List _root_.OSWitness.Machine.RunStep) :
    List _root_.OSWitness.Machine.RunStep → List LinuxK → List Source → Prop
  | pause {xs ks os l q st o} :
      o ≠ .user → reflects (p :: ps) st o → PointerMatches P k p ps xs (q :: ks) os →
      PointerMatches P k p ps (st :: xs) (l :: q :: ks) (o :: os)
  | commit {xs ks os l q} {st : _root_.OSWitness.Machine.RunStep} {o} :
      (o = .user ∨ ∃ t, o = .entry t) → st.pre.regs.PSTATE.EL = 0#2 → Saved p.pre st.pre →
      subchange p st o → Same P k p.post q st.post → Matches P k ps xs (q :: ks) os →
      PointerMatches P k p ps (st :: xs) (l :: q :: ks) (o :: os)

variable {P : VA → Prop} {Config : LinuxK → State → Prop} {k l m : LinuxK} {s t u z : State}
  {p st : _root_.OSWitness.Machine.RunStep} {ps xs : List _root_.OSWitness.Machine.RunStep} {ks : List LinuxK} {os : List Source} {o : Source}
  {ret : VA} {r : Launch} {D : DeploymentConstraints r.os}

theorem _root_.CertiFFI.Card.Interrupt.OpenStart.move {q : LinuxK} (h : OpenStart P k p l t) (g : Same P l t q u) :
    OpenStart P k p q u := by
  refine ⟨h.saved.trans (.of_eq g.regs),fun v hv => ?_⟩
  have eq := g.bytes v hv
  exact (h.bytes v hv).imp eq.symm.trans eq.symm.trans

/-- One action before the first instruction has committed. -/
private theorem advanceOpen {q : LinuxK} (h : candidate r D P Config l st o q)
    (attempt : FetchAttempt st o) (base : Config k p.pre) (valid : Config l st.pre)
    (sync : OpenStart P k p l st.pre) (form : OpenForm P Config k p) :
    Config q st.post ∧
    ((o ≠ .user ∧ reflects (p :: ps) st o ∧ OpenStart P k p q st.post) ∨
      ((o = .user ∨ ∃ t, o = .entry t) ∧ st.pre.regs.PSTATE.EL = 0#2 ∧ subchange p st o ∧
        Same P k p.post q st.post)) := by
  rcases h with ⟨rfl,_,_,_,rfl,cyc,el,last⟩ | ⟨ne,_,_,laws,restore⟩
  · have step := (form base l st.pre valid (.inr (attempt (.inl rfl))) sync el).2 st.post cyc
    unfold OpenOutcome at step
    rw [ite_eq_left last] at step
    refine ⟨step.2,.inr ⟨.inl rfl,el,fun v change => ?_,step.1.regs,step.1.bytes⟩⟩
    exact sync.changed step.1.impact ⟨change.1,by rw [ite_eq_left last]; exact change.2⟩
  refine ⟨restore.config,?_⟩
  cases o with
  | user => exact (ne rfl).elim
  | entry t =>
    have ent : EntryStep Rat st.pre t := laws.2.1
    have step := (form base l st.pre valid (.inr (attempt (.inr ⟨t,rfl⟩))) sync ent.2.1).2 t ent.1
    unfold OpenOutcome at step
    rw [ite_eq_right ent.2.2] at step
    have change : subchange p st (.entry t) := fun v change =>
      sync.changed (step.elim (fun c => c.impact) (fun b => b.impact))
        ⟨change.1,by rw [ite_eq_right ent.2.2]; exact change.2⟩
    have kept : Same P l t q st.post := restore.kept
    rcases step with ok | retry
    · exact .inr ⟨.inr ⟨t,rfl⟩,ent.2.1,change,Same.trans ⟨ok.regs,ok.bytes⟩ kept⟩
    · exact .inl ⟨ne,fun v hv => ⟨p,ps,rfl,change v hv⟩,(retry.start sync).move kept⟩
  | wake | repark | environment =>
    exact .inl ⟨ne,fun _ hv => False.elim hv.2,sync.move restore.kept⟩

/-- Compare a returning execution with the uninterrupted run `p :: ps`. -/
theorem simulateOpen {refK : List LinuxK} {refO : List Source}
    (actual : PathOf (atConfig r D P Config) l t xs ks os m u)
    (finish : CardReturned ret u) (before : ∀ a ∈ xs, ¬ CardReturned ret a.pre)
    (step : user r.main k p .user k) (ref : PathOf (user r.main) k p.post ps refK refO k z)
    (last : CardReturned ret z) (early : ∀ a ∈ p :: ps, ¬ CardReturned ret a.pre)
    (form : OpenForm P Config k p) (supply : Supported P Config k ps)
    (base : Config k p.pre) (next : Config k p.post) (cfg : Config l t)
    (sync : OpenStart P k p l t) :
    PointerMatches P k p ps xs ks os ∧ Same P k z m u ∧ Configured Config xs ks ∧
      FetchesOK xs os := by
  have low : p.pre.regs.PSTATE.EL = 0#2 := step.2.2.2.2.2.2.1
  induction actual with
  | nil => exact (early p (by simp) ⟨low,(sync.pc finish.1 low).symm.trans finish.2⟩).elim
  | @cons l q m t u st o tail kern labels eq action path ih =>
    subst t
    have later : ∀ a ∈ tail, ¬ CardReturned ret a.pre :=
      fun a ha => before a (List.mem_cons_of_mem st ha)
    have ksHead : ∃ rest, kern = q :: rest := by cases path <;> exact ⟨_,rfl⟩
    obtain ⟨_,rfl⟩ := ksHead
    obtain ⟨attempt,cand⟩ := action cfg
    have need : FetchNeed st o := fun hu el =>
      (form base l st.pre cfg (.inr (attempt (.inl hu))) sync el).1
    obtain ⟨valid,move⟩ := advanceOpen (ps := ps) (cand need) attempt base cfg sync form
    rcases move with ⟨pause,change,aligned⟩ | ⟨kind,el,change,aligned⟩
    · obtain ⟨matched,final,validTail,okTail⟩ := ih finish later valid aligned
      exact ⟨.pause pause change matched,final,validTail.cons cfg,okTail.cons need⟩
    · obtain ⟨matched,final,validTail,okTail⟩ := simulate path finish later ref last
        (fun a ha => early a (List.mem_cons_of_mem p ha)) supply next valid aligned.near
      exact ⟨.commit kind el sync.saved change aligned matched,final,validTail.cons cfg,
        okTail.cons need⟩

/-- Each observed change of a user byte lies in the write set of the uninterrupted run. -/
theorem PointerMatches.writes {A : VA → Prop} (h : PointerMatches P k p ps xs ks os)
    (safe : boundedWrites (fun _ => A) (p :: ps)) : attempts (fun _ => A) xs os := by
  have tail : boundedWrites (fun _ => A) ps := fun left a right eq =>
    safe (p :: left) a right (by rw [eq]; rfl)
  induction h with
  | pause _ change _ ih =>
    rintro (_|i) a src hp ho v ch
    · simp only [List.getElem?_cons_zero,Option.some.injEq] at hp ho
      subst a src
      obtain ⟨a,rest,eq,ne⟩ := change v ch
      exact safe [] a rest eq v ch.1 ne
    · exact ih i a src hp ho v ch
  | commit _ _ _ change _ rest =>
    rintro (_|i) a src hp ho v ch
    · simp only [List.getElem?_cons_zero,Option.some.injEq] at hp ho
      subst a src
      exact safe [] p ps rfl v ch.1 (change v ch)
    · exact rest.writes (stable_constant A) tail i a src hp ho v ch

/-- Every returning real execution ends like the uninterrupted run `p :: ps` and changes no byte
outside its write set. The entry state may have a nonzero BTYPE. -/
theorem pointerTransfer {M : RealSys} {C : ChipMemConfig} {A : VA → Prop}
    {refK : List LinuxK} {refO : List Source} (h : Inputs r D M C P Config)
    (step : user r.main k p .user k) (ref : PathOf (user r.main) k p.post ps refK refO k z)
    (last : CardReturned ret z) (early : ∀ a ∈ p :: ps, ¬ CardReturned ret a.pre)
    (form : OpenForm P Config k p) (supply : Supported P Config k ps) (base : Config k p.pre)
    (safe : boundedWrites (fun _ => A) (p :: ps))
    {ls : List (Option CycleObs × Source)} (real : RealPath M k p.pre xs ks ls l t)
    (fetch : Fetches xs ls) (finish : CardReturned ret t)
    (first : ∀ a ∈ xs, ¬ CardReturned ret a.pre) :
    Same P k z l t ∧ attempts (fun _ => A) xs (ls.map Prod.snd) := by
  have same : OpenStart P k p k p.pre := ⟨.of_eq rfl,fun _ _ => .inl rfl⟩
  obtain ⟨_,_,_,_,_,cycle,low,out⟩ := id step
  have own := (form base k p.pre base (.inl rfl) same low).2 p.post cycle
  unfold OpenOutcome at own
  rw [ite_eq_left out] at own
  obtain ⟨matched,final,_,_⟩ := simulateOpen (h.project real fetch) finish first
    step ref last early form supply base own.2 base same
  exact ⟨final,matched.writes safe⟩

end CertiFFI.Card.Interrupt.Entry
end
