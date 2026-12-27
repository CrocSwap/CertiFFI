/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.Interrupted
public import CertiFFI.Card.Interrupt.Entry.Shared

/-! What a certificate says about interrupted calls: every real run, also one that is still going on, and also while others
write to memory outside the declared part. `cover` is `lift` with this content. -/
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

variable {P : VA → Prop} {Config : LinuxK → State → Prop} {k l m : LinuxK} {s t u z : State}
  {p st : _root_.OSWitness.Machine.RunStep} {ps xs : List _root_.OSWitness.Machine.RunStep} {ks : List LinuxK} {os : List Source} {o : Source}
  {ret : VA} {r : Launch} {D : DeploymentConstraints r.os}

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

theorem Along.writes {A : VA → Prop} {todo : List _root_.OSWitness.Machine.RunStep} (h : Along P k ps xs ks os todo)
    (safe : boundedWrites (fun _ => A) ps) : attempts (fun _ => A) xs os := by
  induction h with
  | stop => intro i a src hp; simp at hp
  | pause _ change _ ih =>
    rintro (_|i) a src hp ho v ch
    · simp only [List.getElem?_cons_zero,Option.some.injEq] at hp ho
      subst a src
      obtain ⟨a,rest,eq,ne⟩ := change v ch
      exact safe [] a rest eq v ch.1 ne
    · exact ih safe i a src hp ho v ch
  | @commit ps _ _ _ _ _ _ p _ _ _ _ _ change _ _ ih =>
    rintro (_|i) a src hp ho v ch
    · simp only [List.getElem?_cons_zero,Option.some.injEq] at hp ho
      subst a src
      exact safe [] p ps rfl v ch.1 (change v ch)
    · exact ih (fun left a right eq => safe (p :: left) a right (by rw [eq]; rfl)) i a src hp ho v ch

/-- Where an interrupted run `xs` stands: in the state `u`, at a point of the certified run `ps` from `s` to `z`. `done` are the instructions that `xs` has completed, also those that completed and then ended in an
interrupt: by `Along`, each completed step of `xs` belongs to one instruction of `done`, in the same order. `todo` is what
is left. Between two instructions the user registers and the declared memory are the same as at that point (`mid`). If the
next instruction was interrupted in its middle, some of the bytes that it writes may be written already. Before the first
instruction has completed, the branch type (BTYPE) may differ. -/
def StandsAt (main : Nat) (P : VA → Prop) (k : LinuxK) (s z : State) (ps xs : List _root_.OSWitness.Machine.RunStep) (ks : List LinuxK)
    (os : List Source) (m : LinuxK) (u : State) : Prop :=
  ∃ done todo mid ka oa kb ob, done ++ todo = ps ∧ PathOf (user main) k s done ka oa k mid ∧
    PathOf (user main) k mid todo kb ob k z ∧ Along P k ps xs ks os todo ∧
    ((done = [] ∧ ∃ p rest, todo = p :: rest ∧ OpenStart P k p m u) ∨ Near P k mid todo m u)

theorem StandsAt.pause {main : Nat} {q : LinuxK}
    (h : StandsAt main P k s z ps xs (q :: ks) os m u) (ne : o ≠ .user)
    (change : reflects ps st o) : StandsAt main P k s z ps (st :: xs) (l :: q :: ks) (o :: os) m u := by
  obtain ⟨done, todo, mid, ka, oa, kb, ob, len, first, second, along, place⟩ := h
  exact ⟨done, todo, mid, ka, oa, kb, ob, len, first, second, .pause ne change along, place⟩

theorem prefixOpen {A : VA → Prop} {refK : List LinuxK} {refO : List Source}
    (actual : PathOf (Shared r D P Config) l t xs ks os m u)
    (before : ∀ a ∈ xs, ¬ CardReturned ret a.pre)
    (step : user r.main k p .user k) (ref : PathOf (user r.main) k p.post ps refK refO k z)
    (last : CardReturned ret z) (early : ∀ a ∈ p :: ps, ¬ CardReturned ret a.pre)
    (form : OpenForm P Config k p) (supply : Supported P Config k ps)
    (base : Config k p.pre) (next : Config k p.post) (cfg : Config l t)
    (safe : boundedWrites (fun _ => A) (p :: ps)) (sync : OpenStart P k p l t) :
    completed os ≤ (p :: ps).length ∧ attempts (fun _ => A) xs os ∧
      StandsAt r.main P k p.pre z (p :: ps) xs ks os m u ∧ (CardReturned ret u → Same P k z m u) := by
  have low : p.pre.regs.PSTATE.EL = 0#2 := step.2.2.2.2.2.2.1
  induction actual with
  | nil => exact ⟨by simp [completed], fun i a src hp => by simp at hp, ⟨[], p :: ps, p.pre, _, _, _, _, rfl, .nil _ _,
      .cons rfl step ref, .stop _ _, .inl ⟨rfl, p, ps, rfl, sync⟩⟩,
      fun finish => (early p (by simp) ⟨low,(sync.pc finish.1 low).symm.trans finish.2⟩).elim⟩
  | @cons l q m t u st o tail kern labels eq action path ih =>
    subst t
    have later : ∀ a ∈ tail, ¬ CardReturned ret a.pre :=
      fun a ha => before a (List.mem_cons_of_mem st ha)
    have ksHead : ∃ rest, kern = q :: rest := by cases path <;> exact ⟨_,rfl⟩
    obtain ⟨_,rfl⟩ := ksHead
    rcases action with action | other
    rotate_left
    · obtain ⟨count, wrote, place, back⟩ := ih later (other.config cfg)
        (sync.move other.same)
      obtain ⟨rfl, _, _, _⟩ := other
      refine ⟨by simpa [completed] using count, ?_, place.pause (by simp) (fun _ hv => False.elim hv.2), back⟩
      rintro (_|i) a src hp ho v ch
      · simp only [List.getElem?_cons_zero,Option.some.injEq] at hp ho
        subst a src
        exact False.elim ch.2
      · exact wrote i a src hp ho v ch
    obtain ⟨attempt,cand⟩ := action cfg
    have need : FetchNeed st o := fun hu el =>
      (form base l st.pre cfg (.inr (attempt (.inl hu))) sync el).1
    obtain ⟨valid,move⟩ := advanceOpen (ps := ps) (cand need) attempt base cfg sync form
    rcases move with ⟨pause,change,aligned⟩ | ⟨kind,el,change,aligned⟩
    · obtain ⟨count, wrote, place, back⟩ := ih later valid aligned
      refine ⟨?_, ?_, place.pause pause change, back⟩
      · cases o <;> simp_all [completed]
      · rintro (_|i) a src hp ho v ch
        · simp only [List.getElem?_cons_zero,Option.some.injEq] at hp ho
          subst a src
          obtain ⟨a,rest,eq,ne⟩ := change v ch
          exact safe [] a rest eq v ch.1 ne
        · exact wrote i a src hp ho v ch
    · obtain ⟨done, todo, mid, ka, oa, kb, ob, eq, along, first, second, near, _, _, _⟩ :=
        prefixes path later ref last supply next valid aligned.near
      have lim := along.limit
      refine ⟨?_, ?_, ⟨p :: done, todo, mid, _, _, kb, ob, by rw [eq]; rfl, .cons rfl step first, second,
        .commit kind el (sync.pc el low).symm change aligned along, .inr near⟩, ?_⟩
      · cases o <;> simp only [completed, List.length_cons] <;> omega
      · rintro (_|i) a src hp ho v ch
        · simp only [List.getElem?_cons_zero,Option.some.injEq] at hp ho
          subst a src
          exact safe [] p ps rfl v ch.1 (change v ch)
        · exact along.writes (fun left a right eq => safe (p :: left) a right (by rw [eq]; rfl)) i a src hp ho v ch
      · intro finish
        cases second with
        | nil => exact near.done
        | @cons _ _ _ _ _ a _ _ _ _ start edge _ =>
          have el := edge.2.2.2.2.2.2.1
          refine (early a (by rw [eq]; simp) ⟨el, ?_⟩).elim
          rw [start] at el ⊢
          exact (samePC near.regs el finish.1).trans finish.2

/-- The real machine, and between its steps others who write to memory. -/
def WithOthers (M : RealSys) (P : VA → Prop) (Config : LinuxK → State → Prop) : RealSys where
  step k st label l := M.step k st label l ∨ (label.1 = none ∧ Others P Config k st label.2 l)

theorem Inputs.projectShared {M : RealSys} {C : ChipMemConfig} {ls : List (Option CycleObs × Source)}
    (h : Inputs r D M C P Config) (path : RealPath (WithOthers M P Config) k s xs ks ls l t) (fetch : Fetches xs ls) :
    PathOf (Shared r D P Config) k s xs ks (ls.map Prod.snd) l t := by
  induction path with
  | nil => exact .nil _ _
  | @cons a b _ _ _ st label _ _ _ eq action _ ih =>
    refine .cons eq ?_ (ih fun i a b x y => fetch (i+1) a b x y)
    rcases action with action | ⟨_, other⟩
    · have one := h.project (.cons rfl action (.nil _ _)) (by
        rintro (_|i) x y hx hy
        · exact fetch 0 x y (by simpa using hx) (by simpa using hy)
        · simp at hx)
      cases one with
      | cons _ edge rest => cases rest; exact .inl edge
    · exact .inr other

end CertiFFI.Card.Interrupt.Entry

namespace CertiFFI.Card.Entry.Interrupted
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy OSWitness.Standard
open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge IsaWitness.ModelIface.Model
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Interrupt
open OSWitness.Deploy.Execution.Assumptions CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt.Replay KitMem
open CertiFFI.Card.Interrupt.Entry
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 20000

/-- Every real execution from `s` that meets `Physical` and `Fetches` and has not returned before, however often it is
interrupted, also while others write to memory outside `P`, and also if it is still going on. It has completed at most `n`
instructions of its own, no instruction has changed a byte outside `W`, and it stands at a point of the certified run. If it has returned, then with the registers and
the declared memory of the certified run. -/
def Going (r : Launch) (P : VA → Prop) (k : LinuxK) (ret : VA) (W : VA → Prop) (n : Nat) (s t : State) : Prop :=
  ∀ (D : DeploymentConstraints r.os) (M : RealSys) (C : ChipMemConfig), Physical r P D M C s →
    ∀ xs ks ls l u, RealPath (WithOthers M P (entryConfig r P (MachineProfile s))) k s xs ks ls l u → Fetches xs ls → (∀ st ∈ xs, ¬ CardReturned ret st.pre) →
      completed (ls.map Prod.snd) ≤ n ∧ attempts (fun _ => W) xs (ls.map Prod.snd) ∧
        (∃ ps, ps.length = n ∧ StandsAt r.main P k s t ps xs ks (ls.map Prod.snd) l u) ∧ (CardReturned ret u → Same P k t l u)

variable {r : Launch} {P Q : VA → Prop} {plan : AccessPlan} {E : Env} {k : LinuxK}
  {s t : State} {n : Nat} {pc : VA}

theorem going (good : E.Safe) (clears : E.clears) (atPC : At E pc s)
    (code : ∀ p w, E.code p w → ∀ i < 4, P (p + BitVec.ofNat 64 i)) (data : ∀ v, Q v → P v)
    (retry : ∀ pc op d, plan pc = some (op, d) → Retry op d)
    (entry : Entry P k s) (log : Recorded plan E Q n s t) (ret : t.regs._PC = E.ret) :
    Going r P k E.ret E.writes n s t := by
  intro D M C phy
  obtain ⟨xs, ks, os, path, len, each⟩ := (log.widen data).visits r.main k
  have inside : ∀ p ∈ xs, Within E p := fun p hp => (each p hp).1
  have level : s.regs.PSTATE.EL = 0#2 := by
    obtain ⟨_, _, _, cursor⟩ := atPC
    exact cursor.ready.el
  have last := endLevel path level
  have done : CardReturned E.ret t := ⟨last, ret⟩
  have first : ∀ p ∈ xs, ¬ CardReturned E.ret p.pre := fun p hp early => (inside p hp).1 early.2
  have writes : boundedWrites (fun _ => E.writes) xs := by
    intro left p right split v lo diff
    have mem : p ∈ xs := by rw [split]; simp
    exact Classical.byContradiction fun out => diff ((inside p mem).2.2.1 v lo out).symm
  have evidence : ∀ p ∈ xs, cycleEdge r.main k p .user k → ∃ op : Listing.Op,
      OpenEvidence P p op.encode ∧ FullResidue s P p op.encode := by
    intro p hp edge
    obtain ⟨_, _, op, d, row, seen⟩ := each p hp
    have low := good.low _ _ seen.code
    have ref : Reference P p op.encode :=
      Reference.ofReady seen.cursor.ready edge low (code _ _ seen.code)
    have clean : CleanSpan p p.pre.regs._PC 4 := fun i hi =>
      ((inside p hp).2.2.1 _ (ref.byteLow hi) (good.clear _ _ seen.code i hi)).symm
    obtain ⟨plain, nr, site⟩ := retry _ _ _ row seen
    refine ⟨op, .ofReady ref seen.cursor.ready clean seen.cursor.bt nr plain, .inl (.inl ?_)⟩
    rcases site with branch | other
    · exact branch.residue
    · exact SiteProof.residue other
  have config := entry.config (r := r) atPC
  cases path with
  | nil =>
    obtain ⟨here, w, seen, _⟩ := atPC
    exact (good.miss _ _ seen (here.symm.trans ret)).elim
  | @cons _ _ _ _ _ p _ ps _ _ start step rest =>
    subst start
    obtain ⟨rfl, _, _, _, rfl, _, _, _⟩ := id step
    obtain ⟨_, ev, row⟩ := evidence p (by simp) step
    have zero : p.post.regs.PSTATE.BTYPE = 0#2 := by
      obtain ⟨_, _, _, _, _, clear⟩ := inside p (by simp)
      exact clear clears
    have supply : Supported P (entryConfig r P (MachineProfile p.pre)) k ps := by
      intro q hq
      obtain ⟨_, ev, row⟩ := evidence q (List.mem_cons_of_mem p hq) (edgeOfMem rest q hq)
      have bt := clearBefore rest clears zero
        (fun a ha => inside a (List.mem_cons_of_mem p ha)) q hq
      exact supplyOfForm (liveForm (tid := r.tidOf r.main) ⟨ev, bt⟩ row entry.core.facts)
    intro ys qs ls l u real fetch before
    have inputs := phy.inputs (D := D) (M := M) (C := C) entry.core.facts
    have form : OpenForm P (entryConfig r P (MachineProfile p.pre)) k p := liveOpenForm (tid := r.tidOf r.main) ev row entry.core.facts
    have same : OpenStart P k p k p.pre := ⟨.of_eq rfl, fun _ _ => .inl rfl⟩
    obtain ⟨_, _, _, _, _, cycle, low, out⟩ := id step
    have own := (form config k p.pre config (.inl rfl) same low).2 p.post cycle
    unfold OpenOutcome at own
    rw [ite_eq_left out] at own
    obtain ⟨count, wrote, place, back⟩ :=
      prefixOpen (inputs.projectShared real fetch) before step rest done first form supply config own.2 config writes same
    exact ⟨len ▸ count, wrote, ⟨_, len, place⟩, back⟩

/-- A run of the machine alone is a run in which others write nothing. -/
theorem alone {M : RealSys} {Config : LinuxK → State → Prop} {xs ks ls} {l : LinuxK}
    (path : RealPath M k s xs ks ls l t) : RealPath (WithOthers M P Config) k s xs ks ls l t := by
  induction path with
  | nil => exact .nil _ _
  | cons eq step _ ih => exact .cons eq (.inl step) ih

/-- `Going` contains `Result`. -/
theorem Going.result {ret : VA} {W : VA → Prop} (h : Going r P k ret W n s t) : Result r P k ret W s t := by
  intro D M C phy xs ks ls l u real fetch finish before
  obtain ⟨_, wrote, _, back⟩ := h D M C phy xs ks ls l u (alone real) fetch before
  exact ⟨back finish, wrote⟩

/-- What a certificate says about interrupted calls. There is one certified run from `s`, with the result `Done`, and the
number `n` of its instructions meets `Fits` (the limit of the pass). Every real execution that meets `Physical` and
`Fetches`, however often it is interrupted, while others write outside `P`, and also if it has not returned yet, is as
`Going` says for this run. -/
def Covered (r : Launch) (P : VA → Prop) (k : LinuxK) (E : Env) (s : State) (Fits : Nat → Prop)
    (Done : State → Prop) : Prop :=
  ∃ n dst, Run E n s dst ∧ dst.regs._PC = E.ret ∧ Fits n ∧ Done dst ∧ Going r P k E.ret E.writes n s dst

/-- `Covered` contains `Outcome`. -/
theorem Covered.outcome {Fits : Nat → Prop} {Done : State → Prop} (h : Covered r P k E s Fits Done) :
    Outcome r P k E s Done := by
  obtain ⟨n, dst, run, ret, _, done, going⟩ := h
  exact ⟨n, dst, run, ret, done, going.result⟩

/-- `lift` with the new content. Same premises, and `fits`. -/
theorem cover {Fits : Nat → Prop} {Done : State → Prop} (good : E.Safe) (atPC : At E pc s)
    (code : ∀ p w, E.code p w → ∀ i < 4, P (p + BitVec.ofNat 64 i)) (data : ∀ v, Q v → P v)
    (retry : ∀ pc op d, plan pc = some (op, d) → Retry op d) (entry : Entry P k s) (fits : Fits n)
    (spec : ∃ dst, Run (cleared E) n s dst ∧ Recorded plan (cleared E) Q n s dst ∧
      dst.regs._PC = E.ret ∧ Done dst) :
    Covered r P k E s Fits Done := by
  obtain ⟨dst, run, log, ret, done⟩ := spec
  exact ⟨n, dst, runOfCleared run, ret, fits, done, going (E := cleared E)
    ⟨good.region, good.miss, good.low, good.clear⟩ trivial atPC code data retry entry log ret⟩

end CertiFFI.Card.Entry.Interrupted
end
