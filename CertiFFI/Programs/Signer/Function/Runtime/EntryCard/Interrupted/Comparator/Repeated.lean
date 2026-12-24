/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Filled
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Unmasked
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Witness

/-! The comparator interrupted at its entry any number of times. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Repeated
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard OSWitness.Deploy
open OSWitness.Standard.V1ProcessFrame (Source)
open IsaWitness.Std (State)
open IsaWitness.Std.MemModel IsaWitness.Std.Cycle
open CertiFFI.Card.Interrupt CertiFFI.Card.Rules.Release.Export
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
open CertiFFI.Programs.Signer.Runtime (SignerFootprint)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (CardReturned)
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted
open OSWitness.Standard.SealStep OSWitness.Deploy.MemLink OSWitness.Standard.SealHardware
attribute [local instance] SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

variable {e : LArgs} {entry s t u : State} {n : Nat}

/-- What an interrupt needs of the state it arrives in, beside readiness. -/
structure Open (s : State) : Prop where
  unmasked : s.regs.PSTATE.I = 0#1
  map : userMap s = userMap state
  zero : ∀ i < 8, userMem s (ProcessChecks.base + 8 + BitVec.ofNat 64 i) = some 0

/-- What the return from the kernel has to leave: `t` for the interrupted `s`. -/
structure Back (e : LArgs) (entry s t : State) : Prop where
  resume : ∃ v, Resume Rat v t
  view : userSide t = userSide s
  keys : pacKeysOf t = pacKeysOf state
  unmasked : t.regs.PSTATE.I = 0#1
  profile : MachineProfile entry t
  ready : ComparatorReady record e kernel t

theorem Open.back (h : Open s) (b : Back e entry s t) : Open t where
  unmasked := b.unmasked
  map := (congrArg UserSide.map b.view).trans h.map
  zero i hi := (congrFun (congrArg UserSide.mem b.view) _).trans (h.zero i hi)

/-- The comparator's first fetch has no open translation choice. -/
theorem atFetch (r : ComparatorReady record e kernel s) : NoResidual.AtFetch s := by
  obtain ⟨xs,_,_,_,path,ne,_,_,clean,_⟩ :=
    comparatorReturns (fun _ _ _ _ => False) r.1 r.2.1 r.2.2
  cases path with
  | nil => exact (ne rfl).elim
  | cons eq _ _ => exact eq ▸ clean _ (.head _)

theorem pc (r : ComparatorReady record e kernel s) :
    s.regs._PC = record.base + CertiFFI.Programs.Signer.Runtime.ltbOff :=
  (SvebAbiView.abiView_pc s r.1.env.level).symm.trans r.1.entry.pc

theorem btype (r : ComparatorReady record e kernel s) : s.regs.PSTATE.BTYPE = 0#2 := by
  have h := r.1.entry.btype
  have el := r.1.env.level
  simpa only [userSide,userRegs,el,beq_self_eq_true,↓reduceIte] using h

theorem config (p : MachineProfile entry s) (r : ComparatorReady record e kernel s) :
    entryConfig record (SignerFootprint record) (MachineProfile entry) kernel s := by
  obtain ⟨_,chip⟩ := r.2.1
  have h := (r.1.initial chip r.2.2).1
  unfold entryConfig EntryY.Config at h ⊢
  rw [ite_eq_left r.1.env.level] at h ⊢
  exact ⟨⟨h.1.1,p⟩,h.2⟩

/-- One interruption at the entry. -/
theorem one (D : DeploymentConstraints record.os) (o : Open s) (p : MachineProfile entry s)
    (r : ComparatorReady record e kernel s) (b : Back e entry s t) :
    ∃ x, Round record D (SignerFootprint record) (entryControls (MachineProfile entry))
      (ComparatorReady record e kernel) kernel s t (arrival s) (handled s t) x := by
  refine filled D (config p r) r.1.env.level (btype r) o.unmasked ?_ ?_ (atFetch r) o.map o.zero
    b.view b.keys (config b.profile b.ready) b.ready.1.env.level b.resume b.ready
  · rw [pc r]; exact r.1.entry.align
  · intro i hi
    rw [pc r]
    exact r.1.footprint _ (.inl ⟨i,by omega,rfl⟩)

/-- `n` returns in a row, each to the entry. -/
inductive Backs (e : LArgs) (entry : State) : Nat → State → State → Prop
  | done (s : State) : Backs e entry 0 s s
  | back {n : Nat} {s t u : State} : Back e entry s t → Backs e entry n t u →
      Backs e entry (n+1) s u

theorem rounds (D : DeploymentConstraints record.os) (b : Backs e entry n s u) :
    Open s → MachineProfile entry s → ComparatorReady record e kernel s →
    ∃ steps, Rounds record D (SignerFootprint record) (entryControls (MachineProfile entry))
      (ComparatorReady record e kernel) kernel n s steps u := by
  induction b with
  | done s => exact fun _ _ _ => ⟨_,.done s⟩
  | back b _ ih =>
    intro o p r
    obtain ⟨_,first⟩ := one D o p r b
    obtain ⟨_,rest⟩ := ih (o.back b) b.profile b.ready
    exact ⟨_,.round first rest⟩

/-- The comparator, interrupted `n` times at its entry, on one physical machine. -/
theorem interrupted (D : DeploymentConstraints record.os) (C : ChipMemConfig)
    (r : ComparatorReady record e kernel s) (o : Open s) (b : Backs e s n s t) :
    ∃ M : RealSys, Physical record D M C s ∧
      ∃ xs ks ls u, RealPath M kernel s xs ks ls kernel u ∧ Fetches xs ls ∧
        arrivals xs (ls.map Prod.snd) = n ∧ CardReturned e.ret u ∧
        (∀ st ∈ xs, ¬ CardReturned e.ret st.pre) ∧ Observed xs ls ∧
        resultFrame record kernel s (SignerFootprint record) 0
          (fun v => v = (e.a.lessThanBit e.b).toBitVec) kernel u ∧
        noDelta xs (ls.map Prod.snd) := by
  obtain ⟨_,chip⟩ := r.2.1
  have h := (r.1.initial chip r.2.2).1
  unfold entryConfig EntryY.Config at h
  rw [ite_eq_left r.1.env.level] at h
  obtain ⟨_,all⟩ := rounds D b o h.1.2 r
  exact comparatorInterrupted C r all

/-- Two rounds: only the two returns are open. -/
theorem twice {t₁ t₂ : State} (D : DeploymentConstraints record.os) (C : ChipMemConfig)
    (r : ComparatorReady record e kernel s) (o : Open s)
    (b₁ : Back e s s t₁) (b₂ : Back e s t₁ t₂) :
    ∃ M : RealSys, Physical record D M C s ∧
      ∃ xs ks ls u, RealPath M kernel s xs ks ls kernel u ∧ Fetches xs ls ∧
        arrivals xs (ls.map Prod.snd) = 2 ∧ CardReturned e.ret u ∧
        (∀ st ∈ xs, ¬ CardReturned e.ret st.pre) ∧ Observed xs ls ∧
        resultFrame record kernel s (SignerFootprint record) 0
          (fun v => v = (e.a.lessThanBit e.b).toBitVec) kernel u ∧
        noDelta xs (ls.map Prod.snd) :=
  interrupted D C r o (.back b₁ (.back b₂ (.done _)))

/-- A return to `t` is also a return for an interrupt that arrives in `t`. -/
theorem Back.same (b : Back e entry s t) : Back e entry t t := { b with view := rfl }

theorem Back.stay (b : Back e entry t t) : ∀ n, Backs e entry n t t
  | 0 => .done t
  | n+1 => .back b (b.stay n)

theorem Back.again (b : Back e entry s t) (n : Nat) : Backs e entry (n+1) s t :=
  .back b (b.same.stay n)

/-- One return is enough for any number of rounds. -/
theorem many (D : DeploymentConstraints record.os) (C : ChipMemConfig)
    (r : ComparatorReady record e kernel s) (o : Open s) (b : Back e s s t) (n : Nat) :
    ∃ M : RealSys, Physical record D M C s ∧
      ∃ xs ks ls u, RealPath M kernel s xs ks ls kernel u ∧ Fetches xs ls ∧
        arrivals xs (ls.map Prod.snd) = n + 1 ∧ CardReturned e.ret u ∧
        (∀ st ∈ xs, ¬ CardReturned e.ret st.pre) ∧ Observed xs ls ∧
        resultFrame record kernel s (SignerFootprint record) 0
          (fun v => v = (e.a.lessThanBit e.b).toBitVec) kernel u ∧
        noDelta xs (ls.map Prod.snd) :=
  interrupted D C r o (b.again n)

/-- The kernel steps of `n` rounds: `n` times an interrupt arrives, and the processor takes it to
`e` and the kernel returns. -/
theorem sources {r : CertiFFI.Programs.Signer.Runtime.LaunchRecord} {D : DeploymentConstraints r.os}
    {P : VA → Prop} {controls Ready : State → Prop} {k : LinuxK} {s t : State}
    {steps : List (RunStep × V1ProcessFrame.Source)} (h : Rounds r D P controls Ready k n s steps t) :
    ∃ es : List State, es.length = n ∧
      steps.map (·.2) = es.flatMap fun e => [.environment, .entry e] := by
  induction h with
  | done => exact ⟨[],rfl,rfl⟩
  | @round _ _ _ _ _ _ e _ _ _ ih =>
    obtain ⟨es,len,eq⟩ := ih
    exact ⟨e :: es,by simp [len],by simp [eq]⟩

/-- After each entry step of the rounds the processor is back at EL0. -/
theorem returnsUser {r : CertiFFI.Programs.Signer.Runtime.LaunchRecord} {D : DeploymentConstraints r.os}
    {P : VA → Prop} {controls : State → Prop} {e : LArgs} {k : LinuxK} {s t : State}
    {steps : List (RunStep × V1ProcessFrame.Source)}
    (h : Rounds r D P controls (ComparatorReady r e k) k n s steps t) :
    ∀ a ∈ steps, ∀ x, a.2 = .entry x → a.1.post.regs.PSTATE.EL = 0#2 := by
  induction h with
  | done => simp
  | @round _ _ _ _ _ _ _ _ one _ ih =>
    intro a mem x eq
    rcases List.mem_cons.mp mem with rfl | mem
    · cases eq
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (congrArg (fun z : State => z.regs.PSTATE.EL) one.stop).trans one.again.1.env.level
    · exact ih a mem x eq

/-- `comparatorInterrupted` on a given machine that has the kernel edges of the rounds. -/
theorem onMachine {e : LArgs} {k : LinuxK} {r : CertiFFI.Programs.Signer.Runtime.LaunchRecord}
    {D : DeploymentConstraints r.os} {steps : List (RunStep × V1ProcessFrame.Source)} (atomic : Edge)
    (C : ChipMemConfig) (init : ComparatorReady r e k s)
    (phys : Physical r D (recordedSys r.main atomic) C s)
    (inside : ∀ a ∈ steps, atomic k a.1 a.2 k)
    (rounds : Rounds r D (SignerFootprint r) (entryControls (MachineProfile s))
      (ComparatorReady r e k) k n s steps t) :
    ∃ xs ks ls u, RealPath (recordedSys r.main atomic) k s xs ks ls k u ∧ Fetches xs ls ∧
      arrivals xs (ls.map Prod.snd) = n ∧
      (∃ (es : List State) (us : List V1ProcessFrame.Source), es.length = n ∧ (∀ o ∈ us, o = .user) ∧
        ls.map Prod.snd = (es.flatMap fun e => [.environment, .entry e]) ++ us) ∧
      (∀ a ∈ xs.zip (ls.map Prod.snd), ∀ x, a.2 = .entry x → a.1.post.regs.PSTATE.EL = 0#2) ∧
      CardReturned e.ret u ∧
      (∀ st ∈ xs, ¬ CardReturned e.ret st.pre) ∧ Observed xs ls ∧
      resultFrame r k s (SignerFootprint r) 0
        (fun v => v = (e.a.lessThanBit e.b).toBitVec) k u ∧
      noDelta xs (ls.map Prod.snd) := by
  obtain ⟨x,core,access⟩ := rounds.ready init
  obtain ⟨ys,qs,ms,u,path,_,_,plain,clean,done,first,_⟩ := comparatorReturns atomic x core access
  obtain ⟨ks,whole⟩ := rounds.before (M := recordedSys r.main atomic)
    (fun a mem => .inr ⟨rfl,inside a mem⟩) path
  have out : ∀ v, ComparatorReady r e k v → v.regs._PC ≠ e.ret := by
    rintro v ⟨y,_⟩ back
    exact y.entry.retOut (back.symm.trans
      ((SvebAbiView.abiView_pc v y.env.level).symm.trans y.entry.pc))
  have early : ∀ st ∈ steps.map (·.1) ++ ys, ¬ CardReturned e.ret st.pre := by
    intro st mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨a,at_,rfl⟩ := List.mem_map.mp mem
      exact rounds.waiting out init a at_
    · exact first st mem
  have fetch : Fetches (steps.map (·.1) ++ ys) (steps.map (fun a => (none,a.2)) ++ ms) := by
    intro i st label pos obs
    by_cases lt : i < steps.length
    · rw [List.getElem?_append_left (by simpa using lt)] at pos obs
      simp only [List.getElem?_map, List.getElem?_eq_getElem lt, Option.map_some,
        Option.some.injEq] at pos obs
      subst pos obs
      exact rounds.fetches _ (List.getElem_mem lt)
    · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt lt)] at pos
      exact fun _ => clean st (List.mem_of_getElem? pos)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,all⟩ :=
    ((comparatorResult r k s e ⟨init.1,init.2.1⟩ init.2.2).actual _ D C phys).1
  obtain ⟨seen,_,_,result,still⟩ := all _ _ _ _ _ whole fetch done early
  refine ⟨_,_,_,u,whole,fetch,?_,?_,?_,done,early,seen,result,still⟩
  · have labels : (steps.map (fun a => ((none : Option CycleObs),a.2)) ++ ms).map Prod.snd =
        steps.map (·.2) ++ ms.map Prod.snd := by simp
    rw [labels]
    apply rounds.count
    intro o mem
    obtain ⟨a,at_,rfl⟩ := List.mem_map.mp mem
    exact plain a at_
  · have labels : (steps.map (fun a => ((none : Option CycleObs),a.2)) ++ ms).map Prod.snd =
        steps.map (·.2) ++ ms.map Prod.snd := by simp
    obtain ⟨es,len,eq⟩ := sources rounds
    refine ⟨es,_,len,?_,by rw [labels,eq]⟩
    intro o mem
    obtain ⟨a,at_,rfl⟩ := List.mem_map.mp mem
    exact plain a at_
  · have labels : (steps.map (fun a => ((none : Option CycleObs),a.2)) ++ ms).map Prod.snd =
        steps.map (·.2) ++ ms.map Prod.snd := by simp
    rw [labels, List.zip_append (by simp), List.zip_map', List.map_id']
    intro a mem x eq
    rcases List.mem_append.mp mem with mem | mem
    · exact returnsUser rounds a mem x eq
    · obtain ⟨b,at_,same⟩ := List.mem_map.mp (List.of_mem_zip mem).2
      have := plain b at_
      rw [same, eq] at this
      cases this

/-- Nothing is pending in a ready state. -/
theorem idle (r : ComparatorReady record e kernel s) :
    ArmFull.Register.__GIC_Pending.get s.regs = none := r.1.env.pending.1

/-- One machine, on which the comparator can be interrupted any number of times. -/
theorem oneMachine (D : DeploymentConstraints record.os) (C : ChipMemConfig)
    (r : ComparatorReady record e kernel s) (o : Open s) (b : Back e s s t) :
    ∃ M : RealSys, Physical record D M C s ∧ ∀ n,
      ∃ xs ks ls u, RealPath M kernel s xs ks ls kernel u ∧ Fetches xs ls ∧
        arrivals xs (ls.map Prod.snd) = n ∧
      (∃ (es : List State) (us : List V1ProcessFrame.Source), es.length = n ∧ (∀ o ∈ us, o = .user) ∧
        ls.map Prod.snd = (es.flatMap fun e => [.environment, .entry e]) ++ us) ∧
      (∀ a ∈ xs.zip (ls.map Prod.snd), ∀ x, a.2 = .entry x → a.1.post.regs.PSTATE.EL = 0#2) ∧
      CardReturned e.ret u ∧
        (∀ st ∈ xs, ¬ CardReturned e.ret st.pre) ∧ Observed xs ls ∧
        resultFrame record kernel s (SignerFootprint record) 0
          (fun v => v = (e.a.lessThanBit e.b).toBitVec) kernel u ∧
        noDelta xs (ls.map Prod.snd) := by
  obtain ⟨_,chip⟩ := r.2.1
  have h := (r.1.initial chip r.2.2).1
  unfold entryConfig EntryY.Config at h
  rw [ite_eq_left r.1.env.level] at h
  obtain ⟨x,first⟩ := one D o h.1.2 r b
  obtain ⟨y,next⟩ := one D (o.back b) b.profile b.ready b.same
  let edges : List (RunStep × V1ProcessFrame.Source) := [(arrival s,.environment),(handled s t,.entry x),
    (arrival t,.environment),(handled t t,.entry y)]
  have stay : ∀ n, ∃ steps, (∀ a ∈ steps, a ∈ edges) ∧
      Rounds record D (SignerFootprint record) (entryControls (MachineProfile s))
        (ComparatorReady record e kernel) kernel n t steps t := by
    intro n
    induction n with
    | zero => exact ⟨[],by simp,.done t⟩
    | succ n ih =>
      obtain ⟨steps,sub,rs⟩ := ih
      refine ⟨_,?_,.round next rs⟩
      intro a mem
      rcases List.mem_cons.mp mem with rfl | mem
      · simp [edges]
      rcases List.mem_cons.mp mem with rfl | mem
      · simp [edges]
      · exact sub a mem
  have phys : Physical record D (recordedSys record.main (edgesOf kernel edges)) C s := by
    apply recordedPhysical D C
    rintro a st src c ⟨rfl,rfl,mem⟩
    simp only [edges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact first.arrived
    · exact first.handled
    · exact next.arrived
    · exact next.handled
  refine ⟨_,phys,fun n => ?_⟩
  cases n with
  | zero => exact onMachine _ C r phys (steps := []) (by simp) (.done s)
  | succ n =>
    obtain ⟨steps,sub,rs⟩ := stay n
    refine onMachine _ C r phys ?_ (.round first rs)
    intro a mem
    refine ⟨rfl,rfl,?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · simp [edges]
    rcases List.mem_cons.mp mem with rfl | mem
    · simp [edges]
    · exact sub a mem

/-- The witness states of the comparator and of the shared entry have one address space. -/
theorem sameMap : userMap compState = userMap state := by
  have hm : compState.mem = state.mem := by
    have h : ∀ bt m, (initial bt m).mem = m := fun _ _ => rfl
    have b : byteOf .comparator = byteOf .seal := by funext j; unfold byteOf; rfl
    unfold compState state stateOf
    rw [h, h]
    unfold memoryOf; rw [b]
  have hc : ∀ v, IsaWitness.Std.Translate.cfgAt compState v = IsaWitness.Std.Translate.cfgAt state v := by
    intro v
    rw [comp_eq_edit]
    exact S3RebuildCfg.cfgAt_of_agree (Callees.agree_edit (ls := S3RebuildCfg.rebuildLocs) state.regs
      comparatorEntry (Vector.ofFn comparatorX) (by decide +kernel) (by decide +kernel)) v
  have mm : IsaWitness.Std.Translate.memOf compState = IsaWitness.Std.Translate.memOf state := by
    unfold IsaWitness.Std.Translate.memOf; rw [hm]
  funext va
  simp only [userMap, readTranslation, fetchTranslation, IsaWitness.Std.UserTranslation.readTranslation,
    IsaWitness.Std.UserTranslation.fetchTranslation, IsaWitness.Std.Translate.el0ReadPA?,
    IsaWitness.Std.Translate.el0Write?, IsaWitness.Std.Translate.el0FetchPA?, hc, mm]

/-- The conditions on the start hold of the comparator's witness state. -/
theorem start : ∃ e, ComparatorReady record e kernel compState ∧ Open compState := by
  obtain ⟨e,_,x,core,access,_⟩ := directEntry
  refine ⟨e,⟨x,core,access⟩,?_,?_,?_⟩
  · have fixed : compState.regs = (initial .comparator ∅).regs := by
      have h : ∀ m, (initial .comparator m).regs = (initial .comparator ∅).regs := fun _ => rfl
      exact h (memoryOf .comparator)
    rw [fixed]; decide +kernel
  · exact sameMap
  · have zeros : ∀ i : Fin 8, let v := ProcessChecks.base + 8 + BitVec.ofNat 64 i.val;
        (pageClass (page v)).isSome = true ∧ virtualByte v = 0 := by decide +kernel
    exact fun i hi => (compMem (zeros ⟨i,hi⟩).1).trans (congrArg some (zeros ⟨i,hi⟩).2)

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Repeated
