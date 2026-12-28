/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Filled
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.RoundMachine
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
open CertiFFI.Card.Interrupt.Entry (CardReturned)
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted
open OSWitness.Standard.SealStep OSWitness.Deploy.MemLink OSWitness.Standard.SealHardware
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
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
    comparatorReturns (fun _ _ _ _ => False) r.1 r.2.1.facts r.2.2
  cases path with
  | nil => exact (ne rfl).elim
  | cons eq _ _ => exact eq ▸ clean _ (.head _)

theorem pc (r : ComparatorReady record e kernel s) :
    s.regs._PC = record.base + CertiFFI.Programs.Signer.Runtime.ltbOff :=
  (IsaWitness.Release.Export.SvebAbiView.abiView_pc s r.1.env.level).symm.trans r.1.entry.pc

theorem btype (r : ComparatorReady record e kernel s) : s.regs.PSTATE.BTYPE = 0#2 := by
  have h := r.1.entry.btype
  have el := r.1.env.level
  simpa only [userSide,userRegs,el,beq_self_eq_true,↓reduceIte] using h

theorem config (p : MachineProfile entry s) (r : ComparatorReady record e kernel s) :
    entryConfig record (SignerFootprint record) (MachineProfile entry) kernel s := by
  have h := (r.1.initial r.2.1.facts r.2.2).1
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
  have h := (r.1.initial r.2.1.facts r.2.2).1
  unfold entryConfig EntryY.Config at h
  rw [ite_eq_left r.1.env.level] at h
  obtain ⟨_,all⟩ := rounds D b o h.1.2 r
  exact comparatorInterrupted C r all

/-- A return to `t` is also a return for an interrupt that arrives in `t`. -/
theorem Back.same (b : Back e entry s t) : Back e entry t t := { b with view := rfl }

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
  have h := (r.1.initial r.2.1.facts r.2.2).1
  unfold entryConfig EntryY.Config at h
  rw [ite_eq_left r.1.env.level] at h
  obtain ⟨x,first⟩ := one D o h.1.2 r b
  obtain ⟨y,next⟩ := one D (o.back b) b.profile b.ready b.same
  obtain ⟨atomic,machine,all⟩ := RoundMachine.machine first next
  have m := machine C
  have phys : Physical record D (recordedSys record.main atomic) C s :=
    ⟨m.shape,m.isa,m.labels,m.c2,m.single,m.y⟩
  refine ⟨_,phys,fun n => ?_⟩
  obtain ⟨steps,w,rounds,_,edges,_⟩ := all n
  obtain ⟨z,core,access⟩ := rounds.ready r
  obtain ⟨ys,_,ms,u,path,_,_,users,clean,done,early,_⟩ := comparatorReturns atomic z core.facts access
  have out : ∀ v, ComparatorReady record e kernel v → v.regs._PC ≠ e.ret := fun v y back =>
    y.1.entry.retOut (back.symm.trans (pc y))
  obtain ⟨zs,os,_,_,⟨ks,whole⟩,fetch,count,⟨⟨es,len,eq⟩,level⟩,_,first⟩ :=
    RoundMachine.assembly .nil rounds edges r (fun _ y => y.1.env.level) out
      ⟨⟨_,path⟩,users,clean,early⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,results⟩ :=
    ((comparatorResult record kernel s e ⟨r.1,r.2.1⟩ r.2.2).actual _ D C phys).1
  obtain ⟨seen,_,_,result,still⟩ := results _ _ _ _ _ whole fetch done first
  refine ⟨zs,ks,os,u,whole,fetch,count,⟨es,ms.map Prod.snd,len,?_,by simpa using eq⟩,level,done,
    first,seen,result,still⟩
  intro o mem
  obtain ⟨a,at_,rfl⟩ := List.mem_map.mp mem
  exact users a at_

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
    exact IsaWitness.Release.Export.S3RebuildCfg.cfgAt_of_agree (Callees.agree_edit (ls := IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs) state.regs
      comparatorEntry (Vector.ofFn comparatorX) (by decide +kernel) (by decide +kernel)) v
  have mm : IsaWitness.Std.Translate.memOf compState = IsaWitness.Std.Translate.memOf state := by
    unfold IsaWitness.Std.Translate.memOf; rw [hm]
  funext va
  simp only [userMap, readTranslation, fetchTranslation, IsaWitness.Std.UserTranslation.readTranslation,
    IsaWitness.Std.UserTranslation.fetchTranslation, IsaWitness.Std.Translate.el0ReadPA?,
    IsaWitness.Std.Translate.el0Write?, IsaWitness.Std.Translate.el0FetchPA?, hc, mm]

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Repeated
