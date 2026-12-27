/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageFault.Entry
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.Returned
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.ReturnFetch
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Arrived

/-! The two kernel steps of the page fault: Linux takes the page of the two inputs away, and the
load faults and Linux brings the page back. Both meet the conditions of the claim. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageFault
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard OSWitness.Deploy
open OSWitness.Standard.V1ProcessFrame (Source)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open CertiFFI.Programs.Signer.Runtime (SignerFootprint)
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Start
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Landed (Landed deployed opened)
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Repeated (Back)
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000
abbrev St := IsaWitness.Std.State

/-- The kernel record while the page is away: the kernel holds the page's bytes. -/
def kernelE : LinuxK :=
  { kernel with stored := fun v => if Gone v then space.content kernel (userSide sC) v else kernel.stored v }

theorem userE : OSWitness.Machine.userRegs sE = OSWitness.Machine.userRegs sC := by
  unfold OSWitness.Machine.userRegs IsaWitness.Std.UserView.projRegs; rw [sE_regs]

/-- The process owns the same bytes, in memory or held by the kernel. -/
theorem contentE (v : VA) :
    space.content kernelE (userSide sE) v = space.content kernel (userSide sC) v := by
  change (userMem sE v <|> kernelE.stored v) = _
  by_cases g : Gone v
  · rw [cut.byteGone g]
    change kernelE.stored v = _
    unfold kernelE
    exact ite_eq_left g
  · rw [cut.kept g]
    have e : kernelE.stored v = kernel.stored v := by unfold kernelE; exact ite_eq_right g
    rw [e]; rfl

theorem mapE : ∀ v e, userMap sE v = some e → userMap sC v = some e := by
  intro v e h
  by_cases g : Gone v
  · rw [cut.mapGone g] at h; cases h
  · exact (cut.mapOff g).symm.trans h

/-- Linux takes the page away, as one step of the environment. -/
def removal : RunStep where
  n := record.main
  env := true
  kind := .atomic (fun p => sE.mem[p]? ≠ sC.mem[p]?) (fun p => sE.mem[p]? ≠ sC.mem[p]?)
    (fun _ => False) none
  pre := sC
  post := sE

theorem preserves : ContentPreserving (linuxOS record.vvar record.vdso record.fa) kernel kernelE
    (userSide sC) (userSide sE) := by
  refine ⟨⟨kernelE.stored, kernel.lazyFree, rfl, fun _ h => h⟩, userE, fun _ => rfl, contentE, ?_⟩
  intro v e h
  exact mapWithin v e ((congrFun opened.map v).symm.trans (mapE v e h))

theorem levelC : sC.regs.PSTATE.EL = 0#2 := controls.1.1
theorem levelE : sE.regs.PSTATE.EL = 0#2 := by rw [sE_regs]; exact levelC

theorem removed (F : ArmFull.Feature → Bool) :
    EntryY.Atomic record.vvar record.vdso record.fa Rat (deployed F) record.tidOf record.main
      (TagClosed (SignerFootprint record)) (entryControls (MachineProfile sC)) kernel removal
      .environment kernelE := by
  have named : EnvStepSC (linuxOS record.vvar record.vdso record.fa) kernel (0 : Nat) (userSide sC)
      kernelE (userSide sE) := .inr (.inr (.inl preserves))
  have allowed : (deployed F).envEffects kernel (0 : Nat) (userSide sC) kernelE (userSide sE) := by
    change EnvStep (linuxOS record.vvar record.vdso record.fa) kernel (0 : Nat) (userSide sC)
      kernelE (userSide sE)
    exact .inr (.inr (.inl preserves))
  have effect : EffectStep (linuxOS record.vvar record.vdso record.fa) (deployed F) record.tidOf
      kernel kernelE removal :=
    ⟨rfl, _, _, _, rfl, allowed, named, .inl preserves, sE_regs, rfl, fun _ => .rfl, fun _ => .rfl,
      fun _ => id⟩
  exact {
    closed := closed _
    action := ⟨rfl, .inr (.inr (.inl (.inl effect))), fun _ _ _ _ h => by cases h; rfl⟩
    source := by
      have changed : removal.env = true ∧ removal.post.regs = removal.pre.regs ∧
          kernelE.saved (record.tidOf record.main) = kernel.saved (record.tidOf record.main) ∧
          (deployed F).envEffects kernel (record.tidOf record.main) (userSide removal.pre) kernelE
            (userSide removal.post) ∧
          EnvStepSC (linuxOS record.vvar record.vdso record.fa) kernel (record.tidOf record.main)
            (userSide removal.pre) kernelE (userSide removal.post) ∧
          (ContentPreserving (linuxOS record.vvar record.vdso record.fa) kernel kernelE
              (userSide removal.pre) (userSide removal.post) ∨
            LazyZero (linuxOS record.vvar record.vdso record.fa) kernel kernelE
              (userSide removal.pre) (userSide removal.post) ∨ OneWord removal) ∧
          ∃ r w y, removal.kind = .atomic r w y none ∧ (∀ p, r p ↔ Changed removal p) ∧
            (∀ p, w p ↔ Changed removal p) ∧ ∀ p, ¬ y p :=
        ⟨rfl, sE_regs, rfl, allowed, named, .inl preserves, _, _, _, rfl, fun _ => .rfl,
          fun _ => .rfl, fun _ => id⟩
      have source := Or.inl (b := ArrivalStep (linuxOS record.vvar record.vdso record.fa) kernel kernelE
        removal) changed
      exact source
    interrupt := trivial
    regions := fun _ _ => rfl
    returned := trivial
    restores := by
      refine ⟨⟨userE.symm, fun v _ => (contentE v).symm⟩, fun _ _ h => (nomatch h), ?_⟩
      unfold EntryY.Config
      rw [ite_eq_left (show removal.post.regs.PSTATE.EL = 0#2 from levelE)]
      exact ⟨⟨controlsE.1, profileE⟩, cut.access (k := kernel) (l := kernelE) rfl accessC⟩ }

/-- The page is a readable and writable one of the process. -/
theorem page : ∀ a, a = AccessKind.read ∨ a = AccessKind.write → space.Allows kernelE hole a := by
  have h : (kernel.regions (comparatorArg1 + 8#64)).any
      (fun r => r.perms.read && r.perms.write) = true := by decide +kernel
  have e : space.region kernelE hole = kernel.regions (comparatorArg1 + 8#64) := by
    rw [hole_eq]; rfl
  cases r : kernel.regions (comparatorArg1 + 8#64) with
  | none => rw [r] at h; cases h
  | some q =>
    rw [r] at h
    have h : (q.perms.read && q.perms.write) = true := h
    rw [Bool.and_eq_true] at h
    rintro a (rfl | rfl)
    · exact ⟨q, e.trans r, h.1⟩
    · exact ⟨q, e.trans r, h.2⟩

theorem settled (k : LinuxK) (st : VA → Option (BitVec 8)) :
    k = { space.setResidency { k with stored := st } k.stored k.lazyFree with
      stackReserve := k.stackReserve } := rfl

variable {e t : St}

/-- The processor takes the fault and the kernel returns to `t` with the page back, as one step. -/
def handledFault (t : St) : RunStep where
  n := record.main
  env := false
  kind := .atomic (fun p => t.mem[p]? ≠ sE.mem[p]?) (fun p => t.mem[p]? ≠ sE.mem[p]?)
    (fun _ => False) none
  pre := sE
  post := t

/-- What Linux's rule says of a data abort at `v`, for the class `c`: the abort is a read or a
write (bit 6 of `esr`); on an access the regions allow it is resolved or, rarely, a signal. -/
def Ruled (esr : BitVec 64) (v : VA) (c : FaultClass) : Prop :=
  (space.Allows kernelE v (if esr.getLsbD 6 then .write else .read) ∧
    (c = .resolved ∨ c = .unresolved ⟨7⟩ ∨
      ((0x24#6 == 0x24#6 && esr.extractLsb' 0 6 == 0x11#6) = true ∧ c = .unresolved ⟨11⟩) ∨
      (kernelE.stackReserve v ∧ c = .unresolved ⟨11⟩))) ∨
  (¬ space.Allows kernelE v (if esr.getLsbD 6 then .write else .read) ∧ (c = .unresolved ⟨11⟩ ∨
    (0x24#6 = 0x24#6 ∧ esr.extractLsb' 0 6 = 0x21#6 ∧ c = .unresolved ⟨7⟩)))

theorem ruled (f : Faulted sE e hole) (c : FaultClass) :
    (linuxOS record.vvar record.vdso record.fa).faults.classify (entryOf sE e) kernelE (0 : Nat) c ↔
      Ruled (entryOf sE e).esr hole c := by
  obtain ⟨kind, ec, far, -⟩ := f
  generalize entryOf sE e = ent at kind ec far ⊢
  obtain ⟨k, x, y, z, w, r⟩ := ent
  cases kind; cases ec; cases far
  exact Iff.rfl

/-- Linux's rule: a fault on a page the process may use is resolved. -/
theorem classified (f : Faulted sE e hole) :
    (linuxOS record.vvar record.vdso record.fa).faults.classify (entryOf sE e) kernelE (0 : Nat)
      .resolved :=
  (ruled f _).2 (.inl ⟨page _ (by cases (entryOf sE e).esr.getLsbD 6 <;> simp), .inl rfl⟩)

theorem notEmulated (f : Faulted sE e hole) :
    ¬ (linuxOS record.vvar record.vdso record.fa).faults.classify (entryOf sE e) kernelE (0 : Nat)
      .emulated := by
  intro h
  rcases (ruled f _).1 h with ⟨_, h | h | ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, h | ⟨_, _, h⟩⟩ <;> cases h

/-- A resolved fault as an event of the contract: only what is resident changes. -/
theorem resolvedEvent {O : OSContract} {ent : Entry} {u u' : UserSide} {k k' : O.K} {tid : O.Tid}
    {o : EventOutcome O.K O.Tid} (cls : O.faults.classify ent k tid .resolved)
    (res : O.faults.resolve ent k tid k') (regs : u'.regs = u.regs)
    (region : ∀ v, O.space.region k' v = O.space.region k v)
    (content : ∀ v, O.space.content k' u' v = O.space.content k u v)
    (ret : O.ReturnToUser u' k' tid o) : O.FaultEvent ent u k tid o := by
  let P : FaultClass → Prop := fun c => O.faults.classify ent k tid c ∧
    match c with
    | .resolved => ∃ k' u', O.faults.resolve ent k tid k' ∧ u'.regs = u.regs ∧
        (∀ va, O.space.region k' va = O.space.region k va) ∧
        (∀ va, O.space.content k' u' va = O.space.content k u va) ∧ O.ReturnToUser u' k' tid o
    | .emulated => ∃ v, O.faults.emulatedValue ent k v ∧ O.ReturnToUser { u with regs :=
        { u.regs with
          gpr := fun j => if j.val = (ent.esr.extractLsb' 5 5).toNat then v else u.regs.gpr j
          pc := u.regs.pc + 4#64 } } k tid o
    | .unresolved sig => O.Deliver u k tid sig true o
    | .silent => ∃ u' k', O.faults.silent u k tid u' k' ∧ O.ReturnToUser u' k' tid o
  exact (show Exists P from ⟨.resolved, cls, k', u', res, regs, region, content, ret⟩)

theorem resolved (D : DeploymentConstraints record.os) (step : EntryStep Rat sE e)
    (f : Faulted sE e hole) {a : LArgs} (b : Back a sC sC t) :
    EntryY.Atomic record.vvar record.vdso record.fa Rat D record.tidOf record.main
      (TagClosed (SignerFootprint record)) (entryControls (MachineProfile sC)) kernelE
      (handledFault t) (.entry e) kernel := by
  have noSvc : ¬ SvcEntry sE e := by
    intro h
    have := f.ec.symm.trans h.2
    revert this; decide
  have inv : linuxResumeInv t kernel 0 :=
    resumeInv_of_profile b.profile ((congrArg UserSide.map b.view).trans opened.map) b.keys
  have ret : (linuxOS record.vvar record.vdso record.fa).ReturnAs (userSide sC) kernel (0 : Nat)
      (.resume t (0 : Nat) kernel) :=
    .inl ⟨fun sig h => by
      have p : (kernel.sig.pending 0 ||| kernel.sig.sharedPending) &&& OSWitness.Linux.sigBit sig.num ≠ 0#64 := h.1
      exact p (by simp [kernel, SealK.sealK]),
      t, b.view, inv, rfl⟩
  have event : (linuxOS record.vvar record.vdso record.fa).Event sE e kernelE (0 : Nat)
      (.resume t (0 : Nat) kernel) := by
    refine .inr ?_
    rw [ite_eq_left f.kind, ite_eq_right (by rw [f.ec]; decide)]
    refine resolvedEvent (k' := kernel) (u' := userSide sC) (classified f) ?_ ?_ (fun _ => rfl) ?_
      (.inl ret)
    · exact ⟨kernel.stored, kernel.lazyFree, kernel.stackReserve, fun _ h => h, fun _ h => h,
        settled kernel _⟩
    · rw [f.user]; exact userE.symm
    · intro v; rw [f.user]; exact (contentE v).symm
  have foot : ∀ X : Nat → Prop, ∀ p, (t.mem[p]? ≠ sE.mem[p]?) ↔
      (SvcEntry sE e ∧ X p) ∨ Changed (handledFault t) p := fun X p =>
    ⟨.inr, fun h => h.elim (fun h => (noSvc h.1).elim) id⟩
  have ks : KernelStep (linuxOS record.vvar record.vdso record.fa) Rat record.tidOf kernelE kernel
      (handledFault t) :=
    ⟨rfl, _, _, _, _, rfl, e, step, .inl event, foot _, foot _,
      fun p => ⟨False.elim, fun h => (noSvc h.1).elim⟩, fun _ h => nomatch h⟩
  refine ⟨closed _, ⟨rfl, .inl ks, fun _ _ _ _ h => by cases h; rfl⟩, ?_, ⟨noSvc, notEmulated f⟩,
    fun _ _ => rfl, fun _ => b.resume, ⟨⟨?_, fun v _ => ?_⟩, fun _ _ h => (nomatch h),
      Comparator.Repeated.config b.profile b.ready⟩⟩
  · exact ⟨rfl, step, .inl event, _, _, _, _, rfl, foot _, foot _,
      fun p => ⟨False.elim, fun h => (noSvc h.1).elim⟩, fun _ h => nomatch h⟩
  · exact (congrArg UserSide.regs f.user).trans (userE.trans (congrArg UserSide.regs b.view).symm)
  · change space.content kernelE (userSide e) v = space.content kernel (userSide t) v
    rw [f.user, b.view]; exact contentE v

/-- Both kernel steps on one set of states: Linux takes the page of the two inputs away, the
comparator's first load faults, and a real return from the kernel reaches a state with
the page back. -/
theorem steps : ∃ (e t : St) (a : LArgs), Landed t ∧ EntryStep Rat sE e ∧ Faulted sE e hole ∧
    el0ReadByte? sE hole = none ∧ sE.regs = sC.regs ∧ NoResidual.AtFetch sE ∧
    a.pa = comparatorArg0 ∧ a.pb = comparatorArg1 ∧ a.ret = entry ∧
    ComparatorReady record a kernel sC ∧ ComparatorReady record a kernel t ∧
    (∀ F, EntryY.Atomic record.vvar record.vdso record.fa Rat (deployed F) record.tidOf record.main
      (TagClosed (SignerFootprint record)) (entryControls (MachineProfile sC)) kernel removal
      .environment kernelE) ∧
    ∀ D, EntryY.Atomic record.vvar record.vdso record.fa Rat D record.tidOf record.main
      (TagClosed (SignerFootprint record)) (entryControls (MachineProfile sC)) kernelE
      (handledFault t) (.entry e) kernel := by
  obtain ⟨a, x, on, access, pa, pb, ret⟩ := Comparator.Start.ready
  obtain ⟨t, l⟩ := Comparator.Returned.exists_landed Comparator.ReturnFetch.fetchOk
  obtain ⟨e, step, f⟩ := faults
  have b := Comparator.Landed.back ⟨x, on, access⟩ l
  exact ⟨e, t, a, l, step, f, cut.byteGone hole_gone, sE_regs, fetchE, pa, pb, ret,
    ⟨x, on, access⟩, b.ready, removed, fun D => resolved D step f b⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageFault
end
