/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Entry.Interrupted.Taken
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Witness
public import OSWitness.Standard.V1ResumeView
public import OSWitness.Standard.V1CallLinuxA

/-! The entry of an interrupt and a given return state with the same user side make one allowed kernel
step. The return state is a premise. What the kernel runs between the two is not modelled here. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard OSWitness.Deploy
open OSWitness.Standard.V1ProcessFrame (Source)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.MemModel.Bridge
open CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

/-- The registered rseq area names no critical section at `s`. -/
def Quiet (s : IsaWitness.Std.State) : Prop :=
  readLE (userSide s).mem (record.rseqArea + 8#64) 8 = some 0

theorem rseq_writable : RseqWritable (linuxRseqOf kernel 0) kernel := by
  have h : ∀ i : Fin 32, (kernel.regions (record.rseqArea + BitVec.ofNat 64 i.val)).any
      (fun r => r.perms.write) = true := by decide +kernel
  rw [show linuxRseqOf kernel 0 = some (linuxRseq record.rseqArea) from rfl]
  refine rseqWritable_linux _ _ ?_
  rintro a ⟨i, hi, rfl⟩
  have x := h ⟨i, hi⟩
  cases e : kernel.regions (record.rseqArea + BitVec.ofNat 64 i) with
  | none => rw [e] at x; cases x
  | some r => rw [e] at x; exact ⟨r, rfl, x⟩

/-- An interrupt changes nothing the process can see. -/
theorem silent {s : IsaWitness.Std.State} (q : Quiet s) :
    (gb10Faults linuxRseqOf).silent (userSide s) kernel 0 (userSide s) kernel := by
  have none : (linuxRseq record.rseqArea).critical (userSide s).mem = none :=
    linuxRseq_critical_none _ _ q
  have eq : linuxRseqOf kernel 0 = some (linuxRseq record.rseqArea) := rfl
  refine ⟨?_, ⟨kernel.stored, kernel.lazyFree, silentK_of_writable _ rseq_writable ?_⟩,
    fun _ _ => .inl rfl, fun _ _ => .inl rfl, fun _ h => h⟩
  · rw [eq]
    refine ⟨fun _ _ => rfl, rfl, fun _ _ => .inl fun _ _ => rfl, ?_⟩
    rw [none]
  · rw [eq]; exact rseqRedirect_of_critical _ none

/-- The kernel's part as one step: from the state with the pending interrupt to the return. -/
def handled (s t : IsaWitness.Std.State) : RunStep where
  n := record.main
  env := false
  kind := .atomic (fun p => t.mem[p]? ≠ s.mem[p]?) (fun p => t.mem[p]? ≠ s.mem[p]?)
    (fun _ => False) none
  pre := arrive s
  post := t

theorem interrupt_handled {P : VA → Prop} {entry s t : IsaWitness.Std.State}
    (D : DeploymentConstraints (linuxOS record.vvar record.vdso record.fa))
    (cfg : entryConfig record P (MachineProfile entry) kernel s)
    (el : s.regs.PSTATE.EL = 0#2) (bt : s.regs.PSTATE.BTYPE = 0#2)
    (unmasked : s.regs.PSTATE.I = 0#1) (quiet : Quiet s)
    (view : userSide t = userSide s) (inv : linuxResumeInv t kernel 0)
    (cfg' : entryConfig record P (MachineProfile entry) kernel t)
    (eret : ∃ u, Resume Rat u t) :
    ∃ e, EntryStep Rat (arrive s) e ∧ userSide e = userSide s ∧
      KernelStep (linuxOS record.vvar record.vdso record.fa) Rat record.tidOf kernel kernel
        (handled s t) ∧
      EntryY.Atomic record.vvar record.vdso record.fa Rat D record.tidOf record.main
        (TagClosed P) (entryControls (MachineProfile entry)) kernel (handled s t) (.entry e)
        kernel := by
  obtain ⟨e, step, _, kind, _, _, same⟩ := irq_taken cfg el bt unmasked
  have async : (entryOf (arrive s) e).kind ≠ .sync := by rw [kind]; exact fun h => nomatch h
  have ret : (linuxOS record.vvar record.vdso record.fa).ReturnAs (userSide s) kernel (0 : Nat)
      (.resume t (0 : Nat) kernel) :=
    .inl ⟨fun sig h => by
      have p : (kernel.sig.pending 0 ||| kernel.sig.sharedPending) &&& OSWitness.Linux.sigBit sig.num ≠ 0#64 := h.1
      exact p (by simp [kernel, SealK.sealK]),
      t, view, inv, rfl⟩
  have event : (linuxOS record.vvar record.vdso record.fa).Event (arrive s) e kernel (0 : Nat)
      (.resume t (0 : Nat) kernel) := by
    refine .inr ?_
    simp only [async, ↓reduceIte, same]
    exact ⟨.silent, V1ResumeView.gb10_classify_async async, userSide s, kernel, silent quiet,
      .inl ret⟩
  have noSvc : ¬ SvcEntry (arrive s) e := fun h => async h.1
  have foot : ∀ X : Nat → Prop, ∀ p, (t.mem[p]? ≠ s.mem[p]?) ↔
      (SvcEntry (arrive s) e ∧ X p) ∨ Changed (handled s t) p := fun X p =>
    ⟨.inr, fun h => h.elim (fun h => (noSvc h.1).elim) id⟩
  have ks : KernelStep (linuxOS record.vvar record.vdso record.fa) Rat record.tidOf kernel kernel
      (handled s t) :=
    ⟨rfl, _, _, _, _, rfl, e, step, .inl event, foot _, foot _,
      fun p => ⟨False.elim, fun h => (noSvc h.1).elim⟩, fun _ h => nomatch h⟩
  refine ⟨e, step, same, ks, ?_⟩
  refine ⟨?_, ⟨rfl, .inl ks, fun _ _ _ _ h => by cases h; rfl⟩, ?_, ⟨noSvc, ?_⟩, fun _ _ => rfl,
    fun _ => eret, ⟨⟨?_, fun v _ => ?_⟩, fun _ _ h => (nomatch h), cfg'⟩⟩
  · rintro v w ⟨y, hy, vy⟩ vw
    refine ⟨y, hy, ?_⟩
    have e : CertiFFI.Card.Rules.Release.Export.KitMem.TagEq v w := by
      unfold CertiFFI.Card.Rules.Release.Export.KitMem.TagEq CertiFFI.Card.Rules.Release.Export.KitMem.untag
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_and,
        show (0x00ffffffffffffff#64).toNat = 2 ^ 56 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
      exact vw
    exact Eq.trans (Eq.symm e) vy
  · exact ⟨rfl, step, .inl event, _, _, _, _, rfl, foot _, foot _,
      fun p => ⟨False.elim, fun h => (noSvc h.1).elim⟩, fun _ h => nomatch h⟩
  · exact linuxOS_async_not_emulated async
  · exact congrArg UserSide.regs (same.trans view.symm)
  · change space.content kernel (userSide e) v = space.content kernel (userSide t) v
    rw [same, view]

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted
