/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.Landed
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Fetch

/-! The example's return from the kernel: one real return instruction, run on the model's own cycle, and
what it leaves. The kernel code is artificial: one return instruction, no handler. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open Sail ArmFull ArmFull.Functions
open OSWitness.Machine
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign

open CertiFFI.Card.Interrupt.Entry.Interrupted.AfterReturn
open CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.ReturnPage (Hyp ramR byteR holds)
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.HandlerRun (userR landed ctPC g0 sp0)
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Later (Rest)
variable (i : Fin 2) {t : State}

theorem regs0 : (start i).regs = userR g0 sp0 ctPC := by krfl

/-- The fetch of the return instruction finds its 36 bytes. -/
theorem bytes : Hyp (start i).mem ramR byteR := by
  apply holds .ctKernel (Shared.state i).mem
  intro a h
  have l := lookup (bt := .ctKernel) (x := a) (.inl h)
  have b : 0x500000000 ≤ a := by unfold tables root at h; omega
  have key : ¬ Shared.descriptor.key.contains a := by
    unfold Card.Entry.Buffer.contains
    change ¬ (0x420010000 ≤ a ∧ a < 0x420010020)
    omega
  have msg : ¬ Shared.msgBuffer.contains a := by
    unfold Card.Entry.Buffer.contains
    change ¬ (0x420020000 ≤ a ∧ a < 0x420020020)
    omega
  rw [Shared.outside i key msg]
  exact l

/-- A real return instruction, run on the model's own cycle, ends in a state with these registers. -/
theorem returns : ∃ t, (∃ u, Resume Rat u t) ∧ t.regs = landed g0 sp0 ctPC ∧ t.mem = (start i).mem := by
  obtain ⟨t, res, regs, mem⟩ := Returned.comes
    (Fetch.fetchOk (bytes i))
  exact ⟨t, ⟨_, res⟩, regs, mem⟩

theorem base : Base (start i) (start i).regs := by
  refine ⟨fun l _ => LocAlg.copy_self l _, rfl, rfl, ?_, ?_⟩
  · rw [regs0]; decide +kernel
  · unfold MemModel.Bridge.EL0.SpeOff MemModel.Bridge.EL0.speKey
    have h : _get_PMBLIMITR_EL1_Type_E ((userR g0 sp0 ctPC).bank_BitVec_64 .PMBLIMITR_EL1) = 0#1 := by
      decide +kernel
    change _get_PMBLIMITR_EL1_Type_E ((start i).regs.bank_BitVec_64 .PMBLIMITR_EL1) = 0#1
    rw [regs0]; exact h

theorem written0 (regs : t.regs = landed g0 sp0 ctPC) :
    t.regs = written (start i).regs ctPC 0x1001000#64 (start i).regs.SP_EL2
      (Card.Interrupt.debugPipe (start i).regs) := by
  rw [regs, regs0, landed]

theorem kept0 (regs : t.regs = landed g0 sp0 ctPC) (mem : t.mem = (start i).mem) :
    Returned (start i) t ∧ Sees (start i).regs t.regs ∧ Rest (start i) t := by
  have w := written0 i regs
  obtain ⟨r, see⟩ := Returned.ofList mem (Subsingleton.elim _ _) (base i) w
  have p : Register.__GIC_Pending.get (userR g0 sp0 ctPC) = none := by decide +kernel
  have l : Register.__tlb_enabled.get (userR g0 sp0 ctPC) = false := by decide +kernel
  obtain ⟨a, b, c⟩ := Comparator.Landed.written_quiet
    (start i).regs ctPC 0x1001000#64 (start i).regs.SP_EL2 (Card.Interrupt.debugPipe (start i).regs)
  exact ⟨r, see, see.pc, by rw [w, a, regs0]; exact p, by rw [w, b, regs0]; exact l,
    by rw [w]; exact c, see.wide⟩

/-- The return leaves another state: the last instruction is now the return instruction. -/
theorem moved (regs : t.regs = landed g0 sp0 ctPC) : t ≠ start i := by
  intro eq
  have v := Comparator.Landed.written_word (start i).regs ctPC 0x1001000#64 (start i).regs.SP_EL2
    (Card.Interrupt.debugPipe (start i).regs)
  rw [← written0 i regs, eq, regs0] at v
  have n : Register.__ThisInstr.get (userR g0 sp0 ctPC) ≠ IsaWitness.Std.Cycle.eretWord := by
    decide +kernel
  exact n v

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign
