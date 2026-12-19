/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferRestore
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferResume
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ExitRWitness

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open OSWitness.Contract OSWitness.Linux OSWitness.Standard OSWitness.Machine
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export
open LtbSealWitness (stS)
open LtbSealIrqWitness (stQ)
set_option autoImplicit false
set_option maxRecDepth 20000

theorem irq_input :
    ∃ t, BodyAt 0x80#64 0#64 0#64 0#64 stQ ∧ EntryStep Rat stQ t ∧
      t.regs.PSTATE.EL = 2#2 ∧ (entryOf stQ t).kind ≠ .sync ∧ userSide t = userSide stS := by
  obtain ⟨t, run, el, _, proj, dit, ssbs, bt, il, cfg, mem⟩ := LtbSealIrqCycle.irqCycle
  have body := body_of_entry ExitRWitness.cardEntryU_stQ ExitRWitness.cardEntryS_stQ
  have step : EntryStep Rat stQ t := by
    refine ⟨?_, LtbSealIrqWitness.el, by rw [el]; decide⟩
    change IsaWitness.Std.Cycle.machineTop Rat (seeReset stQ) = .ok () t
    rw [LtbSealIrqWitness.seeReset_stQ]
    exact run Rat
  refine ⟨t, body, step, el, (body_irq body step).2, same_view cfg mem ?_⟩
  simp only [userRegs, proj, el, LtbSealWitness.el, dit, ssbs, bt, il]
  rfl

variable (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
  (tid : Nat)

private theorem event_of_irq {t s : State}
    (async : (entryOf stQ t).kind ≠ .sync) (view : userSide t = userSide stS)
    (ret : (linuxOS vvar vdso fa).ReturnAs (userSide stS) (kW tid) tid (.resume s tid (kW tid))) :
    (linuxOS vvar vdso fa).Event stQ t (kW tid) tid (.resume s tid (kW tid)) := by
  refine .inr ?_
  simp only [async, ↓reduceIte, view]
  exact ⟨.silent, V1ResumeView.gb10_classify_async async, userSide stS, kW tid,
    silent_kW tid, .inl ret⟩

/-- One actual timer interrupt, two contract outcomes. The changed pending
latch passes the event and content checks but fails the system entry and
cannot be a machine resume. No executed kernel path is asserted. -/
theorem restore_input :
    let O := linuxOS vvar vdso fa
    let F := InFc 0x80#64 0#64 0#64
    ∃ t bad, BodyAt 0x80#64 0#64 0#64 0#64 stQ ∧ EntryStep Rat stQ t ∧
      t.regs.PSTATE.EL = 2#2 ∧ O.Event stQ t (kW tid) tid (.resume stS tid (kW tid)) ∧
      ViewKept O F (kW tid) (userSide t) (kW tid) (userSide stS) ∧
      CardEntryS 0x80#64 0#64 0#64 stS ∧ ResidentX 0x80#64 0#64 0#64 stS ∧
      BodyAt 0x80#64 0#64 0#64 0#64 stS ∧
      O.Event stQ t (kW tid) tid (.resume bad tid (kW tid)) ∧
      ViewKept O F (kW tid) (userSide t) (kW tid) (userSide bad) ∧
      ResidentX 0x80#64 0#64 0#64 bad ∧ Register.BTypeNext.get (seeReset bad).regs = 1#2 ∧
      (∀ (real : Type) [SailReal real] (u : State), ¬ Resume real u bad) ∧
      ¬ CardEntryS 0x80#64 0#64 0#64 bad := by
  intro O F
  obtain ⟨t, body, step, el, async, view⟩ := irq_input
  obtain ⟨bad, same, retBad, _, pending, noEret, fail⟩ := pending_event vvar vdso fa tid
  have ret : O.ReturnAs (userSide stS) (kW tid) tid (.resume stS tid (kW tid)) :=
    .inl ⟨V1LaunchK.launchKFor_noDeliverable vvar vdso fa stS tid tid,
      stS, rfl, resumeInv_stS tid, rfl⟩
  have kept : ViewKept O F (kW tid) (userSide t) (kW tid) (userSide stS) := by
    rw [view]
    exact ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩
  have userBad := cardEntryU_stS
  rw [← same] at userBad
  exact ⟨t, bad, body, step, el, event_of_irq vvar vdso fa tid async view ret, kept,
    cardEntryS_stS, residentX_stS, body_at_restore body step (fun _ h => h) kept residentX_stS
      cardEntryS_stS, event_of_irq vvar vdso fa tid async view retBad, by rw [same]; exact kept,
    resident_of_entry userBad, pending, noEret, fail _ _ _⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
