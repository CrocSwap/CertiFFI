/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Release.EntryPhases
public import CertiFFI.Card.Bridge.Release.Export.WalkCongr
public import CertiFFI.Card.Rules.Release.Export.CT0LdpHcall
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Witness

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open OSWitness.Contract OSWitness.Linux OSWitness.Standard OSWitness.Machine
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness (stS)
set_option autoImplicit false

private theorem mem_pending (u : State) :
    ({ u with regs := Register.BTypeNext.set 1#2 u.regs } : State).mem = u.mem := rfl

private theorem same_view {s t : State}
    (hc : ∀ va, Translate.cfgAt s va = Translate.cfgAt t va)
    (hm : s.mem = t.mem) (hr : userRegs s = userRegs t) :
    userSide s = userSide t := by
  have mm : Translate.memOf s = Translate.memOf t := by unfold Translate.memOf; rw [hm]
  have maps : userMap s = userMap t := by
    funext va
    simp only [userMap, readTranslation, fetchTranslation, IsaWitness.Std.UserTranslation.readTranslation,
      IsaWitness.Std.UserTranslation.fetchTranslation, Translate.el0ReadPA?, Translate.el0Write?,
      Translate.el0FetchPA?, hc, mm]
  have bytes : userMem s = userMem t := by
    funext va
    simp only [userMem, Translate.el0ReadByte?, hc, mm, hm]
  unfold userSide
  rw [hr, maps, bytes]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- The Linux resume invariant alone does not force a cleared next type.
This is a state counterexample, with no claim of actual ERET reachability. -/
theorem pending_resume (tid : Nat) :
    ∃ s : State, linuxResumeInv s (kW tid) tid ∧ userSide s = userSide stS ∧
      Register.BTypeNext.get (seeReset s).regs = 1#2 ∧
      s.mem = stS.mem ∧ ∀ base pa pb, ¬ CardEntryS base pa pb s := by
  let s := { stS with regs := Register.BTypeNext.set 1#2 stS.regs }
  have hc : ∀ va, Translate.cfgAt s va = Translate.cfgAt stS va :=
    IsaWitness.Release.Export.WalkCongr.cfgAt_eq_of_walkRegsEq_closed
      ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ => rfl, fun _ _ => rfl⟩
  have hm := mem_pending stS
  refine ⟨s, ?_, same_view hc hm rfl, rfl, hm, fun _ _ _ h => ?_⟩
  · obtain ⟨base, _, keys, cfg, db⟩ := resumeInv_stS tid
    have le : ∀ k, Translate.runVal (ArmFull.Functions.BigEndian k) s = some false := by
      intro k
      cases k <;> decide +kernel
    exact ⟨base, fun _ _ _ => ⟨OSWitness.Standard.V1LaunchK.fullRegion, rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl⟩, keys,
      ⟨cfg.edscrNonDebug, cfg.mair, cfg.e0pd1, by decide +kernel⟩,
      dataMemoryBacked_of_cfg_mem (s := stS) (t := s) hc hm le db⟩
  · have bad : (1#2 : BitVec 2) = 0#2 := h.btypeNext
    cases bad

/-- The same pending state is admitted by ReturnAs and an asynchronous Event
at the witness. There is no EntryStep from stS to itself, so this does not
exhibit a kernel step, a reached event or an execution of ERET. -/
theorem pending_event (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction) (tid : Nat) :
    ∃ s : State, userSide s = userSide stS ∧
      (linuxOS vvar vdso fa).ReturnAs (userSide stS) (kW tid) tid (.resume s tid (kW tid)) ∧
      (linuxOS vvar vdso fa).Event stS stS (kW tid) tid (.resume s tid (kW tid)) ∧
      Register.BTypeNext.get (seeReset s).regs = 1#2 ∧
      (∀ (real : Type) [SailReal real] (u : State), ¬ Resume real u s) ∧
      ∀ base pa pb, ¬ CardEntryS base pa pb s := by
  obtain ⟨s, inv, view, pending, _, bad⟩ := pending_resume tid
  have ret : (linuxOS vvar vdso fa).ReturnAs (userSide stS) (kW tid) tid (.resume s tid (kW tid)) :=
    .inl ⟨fun sig => V1LaunchK.launchKFor_noDeliverable vvar vdso fa stS tid tid sig,
      s, view, inv, rfl⟩
  have noEret : ∀ (real : Type) [SailReal real] (u : State), ¬ Resume real u s := by
    intro real inst u resume
    have zero : Register.BTypeNext.get (seeReset s).regs = 0#2 :=
      IsaWitness.Release.Export.BtypeNextCycle.instructionExecute_ok_btypeNext
        (real := real) (u := u) (t := s) resume.2.1
    rw [pending] at zero
    cases zero
  refine ⟨s, view, ret, .inr ?_, pending, noEret, bad⟩
  have async : (entryOf stS stS).kind ≠ .sync :=
    V1ResumeView.async_of_irq_pc (by
      rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.pc]
      decide)
  simp only [async, ↓reduceIte]
  exact ⟨.silent, V1ResumeView.gb10_classify_async async, userSide stS, kW tid,
    silent_kW tid, .inl ret⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
