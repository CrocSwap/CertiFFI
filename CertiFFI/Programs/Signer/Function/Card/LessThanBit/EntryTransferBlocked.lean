/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferAtomic
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferQuiet

open IsaWitness.Release.TwoRun.DataBackedFrame (dataMemoryBacked_of_cfg_mem)
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open OSWitness.Contract OSWitness.Linux OSWitness.Standard OSWitness.Machine OSWitness.Deploy
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness (stS)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness (stQ)
set_option autoImplicit false
set_option maxRecDepth 20000

private noncomputable def edited (s : State) : State :=
  { s with regs := { s.regs with gpr := s.regs.gpr.set 0 8#64 } }

private noncomputable def editedRegs (r : OSWitness.Machine.UserRegs) : OSWitness.Machine.UserRegs :=
  { r with gpr := fun j => if j.val = 0 then 8#64 else r.gpr j }

private theorem registers (s : State) : userRegs (edited s) = editedRegs (userRegs s) := by
  have gp : (fun i : Fin 31 => (edited s).regs.gpr[i]) =
      fun i => if i.val = 0 then 8#64 else s.regs.gpr[i] := by
    funext i
    simp only [edited, Fin.getElem_fin, Vector.getElem_set, eq_comm]
  simp only [editedRegs, userRegs, projRegs, gp]
  <;> rfl

private theorem edited_cfg : ∀ va, Translate.cfgAt (edited stS) va = Translate.cfgAt stS va :=
  IsaWitness.Release.Export.WalkCongr.cfgAt_eq_of_walkRegsEq_closed
    ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl⟩

private theorem edited_mem (s : State) : (edited s).mem = s.mem := rfl

private theorem edited_side : userSide (edited stS) =
    ⟨editedRegs (userSide stS).regs, (userSide stS).map, (userSide stS).mem⟩ := by
  have mm : Translate.memOf (edited stS) = Translate.memOf stS := by unfold Translate.memOf; rw [edited_mem]
  have hm := edited_mem stS
  have maps : userMap (edited stS) = userMap stS := by
    funext va
    simp only [userMap, readTranslation, fetchTranslation, UserTranslation.readTranslation,
      UserTranslation.fetchTranslation, Translate.el0ReadPA?, Translate.el0Write?,
      Translate.el0FetchPA?, edited_cfg, mm]
  have bytes : userMem (edited stS) = userMem stS := by
    funext va
    simp only [userMem, Translate.el0ReadByte?, edited_cfg, mm, hm]
  simp only [userSide, registers, maps, bytes]

private noncomputable def blocked (tid : Nat) : LinuxK :=
  linuxThreads.save (kW tid) tid (userSide stS).regs

private theorem edited_inv (tid : Nat) : linuxResumeInv (edited stS) (blocked tid) tid := by
  obtain ⟨base, _, keys, cfg, db⟩ := resumeInv_stS tid
  have le : ∀ k, Translate.runVal (ArmFull.Functions.BigEndian k) (edited stS) = some false := by
    intro k
    cases k <;> decide +kernel
  exact ⟨base, fun _ _ _ => ⟨V1LaunchK.fullRegion, rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl⟩, keys, ⟨cfg.edscrNonDebug, cfg.mair, cfg.e0pd1, by decide +kernel⟩,
    dataMemoryBacked_of_cfg_mem (s := stS) (t := edited stS) edited_cfg (edited_mem stS) le db⟩

variable (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
  (tid : Nat)

private theorem park_event {t : State} (async : (entryOf stQ t).kind ≠ .sync)
    (view : userSide t = userSide stS) :
    (linuxOS vvar vdso fa).Event stQ t (kW tid) tid (.block (blocked tid)) := by
  refine .inr ?_
  simp only [async, ↓reduceIte, view]
  exact ⟨.silent, V1ResumeView.gb10_classify_async async, userSide stS, kW tid,
    silent_kW tid, .inr (.inl rfl)⟩

private theorem wake_step {t s : State} (el : t.regs.PSTATE.EL ≠ 0#2)
    (view : userSide t = userSide stS)
    (regs : WakeRegs (userSide stS).regs (userSide s).regs)
    (maps : (userSide s).map = (userSide stS).map)
    (bytes : (userSide s).mem = (userSide stS).mem)
    (inv : linuxResumeInv s (blocked tid) tid) :
    ∃ st, st.n = tid ∧ st.pre = t ∧ st.post = s ∧
      WakeStep (linuxOS vvar vdso fa) id (blocked tid) (blocked tid) st := by
  let diff := fun i : Nat => s.mem[i]? ≠ t.mem[i]?
  let st : RunStep := ⟨tid, false, .atomic diff diff (fun _ => False) none, t, s⟩
  refine ⟨st, rfl, rfl, rfl, rfl, diff, diff, _, rfl, el, (userSide stS).regs, (userSide s).regs,
    ?_, regs, .inl ⟨?_, s, ?_, inv, rfl⟩, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => id⟩
  · change (if tid = tid then some (userSide stS).regs else (kW tid).saved tid) = _
    simp only [ite_true]
  · exact V1LaunchK.launchKFor_noDeliverable vvar vdso fa stS tid tid
  · change userSide s = ⟨_, (userSide t).map, (userSide t).mem⟩
    rw [view, ← maps, ← bytes]

private theorem at_base {base pa pb ret : BitVec 64} {s : State}
    (body : BodyAt base pa pb ret s) (pc : s.regs._PC = base) :
    (userSide s).regs.gpr 0 = pa := by
  obtain ⟨_, _, _, _, _, _, _, _, g, x0, _, _, _, _, ⟨j, hj, addr, inv, _⟩, _⟩ := body
  have first : s.regs._PC = base + BitVec.ofNat 64 (4 * 0) := by rw [pc]; simp
  have eq : j = 0 := CT0Run.idx_inj hj (by decide) (addr.symm.trans first)
  subst j
  have tr : track s.regs.gpr = g := inv.1
  exact (congrArg Rs.x0 tr).trans x0

private theorem edited_resident : ResidentX 0x80#64 0#64 0#64 (edited stS) := by
  constructor
  · intro va h
    change ((userSide (edited stS)).mem va).isSome
    rw [edited_side]
    exact residentX_stS.1 va h
  · intro j hj
    have mm : Translate.memOf (edited stS) = Translate.memOf stS := by
      unfold Translate.memOf
      rw [edited_mem]
    simp only [Translate.el0FetchPA?, edited_cfg, mm]
    exact residentX_stS.2 j hj

/-- A timer IRQ can take the silent block arm. The contract then admits
both the saved X0 and a different X0 with identical mappings and memory. -/
theorem blocked_input :
    let O := linuxOS vvar vdso fa
    ∃ (t : State) (k : LinuxK) (good bad : RunStep),
      BodyAt 0x80#64 0#64 0#64 0#64 stQ ∧ EntryStep Rat stQ t ∧
      (entryOf stQ t).kind ≠ .sync ∧ LinuxQuiet tid FW (kW tid) (userSide t) ∧
      O.Event stQ t (kW tid) tid (.block k) ∧
      KernelStep O Rat id (kW tid) k (eventStep O tid stQ t t) ∧
      ViewKept O FW k (userSide t) k (userSide stS) ∧
      good.n = tid ∧ good.pre = t ∧ good.post = stS ∧ WakeStep O id k k good ∧
      bad.n = tid ∧ bad.pre = t ∧ WakeStep O id k k bad ∧
      (userSide bad.post).mem = (userSide good.post).mem ∧
      (userSide bad.post).map = (userSide good.post).map ∧
      (userSide good.post).regs.gpr 0 = 0#64 ∧ (userSide bad.post).regs.gpr 0 = 8#64 ∧
      BodyAt 0x80#64 0#64 0#64 0#64 good.post ∧
      ResidentX 0x80#64 0#64 0#64 bad.post ∧ ¬ BodyAt 0x80#64 0#64 0#64 0#64 bad.post ∧
      ∀ F, ¬ ViewKept O F k (userSide t) k (userSide bad.post) := by
  intro O
  obtain ⟨t, body, step, el, async, view⟩ := irq_input
  have q : LinuxQuiet tid FW (kW tid) (userSide stQ) := by
    rw [ExitRWitness.userSide_stQ]
    exact linuxQuiet_kW tid
  have inv : linuxResumeInv stS (blocked tid) tid := resumeInv_stS tid
  obtain ⟨good, gn, gp, gu, gw⟩ := wake_step vvar vdso fa tid step.2.2 view
    (.inl rfl) rfl rfl inv
  have regs : WakeRegs (userSide stS).regs (userSide (edited stS)).regs := by
    rw [edited_side]
    exact .inr (.inl ⟨8#64, rfl⟩)
  obtain ⟨bad, bn, bp, bu, bw⟩ := wake_step vvar vdso fa tid step.2.2 view regs
    (by rw [edited_side]) (by rw [edited_side]) (edited_inv tid)
  have park := park_event vvar vdso fa tid async view
  have kept : ViewKept O FW (blocked tid) (userSide t) (blocked tid) (userSide stS) := by
    rw [view]
    exact ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩
  refine ⟨t, blocked tid, good, bad, body, step, async, body_quiet_irq body q step,
    park, kernel_of_event (O := O) (k := kW tid) (l := blocked tid) id tid step (.inr ⟨park, rfl⟩), kept, gn, gp, gu, gw, bn, bp, bw, ?_⟩
  rw [bu, gu, edited_side, view]
  refine ⟨rfl, rfl, cardEntryU_stS.x0, rfl, body_of_entry cardEntryU_stS cardEntryS_stS,
    edited_resident, ?_, ?_⟩
  · intro h
    have pc : (edited stS).regs._PC = 0x80#64 := rfl
    have x := at_base h pc
    rw [edited_side] at x
    exact (by decide : (8#64) ≠ 0#64) x
  intro F kept
  have h : (8#64) = 0#64 := (congrArg (fun r => r.gpr 0) kept.1).trans cardEntryU_stS.x0
  exact (by decide : (8#64) ≠ 0#64) h

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
