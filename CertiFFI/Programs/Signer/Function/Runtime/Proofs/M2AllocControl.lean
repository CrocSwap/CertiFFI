/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Release.Export.WalkCongr
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.PremiseM2
public import CertiFFI.Card.Runtime.Proofs.AllocImmediate

public section
namespace CertiFFI.Programs.Signer.Runtime
open CertiFFI.Card.Rules.Std.Cycle.Call CertiFFI.Card.Runtime
open CertiFFI.Card.OS.Standard.Call
open OSWitness.Standard.Call OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std OSWitness.Machine OSWitness.Contract
open Sail (SailReal)
set_option autoImplicit false
set_option maxRecDepth 20000


private noncomputable def edited (s : State) (pc sp : VA) : State :=
  {s with regs := {s.regs with _PC := pc, SP_EL0 := sp, gpr := (s.regs.gpr.set 0 40#64).set 30 pc}}

private theorem edited_cfg (s : State) (pc sp : VA) :
    ∀ x, Translate.cfgAt (edited s pc sp) x = Translate.cfgAt s x :=
    IsaWitness.Release.Export.WalkCongr.cfgAt_eq_of_walkRegsEq_closed
      ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ => rfl, fun _ _ => rfl⟩

private theorem views (r : LaunchRecord) (k : LinuxK) (s t : State)
    (cfg : ∀ x, Translate.cfgAt t x = Translate.cfgAt s x) (hm : t.mem = s.mem) (va : VA) :
    let v := callProj r.os (.running k s)
    let v' := callProj r.os (.running k t)
    v'.mem va = v.mem va ∧ v'.readable va = v.readable va ∧ v'.exec va = v.exec va ∧
      v'.writable va = v.writable va := by
  have mm : Translate.memOf t = Translate.memOf s := by unfold Translate.memOf; rw [hm]
  have maps : userMap t va = userMap s va := by
    simp only [userMap, readTranslation, fetchTranslation, UserTranslation.readTranslation,
      UserTranslation.fetchTranslation, Translate.el0ReadPA?, Translate.el0Write?,
      Translate.el0FetchPA?, cfg, mm]
  have bytes : userMem t va = userMem s va := by
    simp only [userMem, Translate.el0ReadByte?, cfg, mm, hm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (userMem t va <|> r.os.space.stored k va) = (userMem s va <|> r.os.space.stored k va)
    rw [bytes]
  · change (Translate.el0ReadPA? t va).isSome = (Translate.el0ReadPA? s va).isSome
    simp only [Translate.el0ReadPA?, cfg, mm]
  · change (Translate.el0FetchPA? t va).isSome = (Translate.el0FetchPA? s va).isSome
    simp only [Translate.el0FetchPA?, cfg, mm]
  · change (userMap t va).any (·.perms.write) = (userMap s va).any (·.perms.write)
    rw [maps]

private theorem edited_entry (r : LaunchRecord) (k : LinuxK) (s : State) (sp : VA)
    (el : s.regs.PSTATE.EL = 0#2) (aligned : sp.toNat % 16 = 0)
    (space : r.stackLo.toNat + 8192 ≤ sp.toNat ∧ sp.toNat ≤ r.stackHi.toNat)
    (M : HeapModel) (h : Heap)
    (stable : M.Rep (callProj r.os (.running k (edited s (r.base + allocOff) sp))) h) :
    CallEntryW (callProj r.os) (Resvof r) (r.base + allocOff) (AllocSmall M 40 8192)
      (.running k (edited s (r.base + allocOff) sp)) (r.base + allocOff) h := by
  let pc := r.base + allocOff
  let g := (s.regs.gpr.set 0 40#64).set 30 pc
  let t := edited s pc sp
  refine ⟨?_, ?_, aligned, space, ?_, by decide, by decide, by decide, stable⟩
  · change (IsaWitness.Std.UserView.projRegs t).pc = pc
    simp only [IsaWitness.Std.UserView.projRegs, t, edited, el, beq_self_eq_true, ite_true]
  · change g[30] = pc
    simp [g]
  · change g[0] = 40#64
    simp [g]

private theorem entry_el {r : LaunchRecord} {real : Type} [SailReal real]
    {D : DeploymentConstraints r.os} {k : LinuxK} {s : State} {blocks : List (VA × Nat)}
    (entry : EntriesIsCanonical r real D (.running k s) blocks) : s.regs.PSTATE.EL = 0#2 := by
  obtain ⟨_, _, _, _, _, _, _, _, a, _, _, _, eq, hel, _⟩ := entry
  exact (congrArg (fun v : State => v.regs.PSTATE.EL) (CallSt.running.inj eq).2).trans hel

private theorem edited_rep (r : LaunchRecord) (k : LinuxK) (s : State) (pc sp : VA)
    (M : HeapModel) (h : Heap) (sound : M.Sound (Lof r) (KWof r))
    (rep : M.Rep (callProj r.os (.running k s)) h) :
    M.Rep (callProj r.os (.running k (edited s pc sp))) h :=
  sound.2.2.2 (callProj r.os (.running k s)) (callProj r.os (.running k (edited s pc sp))) h rep
    rfl (fun va _ => views r k s (edited s pc sp) (edited_cfg s pc sp) rfl va)

/-- The previous M2 statement requires the allocator contract at every represented call view.
Heap stability allows a call view with PC = LR, and the first-return rule
then tests the allocation post at zero steps. This is a contract control,
without a claim that the running program ever sets LR this way. -/
theorem m2_immediate_obstruction {r : LaunchRecord} {real : Type} [SailReal real]
    {D : DeploymentConstraints r.os} {k : LinuxK} {s : State} {blocks : List (VA × Nat)}
    (entry : EntriesIsCanonical r real D (.running k s) blocks)
    {sp : VA} (aligned : sp.toNat % 16 = 0)
    (space : r.stackLo.toNat + 8192 ≤ sp.toNat ∧ sp.toNat ≤ r.stackHi.toNat) :
    ¬ leanHeapPremiseM2_legacy r real D := by
  rintro ⟨M, sound, safe, _, integrity⟩
  obtain ⟨h, rep, _⟩ := integrity _ _ entry
  have el := entry_el entry
  have stable := edited_rep r k s (r.base + allocOff) sp M h sound rep
  have he := edited_entry r k s sp el aligned space M h stable
  exact alloc_no_immediate_return he (fun h => h) safe

end CertiFFI.Programs.Signer.Runtime
