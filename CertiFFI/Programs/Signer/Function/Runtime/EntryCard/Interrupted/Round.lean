/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.ResumeInvariant
public import CertiFFI.Card.Interrupt.Entry.Interrupted.FetchArrived
public import CertiFFI.Card.Rules.Release.Export.S3RebuildMem
public import CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUser

/-! One round: arrival, fetch, entry and return. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.Std.UserView IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts (agree_symm)
open CertiFFI.Card.Interrupt CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

/-- The critical-section field of the rseq area is zero. -/
theorem quiet_of_bytes {s : IsaWitness.Std.State}
    (zero : ∀ i < 8, userMem s (ProcessChecks.base + 8 + BitVec.ofNat 64 i) = some 0) : Quiet s := by
  unfold Quiet
  change readLE (userMem s) (ProcessChecks.base + 8) 8 = some 0
  exact ProcessChecks.zeroRead _ _ _ zero

/-- The hardware's part as one step: the timer interrupt becomes pending. -/
def arrival (s : IsaWitness.Std.State) : RunStep where
  n := record.main
  env := true
  kind := .atomic (fun _ => False) (fun _ => False) (fun _ => False) none
  pre := s
  post := arrive s

theorem closed (P : VA → Prop) : EntryY.Closed (KitMem.TagClosed P) := by
  rintro v w ⟨y, hy, vy⟩ vw
  refine ⟨y, hy, ?_⟩
  have e : IsaWitness.Release.Export.KitMem.TagEq v w := by
    unfold IsaWitness.Release.Export.KitMem.TagEq IsaWitness.Release.Export.KitMem.untag
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_and, show (0x00ffffffffffffff#64).toNat = 2 ^ 56 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
    exact vw
  exact Eq.trans (Eq.symm e) vy

/-- Everything `EntryY.Atomic` asks of the arrival, except that the kernel model has such a step:
that is new in OSWitness 99573a5d (`ArrivalStep`, the same text as here). -/
theorem arrival_restores {P : VA → Prop} {entry s : IsaWitness.Std.State}
    (cfg : entryConfig record P (MachineProfile entry) kernel s) :
    CertiFFI.Card.Entry.Interrupted.ArrivalStep kernel kernel (arrival s) ∧
      EntryY.Restores (KitMem.TagClosed P)
        (EntryY.Config (KitMem.TagClosed P) (record.tidOf record.main)
          (entryControls (MachineProfile entry))) kernel (arrival s) .environment kernel := by
  have step : CertiFFI.Card.Entry.Interrupted.ArrivalStep kernel kernel (arrival s) :=
    ⟨rfl, rfl, ⟨_, rfl⟩, _, _, _, rfl, fun _ => id, fun _ => id, fun _ => id⟩
  obtain ⟨same, kept⟩ := step.restores (r := record) (P := P) (entry := entry) cfg
  exact ⟨step, ⟨⟨same.regs, same.bytes⟩, fun _ _ h => (nomatch h), kept⟩⟩

/-- One round from `s` to `t`. The hypotheses on `t` are the return from the kernel. -/
theorem round {P : VA → Prop} {entry s t : IsaWitness.Std.State}
    (D : OSWitness.Deploy.DeploymentConstraints (linuxOS record.vvar record.vdso record.fa))
    (cfg : entryConfig record P (MachineProfile entry) kernel s)
    (el : s.regs.PSTATE.EL = 0#2) (bt : s.regs.PSTATE.BTYPE = 0#2)
    (unmasked : s.regs.PSTATE.I = 0#1)
    (aligned : s.regs._PC.toNat % 4 = 0) (code : ∀ i < 4, P (s.regs._PC + BitVec.ofNat 64 i))
    (clean : OSWitness.Deploy.NoResidual.AtFetch s)
    (map : userMap s = userMap state)
    (zero : ∀ i < 8, userMem s (ProcessChecks.base + 8 + BitVec.ofNat 64 i) = some 0)
    (view : userSide t = userSide s) (keys : pacKeysOf t = pacKeysOf state)
    (cfg' : entryConfig record P (MachineProfile entry) kernel t)
    (elt : t.regs.PSTATE.EL = 0#2) (eret : ∃ u, Resume Rat u t) :
    OSWitness.Deploy.NoResidual.AtFetch (handled s t).pre ∧
    ∃ e, EntryStep Rat (arrive s) e ∧ userSide e = userSide s ∧
      EntryY.Atomic record.vvar record.vdso record.fa Rat D record.tidOf record.main
        (KitMem.TagClosed P) (entryControls (MachineProfile entry)) kernel (handled s t) (.entry e)
        kernel := by
  have prof : MachineProfile entry t := by
    have c := cfg'
    unfold entryConfig EntryY.Config at c
    rw [ite_eq_left elt] at c
    exact c.1.2
  have m : userMap t = userMap state := (congrArg UserSide.map view).trans map
  obtain ⟨e, step, same, _, atomic⟩ := interrupt_handled D cfg el bt unmasked (quiet_of_bytes zero)
    view (resumeInv_of_profile prof m keys) cfg' eret
  exact ⟨fetch_arrived cfg el aligned code clean, e, step, same, atomic⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted
