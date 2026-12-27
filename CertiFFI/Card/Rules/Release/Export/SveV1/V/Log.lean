/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3CallSub.Exc
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Register
public import CertiFFI.Card.Execution.Release.Export.EntryQuietJoin
public import IsaWitness.ModelIface.Decode.Export.SveV1.V.Path
public import IsaWitness.ModelIface.Decode.Export.SveV1.V.Quiet
public import IsaWitness.ModelIface.Step.Export.SveV1.V.Access
public import IsaWitness.Chip.Export.SveV1.V.Entry
public import IsaWitness.ModelIface.Decode.Export.SveV1.V.Invalid
public import CertiFFI.Card.Execution.Release.Export.DirectExit
public import IsaWitness.ModelIface.Decode.Export.SveV1.P.Trap
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.P.Entry
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Arch.Export.S3TakeExcSveSme
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Core.Export.ModelFacts

open IsaWitness.Release.Export.Faults (availableEL2)
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.ModelIface.Step.Export.UserFp
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects CertiFFI.Card.Execution.Proof.Faults
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
public section
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Step.SveV1
open CertiFFI.Card.Execution.Release.Export.Faults
open IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof IsaWitness.Std.Regime
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

open IsaWitness.ModelIface.Step.SveV1.V
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck

attribute [local instance] stepSupplier

private theorem entryEffect {s u z : State} {el : BitVec 2} {rec : ExceptionRecord}
    {pc : BitVec 64} {ex : exception}
    (phase : CycleExecReady s) (same : Drive.Same s u)
    (ctx : Iesb.EntryCtx el u)
    (ran : AArch64_TakeException el rec pc 0 u = .error (.User ex) z) :
    z.events = s.events ∧ z.mem = s.mem ∧ z.tags = s.tags := by
  have quiet := IsaWitness.ModelIface.Arch.S3El3Traps.catchQuiet_of_off s u phase.1.off same
  have log := takeException_events el rec pc 0 u z ctx quiet ex ran
  have receipt := ((IsaWitness.Std.Exception.Iesb.takeException_observed
    el rec pc 0 u ctx quiet).2 _ _ ran).2
  obtain ⟨_, _, _, _, _, _, _, _, _, mem, tags⟩ := receipt
  exact ⟨log.trans same.2.2.2, mem.trans same.2.1, tags.trans same.2.2.1⟩

private theorem supportedEffect {s u z : State} {el : BitVec 2} {rec : ExceptionRecord}
    {pc : BitVec 64} {ex : exception} (phase : CycleExecReady s)
    (off : featureAt s.regs .FEAT_TME = false) (same : Drive.Same s u)
    (support : SupportsEl u el)
    (ran : AArch64_TakeException el rec pc 0 u = .error (.User ex) z) :
    z.events = s.events ∧ z.mem = s.mem ∧ z.tags = s.tags := by
  unfold SupportsEl at support
  rw [same.1] at support
  have zero : el ≠ EL0 := by rcases support with rfl | ⟨rfl, _⟩ | rfl <;> decide
  have avail : haveEL s.regs el = true := by
    rcases support with rfl | ⟨rfl, h⟩ | rfl
    · rfl
    · exact availableEL2 h
    · exact phase.2.2.1
  have enabled (h : el = EL2) : (el2Enabled s).1 = true := by
    have user := phase.1.user
    rw [IsaWitness.Std.SimdAccess.el2EnabledSites s user.noAArch32Above user.aa64el0]
    rcases support with rfl | ⟨rfl, on⟩ | rfl
    · cases h
    · exact on
    · cases h
  exact entryEffect phase same (Decode.exceptionEntry_ctx_of_available s u same phase.1.user
    (S4Proofs.HaltedOff.haltedAt_of_off phase.1.off) phase.2.1 off el zero avail enabled) ran

private theorem composeSame {s t u : State} (a : Drive.Same s t) (b : Drive.Same t u) :
    Drive.Same s u :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.trans a.2.2.2⟩

theorem errorLog {s z : State} {ex : exception} (phase : CycleExecReady s)
    (off : featureAt s.regs .FEAT_TME = false)
    (path : EventPath s (.error (.User ex) z)) :
    z.events = s.events ∧ z.mem = s.mem ∧ z.tags = s.tags := by
  have user := phase.1.user
  cases path with
  | normal _ eq => cases eq
  | undef _ same eq => cases eq; exact ⟨same.2.2.2, same.2.1, same.2.2.1⟩
  | vector t same el support eq =>
    obtain ⟨u, level, rec, hu, pos, _, _, entry⟩ := vectorEventEntry t el support
    exact supportedEffect phase off (composeSame same hu) pos (eq.trans entry).symm
  | fp t same el support eq =>
    obtain ⟨_, u, ⟨rec, level, casesEl, _, rfl⟩, hu, lead⟩ :=
      IsaWitness.ModelIface.Step.S3CallSub.fpTrap_handoff el t
        (same.1 ▸ user.noAArch32Above) (same.1 ▸ user.aa64el0) (same.1 ▸ user.aarch64)
    have pos : SupportsEl u level := by
      unfold SupportsEl
      rw [hu.1]
      rcases casesEl with ⟨rfl, enabled, _⟩ | ⟨rfl, _⟩
      · exact .inr (.inl ⟨rfl, enabled⟩)
      · exact support
    rw [fpEntry] at eq
    exact supportedEffect phase off (composeSame same hu) pos (eq.trans lead).symm
  | bti t same eq =>
    obtain ⟨_, u, ⟨rec, _, _, _, rfl⟩, hu, lead⟩ :=
      IsaWitness.Std.Exception.branchTargetException_handoff_with_record (pcBits t) t
        (same.1 ▸ user.el0) (same.1 ▸ user.noAArch32Above.2.2)
    have ready := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs
      same.1 phase
    have ctx := Decode.branchTargetEntry_ctx t u hu ready.1.user ready.1.off
      ready.2.1 (same.1 ▸ off)
    exact entryEffect phase (composeSame same hu) ctx (eq.trans lead).symm

end CertiFFI.Card.Rules.Std.SveV1
