/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.Internal.UndefEntry
public import CertiFFI.Card.Execution.Release.Export.SveRegisterCycle
import IsaWitness.ModelIface.Step.Export.S3Undef
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3Undef
public import CertiFFI.Card.Execution.Release.Export.SveSuffixLog
public import CertiFFI.Card.Execution.Release.Export.SveAccess
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.Release.Export.SveV1.Step

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Regime
set_option autoImplicit false
attribute [local instance] stepSupplier

theorem undefinedRoute {z final : State} {enc : __InstrEnc} {word : BitVec 32}
    (live : CycleExecReady z) (cfg : CycleSynchronousEntryConfig z.regs)
    (entry : execHandler enc word (.Error_Undefined ()) z =
      .error (.User (.Error_ExceptionTaken ())) final) :
    let target := undefTarget (el2Enabled z).1 ((Register.HCR_EL2.get z.regs).getLsbD 27)
    ∃ (before : State) (rec : ExceptionRecord), before.regs = z.regs ∧ before.mem = z.mem ∧
      rec.exceptype = .Exception_Uncategorized ∧ (target = EL1 ∨ target = EL2) ∧
      AArch64_TakeException target rec z.regs._PC 0 before =
        .error (.User (.Error_ExceptionTaken ())) final ∧
      Iesb.Receipt Iesb.entrySub target rec z.regs._PC 0 before final ∧
      final.regs.PSTATE.EL = target ∧
      final.regs.bank_BitVec_64 (elrOf target) = z.regs._PC := by
  intro target
  have a64 : UsingAArch32 () z = .ok false z :=
    IsaWitness.Std.Exception.usingAArch32_false z live.1.user.aarch64
      (by simp [live.1.user.aa64el0])
  have trapped : ((IsSEE (.Error_Undefined ()) || IsUNDEFINED (.Error_Undefined ())) ||
      IsUNPREDICTABLE (.Error_Undefined ())) = true := rfl
  simp only [execHandler, trapped, ite_true, bind, EStateM.bind, a64,
    Bool.false_eq_true, ite_false] at entry
  obtain ⟨before, rec, same, kind, _, route⟩ :=
    IsaWitness.ModelIface.Step.S3Undef.undef_handoff z live.1.user.el0
  rw [route] at entry
  have ctx := Decode.branchTargetEntry_ctx z before same live.1.user live.1.off live.2.1 cfg.2.1
  have quiet := Decode.catchQuiet_of_off z before live.1.off same
  have receipt := ((IsaWitness.Std.Exception.Iesb.takeException_observed target rec
    _ _ before ctx quiet).2
    _ _ entry).2
  have levels : target = EL1 ∨ target = EL2 := by
    unfold target
    rw [IsaWitness.Std.Exception.undefTarget_eq]
    split <;> simp
  refine ⟨before, rec, same.1, same.2.1, kind, levels, entry, receipt, ?_, ?_⟩
  · obtain ⟨_, _, _, _, _, ps, _⟩ := receipt
    simp only [ps, entryPState, apply_ite ProcState.EL, ite_self]
  · obtain ⟨_, _, _, saved, _⟩ := receipt
    exact saved

open IsaWitness.Std.Cycle IsaWitness.Chip IsaWitness.Chip.GB10

theorem undefinedRegisterReady {real : Type} [SailReal real] {s f x z : State}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} {k : DeltaKey}
    {c : Translate.Cfg} {acc : AccessDescriptor} (H : FetchHyp s c acc)
    (matched : MatchesChipFull gb10 s.regs) (reach : ReachExec s f x drawn w)
    (reg : RegisterKey k) (hit : w &&& k.desc.mask = k.desc.value)
    (bad : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
      .error (.User (.Error_Undefined ())) z) :
    CycleExecReady z ∧ CycleSynchronousEntryConfig z.regs := by
  have post := registerAtReach (real := real) H matched reach reg hit
  have cfg := (reachedPhase H reach).2
  constructor
  · cases post.outcome with
    | normal _ eq _ | taken _ eq _ => rw [bad] at eq; cases eq
    | undef _ eq phase => rw [bad] at eq; cases eq; exact phase
  · cases post.terminal with
    | normal _ eq _ | taken _ eq _ _ => rw [bad] at eq; cases eq
    | undef _ eq same =>
      rw [bad] at eq
      cases eq
      rw [same]
      exact cfg

end CertiFFI.Card.Execution.Std.SveV1
