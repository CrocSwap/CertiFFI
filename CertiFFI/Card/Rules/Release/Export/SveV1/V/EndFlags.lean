/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SveCycleFacts
public import IsaWitness.Release.Export.SveV1.V.Controls
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S4

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.Cycle IsaWitness.Std.UserView Exception
set_option autoImplicit false
set_option maxRecDepth 18000
attribute [local instance] stepSupplier
variable {real : Type} [SailReal real] {s f x z final : State} {w : BitVec 32} {k : DeltaKey}
  {c : Translate.Cfg} {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}

theorem undefinedSaved (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s f x drawn w) (hit : w &&& k.desc.mask = k.desc.value)
    (bad : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
      .error (.User (.Error_Undefined ())) z)
    (entry : execHandler drawn.1 drawn.2 (.Error_Undefined ()) z =
      .error (.User (.Error_ExceptionTaken ())) final) :
    z.regs = Register.SEE.set k.desc.see x.regs ∧
    final.regs.gpr = z.regs.gpr ∧ final.regs.SP_EL0 = z.regs.SP_EL0 ∧
    final.regs.bank_BitVec_64 (elrOf final.regs.PSTATE.EL) = z.regs._PC ∧
    final.regs.PSTATE.N = z.regs.PSTATE.N ∧ final.regs.PSTATE.Z = z.regs.PSTATE.Z ∧
    final.regs.PSTATE.C = z.regs.PSTATE.C ∧ final.regs.PSTATE.V = z.regs.PSTATE.V := by
  have post := (selectedAtReach (real := real) H matched reach hit).1
  have same : z.regs = Register.SEE.set k.desc.see x.regs := by
    cases post.terminal with
    | normal _ eq _ => rw [bad] at eq; cases eq
    | undef _ eq hr => rw [bad] at eq; cases eq; exact hr
    | taken _ eq _ _ => rw [bad] at eq; cases eq
  have live : CycleExecReady z := by
    cases post.outcome with
    | normal _ eq _ => rw [bad] at eq; cases eq
    | undef _ eq ready => rw [bad] at eq; cases eq; exact ready
    | taken _ eq _ => rw [bad] at eq; cases eq
  have cfg : CycleSynchronousEntryConfig z.regs := by
    rw [same]
    exact (reachedPhase H reach).2
  obtain ⟨_, handler, _, _, a, rec, regs, _, receipt⟩ :=
    finishUndefined live cfg drawn.1 drawn.2
  rw [entry] at handler
  cases handler
  obtain ⟨g, sp⟩ := entryBanks receipt
  have flags := entryFlags receipt
  rw [regs] at g sp flags
  exact ⟨same, g, sp, flags⟩

theorem takenIdle (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s f x drawn w) (hit : w &&& k.desc.mask = k.desc.value)
    (bad : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
      .error (.User (.Error_ExceptionTaken ())) z) :
    Register.SPESampleInFlight.get z.regs = false := by
  cases (selectedAtReach (real := real) H matched reach hit).1.outcome with
  | normal _ eq _ => rw [bad] at eq; cases eq
  | undef _ eq _ => rw [bad] at eq; cases eq
  | taken _ eq ready => rw [bad] at eq; cases eq; exact ready.1

theorem selectedEndFlags {detail : State → State → Prop}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (hit : w &&& k.desc.mask = k.desc.value)
    (trace : ∃ drawn f x z, ReachExec s f x drawn w ∧
      (z.regs.PSTATE.N = s.regs.PSTATE.N ∧ z.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
       z.regs.PSTATE.C = s.regs.PSTATE.C ∧ z.regs.PSTATE.V = s.regs.PSTATE.V) ∧
      (((__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
        .error (.User (.Error_Undefined ())) z ∧ execHandler drawn.1 drawn.2
          (.Error_Undefined ()) z = .error (.User (.Error_ExceptionTaken ())) final) ∨
       ((__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
        .error (.User (.Error_ExceptionTaken ())) z ∧ userEnd z = .ok () final ∧ detail x z))) :
    final.regs.PSTATE.N = s.regs.PSTATE.N ∧ final.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    final.regs.PSTATE.C = s.regs.PSTATE.C ∧ final.regs.PSTATE.V = s.regs.PSTATE.V := by
  obtain ⟨drawn, f, x, z, reach, flags, path⟩ := trace
  rcases path with ⟨bad, entry⟩ | ⟨bad, done, _⟩
  · obtain ⟨_, _, _, _, n, zero, c, v⟩ := undefinedSaved H matched reach hit bad entry
    rw [n, zero, c, v]
    exact flags
  · obtain ⟨_, _, _, _, _, _, _, n, zero, c, v, _⟩ :=
      endControls (takenIdle H matched reach hit bad) done
    rw [n, zero, c, v]
    exact flags

end CertiFFI.Card.Rules.Std.SveV1
