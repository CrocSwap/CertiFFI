/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SveBytePath
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.Release.Export.SveV1.Step

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
open IsaWitness.Chip IsaWitness.Chip.GB10
attribute [local instance] stepSupplier
set_option autoImplicit false
set_option maxRecDepth 16000

private theorem errorProfile {s z : State} {ex : exception} (phase : CycleExecReady s)
    (frame : ExecFrame s.regs) (before : BeforeEntry s (.error (.User ex) z))
    (kind : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true) : z.regs = s.regs := by
  have same : s.regs = Register.SEE.set (Register.SEE.get s.regs) s.regs := by
    let r := s.regs
    change r = {r with bank_Int := RegMap.set r.bank_Int .SEE (r.bank_Int .SEE)}
    rw [LocAlg.regmap_set_self]
  cases beforeTerminal ⟨phase.1.off, phase.1.user⟩ frame phase.2.2.1 same before with
  | normal _ eq _ => cases eq
  | undef _ eq regs => cases eq; exact regs.trans same.symm
  | taken _ eq _ _ => cases eq; cases kind

theorem eodProfile (p : Prog) (invalid bti : Bool) (s : State)
    (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) {ex : exception} {t : State}
    (ran : (gate bti (EodCases.eodW bti (if invalid then undefinedBody else p))).run s =
      .error (.User ex) t)
    (kind : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true) :
    t.regs = s.regs ∨ (invalid = false ∧ p.run s = .error (.User ex) t) := by
  rcases gateCases p invalid bti s matched with ⟨ok, eq⟩ | undef | ⟨_, btiRun⟩
  · exact .inr ⟨ok, eq.symm.trans ran⟩
  · rw [ran] at undef
    cases undef
    exact .inl rfl
  · have ctx := phase.1.user
    have cfg : ReadyBtiStep.ExecutionConfig s.regs :=
      ⟨ctx.el0, ctx.aarch64, ctx.aa64el0, ctx.noAArch32Above, gb10VectorLengths matched⟩
    exact .inl (errorProfile phase (executionFrame cfg encoding matched)
      (.bti s rfl (ran.symm.trans btiRun)) kind)

theorem checkProfile (p : Prog) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) {ex : exception} {t : State}
    (ran : (checkSVE p).run s = .error (.User ex) t)
    (kind : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true) :
    t.regs = s.regs ∨ ∃ u, u.regs = s.regs ∧ p.run u = .error (.User ex) t := by
  rcases accessCases p s matched with ⟨_, path⟩ | ⟨u, frame, eq⟩
  · rw [ran] at path
    exact .inl (errorProfile phase (executionFrame cfg encoding matched) path kind)
  · exact .inr ⟨u, frame.1, eq.symm.trans ran⟩

theorem pathProfile (k : Nat → Prog) (invalid bti : Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    {ex : exception} {t : State}
    (ran : (withVL fun vl => gate bti (EodCases.eodW bti
      (if invalid then undefinedBody else checkSVE (k vl)))).run s = .error (.User ex) t)
    (kind : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true) :
    t.regs = s.regs ∨ (invalid = false ∧ ∃ u, GateFrame s u ∧
      (k (lengthAt s.regs).toNat).run u = .error (.User ex) t) := by
  rcases bytePath k invalid bti s matched with ⟨v, frame, _, path⟩ | ⟨ok, u, same, eq⟩
  · rw [ran] at path
    have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs
      frame.1 phase
    have exec : ExecFrame v.regs := by rw [frame.1]; exact executionFrame cfg encoding matched
    exact .inl ((errorProfile live exec path kind).trans frame.1)
  · exact .inr ⟨ok, u, same, eq.symm.trans ran⟩

end CertiFFI.Card.Execution.Std.SveV1
