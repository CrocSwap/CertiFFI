/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.UserSveGate
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Terminal
import IsaWitness.ModelIface.Core.Export.ModelFacts

public section
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Execution.Std.SveV1
open Sail.ConcurrencyInterfaceV1 IsaWitness.ModelIface.Model
open IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Std.SimdAccess IsaWitness.Std.BtiStep
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
set_option autoImplicit false
set_option maxRecDepth 16000

private theorem noUserGate {s z : State} {ex : exception} (phase : CycleExecReady s)
    (frame : ExecFrame s.regs)
    (before : BeforeEntry s (.error (.User ex) z))
    (taken : IsExceptionTaken ex = true) (user : z.regs.PSTATE.EL = EL0) : False := by
  have same : s.regs = Register.SEE.set (Register.SEE.get s.regs) s.regs := by
    let r := s.regs
    change r = {r with bank_Int := RegMap.set r.bank_Int .SEE (r.bank_Int .SEE)}
    rw [LocAlg.regmap_set_self]
  cases beforeTerminal ⟨phase.1.off, phase.1.user⟩ frame phase.2.2.1 same before with
  | normal _ eq _ => cases eq
  | undef _ eq _ => cases eq; cases taken
  | taken _ eq _ upper => cases eq; exact upper user

theorem accessLevel (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) {ex : exception} {z : State}
    (ran : (checkSVE .done).run s = .error (.User ex) z)
    (taken : IsExceptionTaken ex = true) (user : z.regs.PSTATE.EL = EL0) : False := by
  refine noUserGate phase (executionFrame cfg encoding matched) ?_ taken user
  have path := accessPath .done s matched
  rw [ran] at path
  cases path with
  | normal t _ eq =>
    rw [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1.run_done] at eq
    cases eq
  | undef t same eq => exact .undef t same eq
  | vector t same el supp eq => exact .vector t same el supp eq
  | fp t same el supp eq => exact .fp t same el supp eq

theorem eodLevel (p : Prog) (invalid bti : Bool) (s : State)
    (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) {ex : exception} {t : State}
    (ran : (gate bti (EodCases.eodW bti (if invalid then undefinedBody else p))).run s =
      .error (.User ex) t)
    (taken : IsExceptionTaken ex = true) (user : t.regs.PSTATE.EL = EL0) :
    invalid = false ∧ p.run s = .error (.User ex) t := by
  rcases gateCases p invalid bti s matched with ⟨ok, eq⟩ | undef | ⟨_, btiRun⟩
  · exact ⟨ok, eq.symm.trans ran⟩
  · rw [ran] at undef
    cases undef
    cases taken
  · have ctx := phase.1.user
    have cfg : ReadyBtiStep.ExecutionConfig s.regs :=
      ⟨ctx.el0, ctx.aarch64, ctx.aa64el0, ctx.noAArch32Above,
        gb10VectorLengths matched⟩
    exact (noUserGate phase (executionFrame cfg encoding matched)
      (.bti s rfl (ran.symm.trans btiRun)) taken user).elim

end CertiFFI.Card.Execution.Std.SveV1
