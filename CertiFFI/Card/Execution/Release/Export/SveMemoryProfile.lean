/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SveTerminal
public import CertiFFI.Card.Execution.Release.Export.SveMemoryRelease
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Step.Export.S3Undef

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.Std.SimdLength IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
attribute [local instance] stepSupplier
set_option autoImplicit false
set_option maxRecDepth 16000
open IsaWitness.Std.Cycle

private theorem onlyTaken {m : SailM Unit} {u : State}
    (safe : ∀ e z, m u = .error (.User e) z → IsExceptionTaken e = true) :
    Decode.NoSee (m u) := by
  cases eq : m u with
  | ok => trivial
  | error e z =>
    cases e with
    | User ex =>
      have h := safe ex z eq
      cases ex <;> cases h <;> rfl
    | _ => trivial

theorem memoryProfile {real : Type} [SailReal real] {key : DeltaKey}
    {w : BitVec 32} {x : State} (ready : Ready key x) (phase : CycleExecReady x)
    (enc : ThisInstrA64 x.regs) (matched : MatchesChipFull gb10 x.regs)
    {invalid bti : Bool} {k : Nat → Prog}
    (dispatch : (__DecodeA64 (real := real) x.regs._PC.toNat w : SailM Unit) x =
      (withVL fun vl => gate bti (EodCases.eodW bti
        (if invalid then undefinedBody else checkSVE (k vl)))).run
        {x with regs := Register.SEE.set key.desc.see x.regs})
    (inv : ExecInvW [] x x)
    (normal : invalid = false → ∀ u : State, u.regs = Register.SEE.set key.desc.see x.regs →
      u.mem = x.mem → CycleExecReady u → ∀ e z,
      (k (lengthAt x.regs).toNat).run u = .error (.User e) z → IsExceptionTaken e = true)
    {ex : exception} {z : State}
    (run : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .error (.User ex) z)
    (kind : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true) :
    CycleSynchronousEntryConfig z.regs ∧ KernelMaintainedCfg z.regs := by
  rcases memoryExecutionSplit ready phase enc matched dispatch
    (fun ok u same live => onlyTaken (normal ok u same.1 same.2.1 live)) with
    post | ⟨ok, u, same, live, eq⟩
  · cases post.terminal with
    | normal _ eq _ => rw [run] at eq; cases eq
    | taken _ eq _ _ => rw [run] at eq; cases eq; cases kind
    | undef _ eq same =>
      rw [run] at eq
      cases eq
      rw [same]
      exact ⟨inv.1.1.2.1.1, seeKernel _ _ inv.1.1.2.2.1⟩
  · have taken := normal ok u same.1 same.2.1 live ex z (eq.symm.trans run)
    cases ex <;> cases taken <;> cases kind

theorem memoryLevel {real : Type} [SailReal real] {key : DeltaKey}
    {w : BitVec 32} {x : State} (ready : Ready key x) (phase : CycleExecReady x)
    (enc : ThisInstrA64 x.regs) (matched : MatchesChipFull gb10 x.regs)
    {invalid bti : Bool} {k : Nat → Prog}
    (dispatch : (__DecodeA64 (real := real) x.regs._PC.toNat w : SailM Unit) x =
      (withVL fun vl => gate bti (EodCases.eodW bti
        (if invalid then undefinedBody else checkSVE (k vl)))).run
        {x with regs := Register.SEE.set key.desc.see x.regs})
    (normal : invalid = false → ∀ u : State, u.regs = Register.SEE.set key.desc.see x.regs →
      u.mem = x.mem → CycleExecReady u → ∀ e z,
      (k (lengthAt x.regs).toNat).run u = .error (.User e) z →
        IsExceptionTaken e = true ∧ z.regs.PSTATE.EL ≠ EL0)
    {ex : exception} {z : State}
    (run : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .error (.User ex) z)
    (taken : IsExceptionTaken ex = true) : z.regs.PSTATE.EL ≠ EL0 := by
  rcases memoryExecutionSplit ready phase enc matched dispatch
    (fun ok u same live => onlyTaken fun e z err =>
      (normal ok u same.1 same.2.1 live e z err).1) with post | ⟨ok, u, same, live, eq⟩
  · cases post.terminal with
    | normal _ eq _ => rw [run] at eq; cases eq
    | undef _ eq _ => rw [run] at eq; cases eq; cases taken
    | taken _ eq _ upper => rw [run] at eq; cases eq; exact upper
  · exact (normal ok u same.1 same.2.1 live ex z (eq.symm.trans run)).2

end CertiFFI.Card.Execution.Std.SveV1
