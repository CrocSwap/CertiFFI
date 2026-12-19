/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SveBytePath
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Selected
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

theorem byteExit {s x : State} {idx : Int} (k : Nat → Prog) (invalid bti : Bool)
    (phase : CycleExecReady x) (frame : ExecFrame x.regs)
    (see : s.regs = Register.SEE.set idx x.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (finish : invalid = false → ∀ u, GateFrame s u →
      let result := (k (lengthAt s.regs).toNat).run u
      RegisterExit result ∧ TerminalExit x idx result) :
    let result := (withVL fun vl => gate bti (EodCases.eodW bti
      (if invalid then undefinedBody else checkSVE (k vl)))).run s
    RegisterExit result ∧ TerminalExit x idx result := by
  dsimp only
  rcases bytePath k invalid bti s matched with ⟨v, same, body, pre⟩ | ⟨ok, u, same, eq⟩
  · have full := same.1.trans see
    have seen := IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready idx phase
    have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs
      (t := v) (by exact full) seen
    have cfg : ExecFrame v.regs := by rw [full]; exact frame
    exact ⟨bodyExit live cfg body, beforeTerminal ⟨phase.1.off, phase.1.user⟩ frame
      phase.2.2.1 full pre⟩
  · rw [eq]
    exact finish ok u same

end CertiFFI.Card.Execution.Std.SveV1
