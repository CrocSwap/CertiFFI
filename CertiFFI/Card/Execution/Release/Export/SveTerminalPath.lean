/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SveByteExit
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

theorem memoryDispatchSplit {real : Type} [SailReal real] {key : DeltaKey}
    {w : BitVec 32} {x : State} (ready : Ready key x) (phase : CycleExecReady x)
    (enc : ThisInstrA64 x.regs) (matched : MatchesChipFull gb10 x.regs)
    {invalid bti : Bool} {k : Nat → Prog}
    (dispatch : (__DecodeA64 (real := real) x.regs._PC.toNat w : SailM Unit) x =
      (withVL fun vl => gate bti (EodCases.eodW bti
        (if invalid then undefinedBody else checkSVE (k vl)))).run
        {x with regs := Register.SEE.set key.desc.see x.regs}) :
    let m := __DecodeA64 (real := real) x.regs._PC.toNat w
    RegisterRelease x key.desc.see m ∨
      (invalid = false ∧ ∃ u, GateFrame {x with regs := Register.SEE.set key.desc.see x.regs} u ∧
        CycleExecReady u ∧ m x = (k (lengthAt x.regs).toNat).run u) := by
  let s : State := {x with regs := Register.SEE.set key.desc.see x.regs}
  have seen : CycleExecReady s :=
    IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready key.desc.see phase
  have cfg : ReadyBtiStep.ExecutionConfig x.regs :=
    ⟨ready.el0, ready.aarch64, ready.aa64el0, ready.noAArch32Above,
      ready.implementationParameters⟩
  have frame := executionFrame cfg enc matched
  rcases bytePath k invalid bti s matched with ⟨v, same, body, pre⟩ | ⟨ok, u, same, eq⟩
  · have full : v.regs = Register.SEE.set key.desc.see x.regs := same.1
    have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs
      same.1 seen
    have vf : ExecFrame v.regs := by rw [full]; exact frame
    have term := beforeTerminal ⟨phase.1.off, phase.1.user⟩ frame phase.2.2.1 full pre
    rw [← dispatch] at term
    obtain ⟨⟨noME, noSee⟩, kept⟩ := term.release
    refine .inl ⟨?_, term, noME, noSee, kept⟩
    rw [dispatch]
    exact bodyExit live vf body
  · exact .inr ⟨ok, u, same,
      IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs same.1 seen,
      dispatch.trans eq⟩

end CertiFFI.Card.Execution.Std.SveV1
