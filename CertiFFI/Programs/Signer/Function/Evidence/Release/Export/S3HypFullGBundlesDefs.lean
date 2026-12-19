/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscLdpArm
public import CertiFFI.Card.Tests.State.CardW11
public import CertiFFI.Card.Rules.Release.Export.CardProgress
public import CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.S3HypFullGBundles
set_option autoImplicit false
open CertiFFI.Card.Tests.State
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open IsaWitness.Release.Export.CodeFetchView
open CertiFFI.Card.Rules.Release.Export.CodeFetchView
open CertiFFI.Card.Rules.Release.Export.CardCycle CertiFFI.Card.Rules.Release.Export.CardCore
open CertiFFI.Card.Rules.Release.Export.S3Rebuild CertiFFI.Card.Rules.Release.Export.S3RebuildStartW11
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open Sail ArmFull ArmFull.Functions IsaWitness.Release
open IsaWitness.Release.Export
open CertiFFI.Card.Tests.State.W11
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscLdpArm

/-- The `.instr` content of a cycle from `u` to `t` whose fetched word is `w`: the decoded form's
execution point `sX`/`sExec`, the reach of `sX`, the form's run to `sMid` (or a taken exception
ending at EL0), and the end-of-instruction step to `t` (`CycleOutcome.instr`'s fields). -/
def InstrDetail (real : Type) [SailReal real] (inv : InventoryWitnesses) (u t : State)
    (w : BitVec 32) : Prop :=
  ∃ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
    ExecForm real inv w sX sExec d cs ∧ (∃ sF drawn, ReachExec u sF sX drawn w) ∧
    ((cs.prog real d.fields).run sExec = .ok () sMid ∨
      ((cs.prog real d.fields).run sExec = .error (.User (.Error_ExceptionTaken ())) sMid ∧
        sMid.regs.PSTATE.EL = 0#2)) ∧
    EndOfInstructionPost sMid t

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.S3HypFullGBundles
