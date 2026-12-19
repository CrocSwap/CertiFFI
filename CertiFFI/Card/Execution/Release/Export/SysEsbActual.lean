/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.UserL5DSysEsbScope
public import CertiFFI.Card.Execution.Release.Export.Retry
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring

public noncomputable section
open IsaWitness.Release
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace CertiFFI.Card.Execution.Release.Export.SysEsb
set_option autoImplicit false

/-- Restrict the executed system calls using the full inventory's checked ESB table. -/
theorem actual_callArgs [IsaWitness.ModelIface.Step.S3ReachEsb.Facts]
    (hS4 : s4_fetchInstr_stmt)
    {real : Type} [SailReal real] {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : S3HypFullG fullInventory inv s c acc)
    {sF sX sExec : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (hReach : ReachExec s sF sX drawn w) (hE : ExecForm real inv w sX sExec d cs) :
    (cs.prog real d.fields).CallArgs
      (EsbRunR (execWritesFp (censusWritesNC d.witness ++ callWrites d.witness.effects.calls)) sX)
      (fun _ => True) :=
  IsaWitness.Cycle.Proof.User.Structure.sysEsbScope_form_callArgs hS4
    (esbFormOk_of_fullData fullInstance rfl) H hReach hE

end CertiFFI.Card.Execution.Release.Export.SysEsb
