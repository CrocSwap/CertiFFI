/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import CertiFFI.Card.Execution.Release.Export.Faults
public import IsaWitness.Cycle.Export.UserFormGap

/-! # User L2 (M9) Specialize static fault checks at the actual decode or SEE retry. -/

open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release.Export.FormInventory
open IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry

namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false

public theorem CheckedFaults.at_case {fs : List Form} (checked : CheckedFaults fs)
    [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory]
    [IsaWitness.ModelIface.ModelFacts.ForArch] [RestoreAlg.Facts] [RestoreCompose.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s f x r : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (H : S3HypFullG fullInventory inv s c acc) (reach : ReachExec s f x drawn w)
    (form : ExecForm real inv w x r d cs) (mem : d.form ∈ fs) :
    ExecInvP (censusWritesFp d.witness) x r ∧
    (cs.prog real d.fields).CallArgs @FaultArg (fun _ => True) ∧
    Prog.ErrorQuiet (Exception.Iesb.entryReadLocs ++ errorOrderUserLocs)
      @PartTakenTerm (cs.prog real d.fields) ∧
    (∀ k ∈ nonDirect d.witness.effects.calls, k ∈ simpleKinds) := by
  have static := checked d.form mem _ (H.invCanon _ _ d.inInv)
  have order := static.2 cs form.1 real d.fields
  have safe := hF.drawsSafe_s3_free _ _ _ _ H _ _ d.inInv real cs form.1 d.fields
  exact ⟨(formGapCtx H reach form).2, order.2 _, ErrorOrder.quiet order.1 safe, static.1⟩

end CertiFFI.Card.Execution.Release.Export.Faults
