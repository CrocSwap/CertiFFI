/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Mask.Words

/-! Every uninterrupted run (`SysRun`) in the linked text of the signing kernel, called functions included,
has the same `PSTATE.I` at both ends, if the start state has DIT, SSBS and SB. In such a run each step is
a successful cycle from EL0 to EL0 that starts with no interrupt pending. Taken interrupts, kernel steps
and the state after a return from the kernel are not covered. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Mask
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Entry
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Function.CTKernel
open OSWitness.Machine OSWitness.Linux
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false

/-- Any kernel state serves to number the steps of a run; the statement does not mention it. -/
private def anyKernel : LinuxK := OSWitness.Standard.v1QuietK 1 0

/-- At every address that `Load` admits. -/
theorem signer_mask [Load] (a : CtSignArgs) {n : Nat} {s t : State} (f : Features s)
    (run : SysRun (imageEnv Load.layout a witnessImage) n s t) :
    t.regs.PSTATE.I = s.regs.PSTATE.I :=
  (sysRun_keeps (covered.text a) anyKernel f run).1

/-- The same at the address of the example machine. -/
theorem witness_mask (a : CtSignArgs) {n : Nat} {s t : State} (f : Features s)
    (run : SysRun (imageEnv witnessLayout a witnessImage) n s t) :
    t.regs.PSTATE.I = s.regs.PSTATE.I :=
  @signer_mask Load.signed a n s t f run

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Mask
