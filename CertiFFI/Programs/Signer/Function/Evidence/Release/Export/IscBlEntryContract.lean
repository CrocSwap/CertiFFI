/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Base.Interface.TwoRun
public import CertiFFI.Card.Rules.Cycle.Interface.CallContractV2

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscBlEntry
open IsaWitness.Std IsaWitness.ModelIface.Model CertiFFI.Card.Rules.Std.Cycle.Call
set_option autoImplicit false

/-- A concrete projection: PC, SP and the GPRs from the registers; the rest constant. -/
def projW (y : State) : CallViewW :=
  { pc := y.regs._PC, sp := y.regs.SP_EL0, gpr := fun i => y.regs.gpr[i.val],
    vlow := fun _ => 0, fpcr := 0, dit := 0, ssbs := 0, mem := fun _ => none,
    readable := fun _ => false, exec := fun _ => false, tpidr := 0, writable := fun _ => false }

/-- The trivial contract: pre `True`, post `True`, no writes, no stack. -/
def trivC : CallContractW Unit :=
  { pre := fun _ _ => True, post := fun _ _ _ _ => True, writes := fun _ _ _ => False,
    stack := 0 }

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscBlEntry
