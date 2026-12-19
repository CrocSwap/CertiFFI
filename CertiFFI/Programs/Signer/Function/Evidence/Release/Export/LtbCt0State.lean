/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Memory
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Regs

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
open Sail ArmFull IsaWitness.ModelIface.Model IsaWitness.Std
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness (stC)
set_option autoImplicit false

/-- The two entry states. -/
noncomputable def stK (k : Bool) : State :=
  { stC with regs := regsK, mem := CertiFFI.Card.Tests.State.W11.ram.foldl (fun m x => m.insert x (byteK k x)) ∅ }

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
