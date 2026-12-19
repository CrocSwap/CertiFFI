/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Tail.TraceInv

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Tail
open IsaWitness.Std IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- `Inv` with the trace PC. -/
def MP (e : Ent) (s0 : State) (k : Nat) (s : State) : Prop := s.regs._PC = e.pcAt k ∧ Inv e s0 k s

end CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Tail
