/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionData.Proof.User.Faults.SimpleCallKinds
public import IsaWitness.Cycle.Export.UserCallKinds

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Cycle.Proof.User.Faults
namespace CertiFFI.Card.Execution.Proof.Faults
set_option autoImplicit false

def auxCensusCallKinds : List CallKind :=
  [.pac, .profile, .debug, .failDsbTransaction, .softwareBreakpoint, .undefinedFault]

def censusCallKinds : List CallKind :=
  simpleErrorKinds ++ memCallKinds ++ auxCensusCallKinds

end CertiFFI.Card.Execution.Proof.Faults
