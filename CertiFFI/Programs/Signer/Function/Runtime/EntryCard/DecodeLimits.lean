/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Static

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt
open IsaWitness.Std
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

def logicLimits : Limits :=
  ⟨LdstKit.ldstReads,[.branchTargetException],[]⟩

def loadLimits : Limits :=
  ⟨LdstKit.ldstReads,[.branchTargetException,.read,.write,.spAlignmentFault],[769,6,1208,1209]⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
