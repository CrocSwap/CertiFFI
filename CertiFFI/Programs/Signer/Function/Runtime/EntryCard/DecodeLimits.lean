/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Static
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Code

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt
open CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open IsaWitness.Std
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

def logicLimits : Limits :=
  ⟨LdstKit.ldstReads,[.branchTargetException],[]⟩

def loadLimits : Limits :=
  ⟨LdstKit.ldstReads,[.branchTargetException,.read,.write,.spAlignmentFault],[769,6,1208,1209]⟩

theorem orrStatic : logicLimits.check (word 3) = true := by decide +kernel
theorem ldrStatic : loadLimits.check (word 29) = true := by decide +kernel

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
