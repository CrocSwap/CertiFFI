/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Forms.InstructionFields

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Forms.Impl
set_option autoImplicit false

def x4 : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.Fields := ⟨0#1, 0#2, 0#5, 0#6, 31#5, 1#5⟩

def x5 : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.Fields := ⟨0#1, 0#2, 0#5, 0#6, 31#5, 19#5⟩

def x11 : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields := ⟨1#1, 0#2, 9#5, 0#6, 8#5, 9#5⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Alloc
