/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunDitFrame
public import IsaWitness.Release.Export.TwoRunDitEnd
public import CertiFFI.Card.Rules.Release.TwoRun.RetFrameKeep
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.AluWord
public import IsaWitness.Release.Export.KitStoreFrame
public import IsaWitness.Release.Export.KitLoadFrame
public import IsaWitness.Release.Export.KitBranchFrame
/-! D2507. DIT restrictions for CT0 and its wrapper. These are the actual form write
sets and the frame rules used by the word kits. Memory calls need their own frame,
as in the LDP invariant, in addition to the form's explicit writes. -/
@[expose] public noncomputable section
open Sail ArmFull IsaWitness.ModelIface.Model IsaWitness.Std
open IsaWitness.Forms IsaWitness.Release.TwoRun.RetWord
open IsaWitness.Release.Export.SvebM1b
namespace CertiFFI.Card.Rules.Release.TwoRun.Dit
open IsaWitness.Release.TwoRun
set_option autoImplicit false
set_option maxRecDepth 12000

theorem see_keeps (n : Int) (r : Regs) :
    (Register.SEE.set n r).PSTATE.DIT = r.PSTATE.DIT := rfl

end CertiFFI.Card.Rules.Release.TwoRun.Dit
