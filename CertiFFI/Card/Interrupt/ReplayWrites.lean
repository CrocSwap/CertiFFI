/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Static

@[expose] public section
namespace CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Forms.TwoRun
set_option autoImplicit false

/-- Allowed direct register updates inside the integer decoder.
Memory, profiling and exception calls have separate obligations. -/
def accessWrites : List Loc :=
  BtiStep.seeFootprint ++ LdstKit.ldstWrites ++
    [.nzcv,.field ._PC,.field .BTypeNext,.field .__BranchTaken,.field .Branchtypetaken,
     .bBool .SPESamplePreviousBranchAddressValid]

/-- Sampling is idle on replay. The static load/store footprint above
also covers the unreachable sampling arm. -/
def replayWrites : List Loc :=
  BtiStep.seeFootprint ++ BtiStep.allGprs ++ LdstKit.spFp ++ [.pstate .DIT, .pstate .SSBS] ++
    [.nzcv,.field ._PC,.field .BTypeNext,.field .__BranchTaken,.field .Branchtypetaken,
     .bBool .SPESamplePreviousBranchAddressValid]

theorem replayWrites_closed {pub : List Loc} (noV : ∀ l ∈ pub, isVlow l = false) :
    ∀ l ∈ pub, ∀ w ∈ replayWrites, w.overlaps l = true → w = l :=
  closed_of_noVlow noV (by decide +kernel)

end CertiFFI.Card.Interrupt
end
