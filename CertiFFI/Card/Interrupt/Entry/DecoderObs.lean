/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Hidden
public import CertiFFI.Card.Interrupt.RetireReplay
public import CertiFFI.Card.Interrupt.Entry.ReadInventory
public import CertiFFI.Card.Interrupt.Entry.TemplateWitness

@[expose] public section
namespace CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Interrupt IsaWitness.Std
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

def decoderObs : List Loc := openReads decoderReads ++ retireReads

theorem decoderSplit : SplitReads (openReads decoderReads) := by
  unfold SplitReads
  decide +kernel

theorem decoderClosed : ClosedWrites decoderObs replayWrites :=
  replayWrites_closed (by decide +kernel)

theorem decoderSub : openReads decoderReads ⊆ decoderObs :=
  fun _ h => List.mem_append_left _ h

theorem retireSub : retireReads ⊆ decoderObs :=
  fun _ h => List.mem_append_right _ h

end CertiFFI.Card.Interrupt.Entry
end
