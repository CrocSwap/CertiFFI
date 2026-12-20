/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Hidden
public import CertiFFI.Card.Interrupt.RetireReplay
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.ReadInventory
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.TemplateWitness

@[expose] public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt IsaWitness.Std
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

def decoderObs : List Loc := decoderReads ++ retireReads

theorem decoderSplit : SplitReads decoderReads := by
  unfold SplitReads
  decide +kernel

theorem decoderClosed : ClosedWrites decoderObs replayWrites :=
  replayWrites_closed (by decide +kernel)

theorem decoderSub : decoderReads ⊆ decoderObs :=
  fun _ h => List.mem_append_left _ h

theorem retireSub : retireReads ⊆ decoderObs :=
  fun _ h => List.mem_append_right _ h

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
