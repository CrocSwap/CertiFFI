/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryFrame
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferSail

open IsaWitness.Release.Export.SveV1Closed (hI0)
open IsaWitness.Release.Export.SveV1Closed (I0 missingSysValid s3V2Top_Facts)
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export.CardNoRetry CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export.SveV1Closed S3Rebuild S3RebuildCfg CycleKeepsUserSplitPL CycleKeepsUserSplitPT
open OSWitness.Machine OSWitness.Standard
set_option autoImplicit false
attribute [local instance] missingSysValid s3V2Top_Facts

/-- A ready comparator instruction on this exact raw step discharges
the frame branch of the induction. The initial index cannot use it. -/
theorem framed_of_ready {seq : List RunStep} {main i0 j k : Nat} {st : RunStep}
    {a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64}
    (atStep : seq[j]? = some st) (hn : st.n = main) (he : st.env = false)
    (kind : st.kind = .cycle) (lo : i0 ≤ ownIdx main seq j)
    (hk : k < 35)
    (ready : Ready I0 hI0 (real := Rat) Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 k (seeReset st.pre))
    (cycle : SailCycleV42 Rat st.pre st.post) (el : st.post.regs.PSTATE.EL = 0#2) :
    FramedSuccessor Rat main seq i0 (ownIdx main seq j + 1) := by
  obtain ⟨c, acc, sF, start, avoid, step⟩ := EntryTransfer.frame_of_ready hk ready cycle el
  exact ⟨by omega, j, st, atStep, hn, he, kind, rfl, Words.invNoLs64, c, acc, words k, sF, start, avoid, step⟩

theorem not_framed_at_entry {real : Type} [Sail.SailReal real] (main : Nat)
    (seq : List RunStep) (i0 : Nat) : ¬ FramedSuccessor real main seq i0 i0 :=
  fun h => Nat.lt_irrefl _ h.1

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
end
