/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryReady
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferKept

open IsaWitness.Release.Export.SveV1Closed (missingSysValid s3V2Top_Facts)
open IsaWitness.Std.UserView.Abi (Image)
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
open IsaWitness.Std.UserView.Abi IsaWitness.Std.UserView CertiFFI.Card.OS.Standard
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export.CardNoRetry CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export.SveV1Closed S3Rebuild S3RebuildCfg CycleKeepsUserSplitPL CycleKeepsUserSplitPT
open OSWitness.Standard OSWitness.Contract OSWitness.Machine OSWitness.Linux
open OSWitness.Deploy OSWitness.Deploy.MemLink
set_option autoImplicit false
attribute [local instance] missingSysValid s3V2Top_Facts

/-- Entry and B3 at the matching environment endpoint supply frame coverage
for the first own cycle, even with intervening environment steps. -/
theorem framed_first {vvar vdso : OSWitness.Machine.VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {D : DeploymentConstraints (linuxOS vvar vdso fa)}
    {tidOf : Nat → Nat} {main i j : Nat} {x : RealRun} {s0 e : State} {kS : LinuxK}
    {seq : List RunStep} {raw vs : List LinuxK} {cyc : List RunStep → Nat → RunStep → Prop}
    {st : RunStep} {F : BitVec 64 → Prop}
    {a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb : BitVec 64} {img : Image}
    (run : SeqRunKFromWith (linuxOS vvar vdso fa) Rat D tidOf cyc main s0 kS seq raw)
    (view : SuffixViewAt (linuxOS vvar vdso fa) Rat D tidOf main x s0 kS seq raw vs)
    (prev : sufPrev main s0 seq i = some e)
    (entry : CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb img (userSide e))
    (covered : ∀ va, InFc base pa pb va → F va)
    (hj : seq[j]? = some st) (kind : st.kind = .cycle) (idx : ownIdx main seq j = i)
    (sail : cyc seq j st → SailCycleV42 Rat st.pre st.post)
    (advance : ∀ k l, SegEnds main s0 seq raw i k e l st.pre → st.pre.regs.PSTATE.EL = 0#2 →
      CardEntryS base pa pb st.pre ∧ ResidentX base pa pb st.pre ∧
      ViewKept (linuxOS vvar vdso fa) F k (userSide e) l (userSide st.pre)) :
    FramedSuccessor Rat main seq i (i + 1) := by
  have hn := run.2.2.2.2.1 j st hj
  have act := run.2.2.1.1 j st hj
  rw [kind] at act
  obtain ⟨he, cycle⟩ := act
  obtain ⟨pre, post⟩ := run.2.2.2.2.2.2.2 j st hj kind
  have pos := post_at_ownIdx hj hn he
  rw [idx] at pos
  obtain ⟨m, u, a, k, l, _, hm, hn', he', ord, _, ha, _, _, _, _, ends, _, _⟩ :=
    EntryTransfer.prior_action run view pos post
  have eq := ownIdx_unique hj hn he hm hn' he' (idx.trans ord.symm)
  subst m
  cases Option.some.inj (hj.symm.trans hm)
  cases Option.some.inj (prev.symm.trans ha)
  obtain ⟨sys, res, kept⟩ := advance k l ends pre
  have ready := EntryTransfer.ready_of_kept entry covered kept res sys
  have first := framed_of_ready hj hn he kind (Nat.le_of_eq idx.symm) (by decide : 0 < 35) ready (sail cycle) post
  rwa [idx] at first

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
end
