/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.SystemPair
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.DecoderFeatures

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt CertiFFI.Card.Walk
open IsaWitness.Chip IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Release.Export.TwoRunReachExec
open ArmFull
set_option autoImplicit false
set_option maxRecDepth 30000

theorem systemInput {entry s m f : State} {i : Fin 20} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (chip : CoreMatches (GB10.core i) entry.regs)
    (tpl : Template entry s) (fetch : FetchHyp s c acc)
    (reach : ReachExec s f m drawn w) (bt : m.regs.PSTATE.BTYPE = 0#2) :
    SysOp.Enabled m := by
  have frame := reachFrame fetch reach
  have early :=
    congrArg Regs.FeatureImpl (tpl.fields (.field .FeatureImpl) (by decide +kernel))
  have late :=
    congrArg Regs.FeatureImpl (frame.agree (ls := [.field .FeatureImpl]) (by decide +kernel) _ (.head _))
  change s.regs.FeatureImpl = entry.regs.FeatureImpl at early
  change s.regs.FeatureImpl = m.regs.FeatureImpl at late
  have feat (x : Feature) : featureAt m.regs x = featureAt entry.regs x := by
    unfold featureAt
    rw [← late,early]
  have on : ∀ j : Fin 20, (GB10.core j).implemented .FEAT_SB = some true ∧
      (GB10.core j).implemented .FEAT_DIT = some true ∧
      (GB10.core j).implemented .FEAT_SSBS = some true := by decide +kernel
  refine ⟨bt,frame.ready.1.user,(decoderFeatures chip tpl frame).2.2.2,?_,?_,?_,decoderReady fetch reach⟩
  · rw [feat]; exact chip.2.2 _ _ (on i).1
  · rw [feat]; exact chip.2.2 _ _ (on i).2.1
  · rw [feat]; exact chip.2.2 _ _ (on i).2.2

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
