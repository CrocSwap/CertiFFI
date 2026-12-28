/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Entry.FollowOutcome
public import CertiFFI.Card.Interrupt.Entry.YBinding
public import CertiFFI.Card.Interrupt.CallBacking
public import CertiFFI.Card.Interrupt.KeepControls

@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
open OSWitness.Machine OSWitness.Linux
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.FaultProjection
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

open IsaWitness.Std.UserView (fetchWord?)
open IsaWitness.Std.Cycle IsaWitness.Std.SveV1 IsaWitness.Std.Release
open IsaWitness.Chip IsaWitness.Release.Export.TwoRunReachExec
open ArmFull ArmFull.Functions OSWitness.Standard
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open IsaWitness.Std.Cycle.Proof
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode

open IsaWitness.Release.Export.TwoRunCallProfile
variable {P : VA → Prop} {entry s a f : State} {c : Cfg} {acc : AccessDescriptor}
    {w : BitVec 32} {d : __InstrEnc × BitVec 32} {l : LinuxK}

theorem saveOfReach (h : SaveFeatures (resetSeeV42 s))
    (reach : ReachFrame (resetSeeV42 s) a c) : SaveFeatures a := by
  have e := congrArg Regs.FeatureImpl (reach.agree (ls := [.field .FeatureImpl])
    (by decide +kernel) _ (.head _))
  change (resetSeeV42 s).regs.FeatureImpl = a.regs.FeatureImpl at e
  refine ⟨by rw [reach.pstate]; exact h.el,?_,?_,?_⟩
  · unfold featureAt; rw [← e]; exact h.dit
  · unfold featureAt; rw [← e]; exact h.ssbs
  · unfold featureAt; rw [← e]; exact h.bti

/-- The branch-target check at the cycle start decides the check at the decoder input. -/
theorem passOfReach (h : IsaWitness.Release.Export.Walk.BranchOk s)
    (reach : ReachFrame (resetSeeV42 s) a c) : CertiFFI.Card.Walk.Unfaulted a.regs := by
  rcases h.reset with clear | page
  · exact .clear (by rw [reach.pstate]; exact clear)
  · refine .unguarded (reach.guarded.trans ?_)
    change UserView.fetchGuarded (resetSeeV42 s) (resetSeeV42 s).regs._PC = false
    unfold UserView.fetchGuarded
    exact congrArg (fun o : Option Bool => o.getD false) page

theorem tagOfProfiles {t : State} (x : ReplayProfile entry s) (y : ReplayProfile entry t) :
    TagMode s t := fun v c d lo a b =>
  (x.2.2.2.2.1 v c lo a).trans (y.2.2.2.2.1 v d lo b).symm

theorem makeInput (pre : entryControls (ReplayProfile entry) s)
    (y : EntryY.AccessOK (TagClosed P) l s) (save : SaveFeatures (resetSeeV42 s))
    (branch : IsaWitness.Release.Export.Walk.BranchOk s) (fetch : FetchHyp (resetSeeV42 s) c acc)
    (word : fetchWord? (resetSeeV42 s) s.regs._PC = some w)
    (reach : ReachExec (resetSeeV42 s) f a d w)
    (running : Halted () a = .ok false a)
    (low : s.regs._PC.getLsbD 55 = false)
    (stage1 : _get_SCTLR_EL2_Type_M (Register.SCTLR_EL2.get s.regs) = 1#1) :
    FollowInput entry P (entryControls (ReplayProfile entry)) l s a w := by
  have frame := reachFrame fetch reach
  have tr : cfgAt (resetSeeV42 s) (resetSeeV42 s).regs._PC = some c := by
    cases fetch.tr with
    | mapped h _ _ => exact h.cfg
    | fault _ _ h _ _ => exact h.cfg
  have mem : IsaWitness.Std.Mem.Store.MemPremises (resetSeeV42 s) := by
    cases fetch.tr with
    | mapped _ h _ => exact h
    | fault _ _ _ h _ => exact h
  have ctl := frame.agree (ls := [.bBitVec_64 .SCTLR_EL2]) (by decide +kernel)
  have eq := congrArg Register.SCTLR_EL2.get (ctl _ (.head _))
  have eq' : Register.SCTLR_EL2.get s.regs = Register.SCTLR_EL2.get a.regs := by
    change Register.SCTLR_EL2.get (resetSeeV42 s).regs = _
    simpa [Loc.copy] using eq
  have host := pre.2.2.2.2.1 _ _ (((WalkFrame.reset s).cfg _).symm.trans tr)
  obtain ⟨controls,backed⟩ := Controls.ofFetch fetch reach mem host (by rw [← eq']; exact stage1)
  have inp := inputOfFetch frame tr save.el y.tables
  obtain ⟨_,ef,it⟩ := IsaWitness.Release.Export.TwoRunReplayReady.start fetch reach
  obtain ⟨tpl,gp,upper,regime,_,next⟩ := pre.2
  exact ⟨inp,y,upper,regime,saveOfReach save frame,passOfReach branch frame,⟨c,acc,fetch,
    callFactsOfInput inp y upper controls backed ((frame.control _).trans tr) low⟩,⟨f,d,reach⟩,fetch.exec.1.off,running,
    tpl,gp,word,next,pre.2.keeps pre.1 frame ef it⟩

end CertiFFI.Card.Interrupt.Entry
end
