/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Entry.FollowCycle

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

variable {P : VA → Prop} {k l : LinuxK} {p : RunStep} {s r a : State} {c d : Cfg}
  [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts] [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]


variable {entry t : State} {w : BitVec 32}
    {controls : State → Prop} {tid : Nat}

/-- The reference cycle returns to EL0. Replay that cycle against itself
to recover its final walks before interpreting a partial actual store. -/
theorem followOutcome (row : FullResidue entry P p w) (facts : CoreFacts entry.regs)
    (ev : OpenEvidence P p w)
    (left : ∀ r : State, (∃ f dr, ReachExec (resetSeeV42 p.pre) f r dr w) →
      Halted () r = .ok false r → FollowInput entry P controls k p.pre r w)
    (right : FollowInput entry P controls l s a w)
    (start : OpenStart P k p l s) (mode : TagMode s p.pre) (cy : SailCycleV42 Rat s t) :
    OpenOutcome P (EntryY.Config (TagClosed P) tid controls) k p l s t := by
  obtain ⟨inv,_,_,r,b,form,dec,fin⟩ := ev.startAndEnd
  have ref := left r dec.reach dec.running
  have post : WalkFrame p.pre p.post ∧ Access P k p.post := by
    have same : OpenStart P k p k p.pre := ⟨.of_eq rfl,fun _ _ => .inl rfl⟩
    have tags : TagMode p.pre p.pre := by
      intro v c d _ x y
      cases Option.some.inj (x.symm.trans y)
      rfl
    rcases followCycle (tid := tid) row facts ev dec (fun run => fin run.decode) ref ref
      same tags ev.ref.cycle with ⟨el,walk,_,cfg⟩ | ⟨away,_⟩
    · unfold EntryY.Config at cfg
      rw [ite_eq_left el] at cfg
      exact ⟨walk,accessOfY cfg.2⟩
    · exact (away ev.ref.elPost).elim
  rcases followCycle (tid := tid) row facts ev dec (fun run => fin run.decode) ref right
    start mode cy with ⟨_,_,commit,cfg⟩ | ⟨away,retry⟩
  · exact .of_commit commit (fun _ => cfg)
  · exact .of_retry away (retry post.1 post.2)

end CertiFFI.Card.Interrupt.Entry
end
