/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Entry.ReplayInputs
public import CertiFFI.Card.Interrupt.Entry.FullResidue
public import CertiFFI.Card.Interrupt.BranchProfile
public import CertiFFI.Card.Interrupt.InputsAgree
public import IsaWitness.Release.Export.TwoRunInterruptDecoderReady
public import CertiFFI.Card.Interrupt.Packed

open IsaWitness.Release.Export.Interrupt (decoderReady)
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
open ArmFull

variable {P : VA → Prop} {k l : LinuxK} {p : RunStep} {s r a : State} {c d : Cfg}
  [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts] [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]

theorem followDecode {entry b f g : State} {w : BitVec 32}
    {ar aa : AccessDescriptor} {dr da : __InstrEnc × BitVec 32}
    {inv : InventoryWitnesses} {form : DecodedForm inv}
    (row : FullResidue entry P p w) (facts : CoreFacts entry.regs)
    (h : CyclePair P k p l s r a) (hr : CallFacts P r c) (ha : CallFacts P a d)
    (low : r.regs.PSTATE.EL = 0#2) (ref : CertiFFI.Card.Walk.Unfaulted r.regs)
    (pass : CertiFFI.Card.Walk.Unfaulted a.regs)
    (fr : FetchHyp (resetSeeV42 p.pre) c ar) (fa : FetchHyp (resetSeeV42 s) d aa)
    (rr : ReachExec (resetSeeV42 p.pre) f r dr w)
    (ra : ReachExec (resetSeeV42 s) g a da w)
    (ctrl : Template entry (resetSeeV42 p.pre)) (ctrl' : Template entry (resetSeeV42 s))
    (gp : GuardTemplate entry p.pre) (gp' : GuardTemplate entry s)
    (got : fetchWord? (resetSeeV42 p.pre) p.pre.regs._PC = some w)
    (got' : fetchWord? (resetSeeV42 s) s.regs._PC = some w)
    (nr : Register.BTypeNext.get (resetSeeV42 p.pre).regs = 0#2)
    (na : Register.BTypeNext.get (resetSeeV42 s).regs = 0#2)
    (dec : CertiFFI.Card.Walk.Decoded p.pre p.post w r b form) :
    RefRun p w r b ∧ Register.__ThisInstr.get r.regs = w ∧ Register.__ThisInstr.get a.regs = w ∧
    Replay.Decoded Rat (Related decoderObs replayWrites r.regs a.regs (PairMem P p.pre s))
      (CallFault P s p.pre a) w b a := by
  obtain ⟨agree,wr,wa⟩ := inputsAgree fr fa rr ra h.start
    (h.right.el.symm.trans h.save.el) (h.left.el.symm.trans low)
    ctrl ctrl' gp gp' got got' nr na decoderCovered decoderSplit
  have feat : r.regs.FeatureImpl = a.regs.FeatureImpl :=
    by
      have e := agree (.field .FeatureImpl) (decoderSub (by decide +kernel))
      have x := congrArg Regs.FeatureImpl e
      exact x
  rcases row with ordinary | ⟨op,rfl⟩
  · have site := ordinary.site (replayInputs h hr ha ref pass)
      (BranchCalls.ofOff decoderClosed hr.controls.off ha.controls.off)
      facts h.start ctrl ctrl' (reachFrame fr rr) (reachFrame fa ra)
    have run := RefRun.ofDecoded dec (site.late (decoderReady fr rr))
    exact ⟨run,wr,wa,site.decoded ⟨RegPair.start _ agree,PairMem.start h.left h.right⟩ feat
      (fun q floor pos => ⟨decoderReady fr rr q floor pos,decoderReady fa ra q floor pos⟩) run.decode⟩
  obtain ⟨b₀,ok,mem,regs⟩ := op.decode (systemInput facts ctrl fr rr ref)
  obtain ⟨z,actual,memA,regsA⟩ := op.decode (systemInput facts ctrl' fa ra pass)
  have run := RefRun.ofDecoded dec (by intro x err; rw [ok] at err; cases err)
  have same : b₀ = b := by injection ok.symm.trans run.decode
  subst b₀
  have dit :=
    congrArg (fun q : Regs => q.PSTATE.DIT) (agree (.pstate .DIT) (retireSub (by decide +kernel)))
  change r.regs.PSTATE.DIT = a.regs.PSTATE.DIT at dit
  have gpr : r.regs.gpr = a.regs.gpr := by
    apply Vector.ext
    intro i hi
    let j : Fin 31 := ⟨i,hi⟩
    have eq := agree (.gpr j) (retireSub (by simp [retireReads,userFields]))
    simpa [Loc.copy,j] using congrArg (fun q : Regs => q.gpr[i]) eq
  refine ⟨run,wr,wa,.inl ⟨z,actual,op.pair decoderClosed agree dit gpr regs regsA,?_⟩⟩
  rw [mem,memA]
  exact PairMem.start h.left h.right

end CertiFFI.Card.Interrupt.Entry
end
