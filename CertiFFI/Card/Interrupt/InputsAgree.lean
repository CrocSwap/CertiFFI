/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Prefix
public import CertiFFI.Card.Interrupt.RetireReplay

/-! Agreement for decoding and retirement, using the two actual prefixes. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.UserView (fetchWord?)
open IsaWitness.Std.Cycle IsaWitness.Std.SveV1
open IsaWitness.Release.Export.TwoRunReachExec
open ArmFull
set_option autoImplicit false
set_option maxRecDepth 40000

private theorem nextKept {s t : State} {c : Translate.Cfg}
    (h : ReachFrame (resetSeeV42 s) t c)
    (e : Register.BTypeNext.get (resetSeeV42 s).regs = 0#2) :
    t.regs.BTypeNext = 0#2 := by
  have ag := h.agree (ls := [.field .BTypeNext]) (by decide +kernel)
  have eq := congrArg Regs.BTypeNext (ag _ (.head _))
  exact (show (resetSeeV42 s).regs.BTypeNext = t.regs.BTypeNext from eq).symm.trans e

variable {P : VA → Prop} {p : RunStep} {k l : LinuxK} {s r a entry : State}
  {c d : Translate.Cfg} {reads : List Loc}

theorem inputsAgree {f g : State} {ar aa : AccessDescriptor}
    {dr da : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hr : FetchHyp (resetSeeV42 p.pre) c ar) (ha : FetchHyp (resetSeeV42 s) d aa)
    (rr : ReachExec (resetSeeV42 p.pre) f r dr w)
    (ra : ReachExec (resetSeeV42 s) g a da w)
    (start : OpenStart P k p l s) (el : s.regs.PSTATE.EL = 0#2) (ref : p.pre.regs.PSTATE.EL = 0#2)
    (ctrl : Template entry (resetSeeV42 p.pre)) (ctrl' : Template entry (resetSeeV42 s))
    (gp : GuardTemplate entry p.pre) (gp' : GuardTemplate entry s)
    (got : fetchWord? (resetSeeV42 p.pre) p.pre.regs._PC = some w)
    (got' : fetchWord? (resetSeeV42 s) s.regs._PC = some w)
    (nr : Register.BTypeNext.get (resetSeeV42 p.pre).regs = 0#2)
    (na : Register.BTypeNext.get (resetSeeV42 s).regs = 0#2)
    (cov : Covered reads) (split : SplitReads reads) :
    Agree (reads ++ retireReads) r.regs a.regs ∧
    Register.__ThisInstr.get r.regs = w ∧ Register.__ThisInstr.get a.regs = w := by
  have left := reachFrame hr rr
  have right := reachFrame ha ra
  obtain ⟨br,wr⟩ := reachWord hr rr
  obtain ⟨ba,wa⟩ := reachWord ha ra
  have updated := prefixAgree left right start el ref ctrl ctrl' gp gp' got got'
  have decoder := ReachFrameAgree left right start el ref cov ctrl ctrl' split updated
  have user := ReachFrameAgree left right start el ref
    (by unfold Covered; decide +kernel : Covered userFields) ctrl ctrl'
    (by unfold SplitReads; decide +kernel) updated
  refine ⟨?_,wr,wa⟩
  intro x hx
  rcases List.mem_append.mp hx with read | rest
  · exact decoder x read
  rcases List.mem_append.mp rest with field | last
  · exact user x field
  simp only [List.mem_cons,List.not_mem_nil,or_false] at last
  rcases last with rfl | rfl
  · have eq : r.regs.__BranchTaken = a.regs.__BranchTaken := br.trans ba.symm
    simp only [Loc.copy,eq]
  · simp only [Loc.copy,(nextKept left nr).trans (nextKept right na).symm]

end CertiFFI.Card.Interrupt
end
