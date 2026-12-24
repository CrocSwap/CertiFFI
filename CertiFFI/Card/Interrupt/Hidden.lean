/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.InputFrame
public import CertiFFI.Card.Interrupt.Template
public import CertiFFI.Card.Interrupt.RegPair
public import CertiFFI.Card.Interrupt.ReplayWrites

/-! Split agreement at instruction decode into locations kept by the real
prefix, user locations and the residual bookkeeping written by the prefix. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.TwoRunReachExec
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
set_option autoImplicit false
set_option maxRecDepth 20000

def SplitReads (reads : List Loc) : Prop :=
  ∀ l ∈ reads, l ∈ updatedReads ∨ ∀ w ∈ reachFp, w.overlaps l = false

theorem loadStoreSplit : SplitReads shortReads := by
  unfold SplitReads
  decide +kernel

variable {P : VA → Prop} {p : RunStep} {k l : LinuxK} {s r a : State}
  {reads : List Loc} {entry : State} {c d : Translate.Cfg}

theorem ReachFrameAgree (left : ReachFrame (resetSeeV42 p.pre) r c)
    (right : ReachFrame (resetSeeV42 s) a d)
    (start : OpenStart P k p l s) (el : s.regs.PSTATE.EL = 0#2)
    (ref : p.pre.regs.PSTATE.EL = 0#2)
    (cov : Covered reads)
    (ctrl : Template entry (resetSeeV42 p.pre))
    (ctrl' : Template entry (resetSeeV42 s))
    (split : SplitReads reads)
    (changes : Agree updatedReads r.regs a.regs) :
    Agree reads r.regs a.regs := by
  have early := decoderAgree (ctrl.control cov) (ctrl'.control cov) ref el
    ((congrArg unbranched (regsOfReset p.pre)).trans
      (start.saved.regs.trans (congrArg unbranched (regsOfReset s)).symm))
  intro x hx
  by_cases u : x ∈ updatedReads
  · exact changes x u
  have kept := (split x hx).resolve_left u
  have stable : ∀ y ∈ [x], ∀ w ∈ reachFp, w.overlaps y = false := by
    simpa only [List.mem_singleton,forall_eq] using kept
  have before : Agree [x] (resetSeeV42 p.pre).regs (resetSeeV42 s).regs :=
    by simpa [Agree] using early x (List.mem_filter.mpr ⟨hx,decide_eq_true u⟩)
  exact Facts.agree_trans (Facts.agree_symm (left.agree stable))
    (Facts.agree_trans before (right.agree stable)) x (List.mem_singleton_self x)

theorem updatedAgree
    (guard : r.regs.bank_Bool .InGuardedPage = a.regs.bank_Bool .InGuardedPage)
    (bt : r.regs.BTypeCompatible = a.regs.BTypeCompatible)
    (pipe : r.regs.bank_BitVec_32 ._EDSCR = a.regs.bank_BitVec_32 ._EDSCR)
    (events : r.regs.bank_BitVec_64 .SPESampleEvents = a.regs.bank_BitVec_64 .SPESampleEvents)
    (sample : r.regs.bank_BitVec_8 .SPESampleSubclass = a.regs.bank_BitVec_8 .SPESampleSubclass) :
    Agree updatedReads r.regs a.regs := by
  intro x hx
  simp only [updatedReads,List.mem_cons,List.not_mem_nil,or_false] at hx
  have self := IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_refl
    (l := x) (r := a.regs) x (List.mem_singleton_self x)
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · simpa only [Loc.copy,guard] using self
  · simp only [Loc.copy,bt]
  · simpa only [Loc.copy,pipe] using self
  · simpa only [Loc.copy,sample] using self
  · simpa only [Loc.copy,events] using self

theorem GuardTemplate.walk {t : State} (g : GuardTemplate entry s)
    (walk : WalkFrame s t) : GuardTemplate entry t := by
  intro v b h
  exact g v b ((walk.guarded v).symm.trans h)

theorem GuardTemplate.eq {v : VA} (g : GuardTemplate entry s)
    (ok : (UserView.el0FetchGuarded? s v).isSome) :
    UserView.fetchGuarded s v = UserView.fetchGuarded entry v := by
  obtain ⟨b,h⟩ := Option.isSome_iff_exists.mp ok
  rw [g v b h]
  simp [UserView.fetchGuarded,h]

theorem startRelated {M : Memory → Memory → Prop}
    (left : ReachFrame (resetSeeV42 p.pre) r c) (right : ReachFrame (resetSeeV42 s) a d)
    (start : OpenStart P k p l s) (el : s.regs.PSTATE.EL = 0#2)
    (ref : p.pre.regs.PSTATE.EL = 0#2)
    (cov : Covered reads)
    (ctrl : Template entry (resetSeeV42 p.pre))
    (ctrl' : Template entry (resetSeeV42 s))
    (split : SplitReads reads)
    (changes : Agree updatedReads r.regs a.regs) (mem : M r.mem a.mem) :
    Related reads replayWrites r.regs a.regs M r a :=
  ⟨RegPair.start _ (ReachFrameAgree left right start el ref cov ctrl ctrl' split changes),mem⟩

end CertiFFI.Card.Interrupt
end
