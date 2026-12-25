/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.BranchExec
public import CertiFFI.Card.Interrupt.Entry.Dispatch
public import CertiFFI.Card.Interrupt.BranchBlind

@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms
open IsaWitness.Forms.Impl.Forms.Branch
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

def branchLimits : Limits :=
  ⟨decoderReads ++ guestFields,[.branchTargetException,.profile,.gcsPush,.gcsPop],[6]⟩

structure BranchInputs (m a : State) (Rel : State → State → Prop)
    (Stop : State → State → State → exception → State → Prop)
    (R : List Loc) (okCall : {α : Type} → State → Call α → Prop) : Prop where
  kit : Kit Rel Stop R replayWrites @okCall
  sub : openReads decoderReads ⊆ R
  ref : CertiFFI.Card.Walk.Unfaulted m.regs
  act : CertiFFI.Card.Walk.Unfaulted a.regs
  brbe : featureAt m.regs .FEAT_BRBE = false
  gcs : featureAt m.regs .FEAT_GCS = false
  calls : BranchCalls Rel m.regs a.regs

namespace BranchInputs
variable {m a : State} {Rel : State → State → Prop}
    {Stop : State → State → State → exception → State → Prop}
    {R : List Loc} {okCall : {α : Type} → State → Call α → Prop}
    (h : BranchInputs m a Rel Stop R @okCall)
include h

open IsaWitness.Forms.Impl.BtiStep (ExecSpec cases)
open CertiFFI.Card.Rules.Release.Export.LineCert (SingleCase)
private theorem via {f : IsaWitness.Std.Form} (d : FormData f)
    (E : ExecSpec d.Fields) (x : d.Fields) {ks : List Nat}
    (data : IsaWitness.Forms.Export.data f = some d) (st : Static branchLimits d)
    (floor : f.seeFloor = none) (pos : 0 < f.seeIndex)
    (eq : d.cases = cases E f.seeIndex ks)
    (apart : Apart d.reads) (blind : Blind (E.prog x)) (free : BtypeFree (E.prog x))
    (body : Kit Rel Stop (openReads (d.reads.filter fun l => decide (l ∉ guestFields))) replayWrites @okCall →
      ReadyAt Rel Stop (openReads (d.reads.filter fun l => decide (l ∉ guestFields))) a.mem
        (Register.SEE.set f.seeIndex a.regs)
        m.mem (Register.SEE.set f.seeIndex m.regs) (E.prog x)) :
    SiteAt Rat Rel Stop R @okCall m a (d.encode x) := by
  refine ⟨f,d,branchLimits,x,data,st,rfl,floor,pos,?_⟩
  intro c hc
  have small := h.kit.restrict (S := openReads (d.reads.filter fun l => decide (l ∉ guestFields)))
    fun l hl => by
      obtain ⟨hl,ne⟩ := mem_openReads.mp hl
      obtain ⟨mem,no⟩ := List.mem_filter.mp hl
      exact h.sub (mem_openReads.mpr
        ⟨(List.mem_append.mp (st.reads l mem)).resolve_right (of_decide_eq_true no),ne⟩)
  suffices sc : SingleCase f.seeIndex ks (E.prog x) (c.prog Rat x) from
    ReadyAt.blind apart (Blind.single sc blind)
      (ReadyAt.single h.kit h.ref h.act sc (.opened free (body small)))
  rw [eq] at hc
  simp only [cases,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

private theorem jump {w : BitVec 32}
    (enc : B.encode (w.extractLsb' 0 26) = w) :
    SiteAt Rat Rel Stop R @okCall m a w := by
  let x : BitVec 26 := w.extractLsb' 0 26
  conv => rhs; rw [← enc]
  refine h.via B.data B.exec x (ks := []) rfl
    (Limits.ofTest (by decide +kernel)) (by decide +kernel) (by decide +kernel) rfl
    (by unfold Apart; decide +kernel) (Blind.jump x) (by btype_program) ?_
  intro small
  exact ReadyAt.jump small h.calls (.see _) (.see _) h.brbe x

private theorem link {w : BitVec 32}
    (enc : BL.encode (w.extractLsb' 0 26) = w) :
    SiteAt Rat Rel Stop R @okCall m a w := by
  let x : BitVec 26 := w.extractLsb' 0 26
  conv => rhs; rw [← enc]
  refine h.via BL.data BL.exec x (ks := []) rfl
    (Limits.ofTest (by decide +kernel)) (by decide +kernel) (by decide +kernel) rfl
    (by unfold Apart; decide +kernel) (Blind.link x) (by btype_program) ?_
  intro small
  exact ReadyAt.link small h.calls (.see _) (.see _) h.brbe h.gcs x

private theorem ret {w : BitVec 32}
    (enc : RET.encode (⟨w.extractLsb' 5 5⟩) = w) :
    SiteAt Rat Rel Stop R @okCall m a w := by
  let x : RET.Fields := ⟨w.extractLsb' 5 5⟩
  conv => rhs; rw [← enc]
  refine h.via RET.data RET.exec x (ks := [4009]) rfl
    (Limits.ofTest (by decide +kernel)) (by decide +kernel) (by decide +kernel) rfl
    (by unfold Apart; decide +kernel) (Blind.ret x) (by btype_program) ?_
  intro small
  exact ReadyAt.ret small h.calls (.see _) (.see _) h.brbe h.gcs x

private theorem compare {w : BitVec 32}
    (enc : CBZ.encode (⟨w.extractLsb' 31 1,w.extractLsb' 5 19,w.extractLsb' 0 5⟩) = w) :
    SiteAt Rat Rel Stop R @okCall m a w := by
  let x : CBZ.Fields := ⟨w.extractLsb' 31 1,w.extractLsb' 5 19,w.extractLsb' 0 5⟩
  conv => rhs; rw [← enc]
  refine h.via CBZ.data CBZ.exec x (ks := []) rfl
    (Limits.ofTest (by decide +kernel)) (by decide +kernel) (by decide +kernel) rfl
    (by unfold Apart; decide +kernel) (Blind.compare x) (by btype_program) ?_
  intro small
  exact ReadyAt.compare small h.calls (.see _) (.see _) h.brbe x

private theorem compareNonzero {w : BitVec 32}
    (enc : CBNZ.encode (⟨w.extractLsb' 31 1,w.extractLsb' 5 19,w.extractLsb' 0 5⟩) = w) :
    SiteAt Rat Rel Stop R @okCall m a w := by
  let x : CBNZ.Fields := ⟨w.extractLsb' 31 1,w.extractLsb' 5 19,w.extractLsb' 0 5⟩
  conv => rhs; rw [← enc]
  refine h.via CBNZ.data CBNZ.exec x (ks := []) rfl
    (Limits.ofTest (by decide +kernel)) (by decide +kernel) (by decide +kernel) rfl
    (by unfold Apart; decide +kernel) (Blind.compareNonzero x) (by btype_program) ?_
  intro small
  exact ReadyAt.compareNonzero small h.calls (.see _) (.see _) h.brbe x

private theorem bitZero {w : BitVec 32}
    (enc : TBZ.encode (⟨w.extractLsb' 31 1,w.extractLsb' 19 5,w.extractLsb' 5 14,w.extractLsb' 0 5⟩) = w) :
    SiteAt Rat Rel Stop R @okCall m a w := by
  let x : TBZ.Fields := ⟨w.extractLsb' 31 1,w.extractLsb' 19 5,w.extractLsb' 5 14,w.extractLsb' 0 5⟩
  conv => rhs; rw [← enc]
  refine h.via TBZ.data TBZ.exec x (ks := []) rfl
    (Limits.ofTest (by decide +kernel)) (by decide +kernel) (by decide +kernel) rfl
    (by unfold Apart; decide +kernel) (Blind.bitTest _ _ _ _ _) (by btype_program) ?_
  intro small
  exact ReadyAt.bitTest small h.calls (.see _) (.see _) h.brbe _ _ _ _ _

private theorem bitNonzero {w : BitVec 32}
    (enc : TBNZ.data.encode (⟨w.extractLsb' 31 1,w.extractLsb' 19 5,w.extractLsb' 5 14,w.extractLsb' 0 5⟩) = w) :
    SiteAt Rat Rel Stop R @okCall m a w := by
  let x : TBNZ.Fields := ⟨w.extractLsb' 31 1,w.extractLsb' 19 5,w.extractLsb' 5 14,w.extractLsb' 0 5⟩
  conv => rhs; rw [← enc]
  refine h.via TBNZ.data TBNZ.exec x (ks := []) rfl
    (Limits.ofTest (by decide +kernel)) (by decide +kernel) (by decide +kernel) rfl
    (by unfold Apart; decide +kernel) (Blind.bitTest _ _ _ _ _) (by btype_program) ?_
  intro small
  exact ReadyAt.bitTest small h.calls (.see _) (.see _) h.brbe _ _ _ _ _

private theorem cond {w : BitVec 32}
    (enc : BCond.encode (⟨w.extractLsb' 5 19,w.extractLsb' 0 4⟩) = w) :
    SiteAt Rat Rel Stop R @okCall m a w := by
  let x : BCond.Fields := ⟨w.extractLsb' 5 19,w.extractLsb' 0 4⟩
  conv => rhs; rw [← enc]
  refine h.via BCond.data BCond.exec x (ks := []) rfl
    (Limits.ofTest (by decide +kernel)) (by decide +kernel) (by decide +kernel) rfl
    (by unfold Apart; decide +kernel) (Blind.cond x) (by btype_program) ?_
  intro small
  exact ReadyAt.cond small h.calls (.see _) (.see _) h.brbe x

theorem site {w : BitVec 32} (row : BranchWord w) : SiteAt Rat Rel Stop R @okCall m a w := by
  cases row with
  | jump enc => exact h.jump enc
  | link enc => exact h.link enc
  | ret enc => exact h.ret enc
  | compare enc => exact h.compare enc
  | compareNonzero enc => exact h.compareNonzero enc
  | bitZero enc => exact h.bitZero enc
  | bitNonzero enc => exact h.bitNonzero enc
  | cond enc => exact h.cond enc

end BranchInputs
end CertiFFI.Card.Interrupt.Entry
end
