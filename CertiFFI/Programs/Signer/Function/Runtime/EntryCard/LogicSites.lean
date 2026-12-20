/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Site
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.DecodeLimits
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Mem3

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
open CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl.Forms.LogicalShift
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

variable {real : Type} [Sail.SailReal real] {Rel : State → State → Prop}
  {Stop : State → State → State → exception → State → Prop}
  {R : List Loc} {okCall : {α : Type} → State → Call α → Prop} {r : State}

theorem orrSite (kit : Kit Rel Stop R replayWrites @okCall)
    (sub : logicLimits.reads ⊆ R) (bt : r.regs.PSTATE.BTYPE = 0#2)
    (x : Orr.Fields) :
    Site real Rel Stop R @okCall r (Orr.data.encode x) := by
  have st : Static logicLimits Orr.data := Limits.ofTest (by decide +kernel)
  refine ⟨_,Orr.data,logicLimits,x,rfl,st,sub,rfl,by decide +kernel,by decide +kernel,?_⟩
  intro c hc
  apply Ready.atCases (kit.restrict fun l hl => sub (st.reads l hl)) bt _ hc (x := x)
  change Ready _ _ _ _ _ _ (execProg _ _ _ _)
  unfold execProg
  split
  · exact Ready.fault
  · apply Ready.bumpsOf
    apply Ready.update
    simp only [footprint,Bool.false_eq_true,↓reduceIte,List.nil_append,
      IsaWitness.Forms.Impl.GprResult.footprint]
    split
    · simp only [List.mem_singleton,forall_eq]
      exact (by decide +kernel : ∀ i : Fin 31, Loc.gpr i ∈ replayWrites) _
    · simp

theorem orrThree (kit : Kit Rel Stop R replayWrites @okCall)
    (sub : logicLimits.reads ⊆ R) (bt : r.regs.PSTATE.BTYPE = 0#2) :
    Site real Rel Stop R @okCall r (word 3) := by
  rw [← enc_3]
  exact orrSite kit sub bt x3

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
