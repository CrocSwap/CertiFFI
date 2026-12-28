/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.ReturnSite

/-! Isolate two independent call failures. The BL displacement is fixed
by the instruction at the same plan slot. At RET X30, changing only LR
changes the next PC even with an otherwise valid snapshot. -/
open IsaWitness.Release.Export.Walk.CalleeFrame (retX30Fields)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Return
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame OSWitness.Machine IsaWitness.Std
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {pc target other : VA}

theorem CallRow.unique (h : CallRow plan E pc target)
    (alt : CallRow plan E pc other) : target = other := by
  obtain ⟨_,imm,_,site,row⟩ := h
  obtain ⟨_,imm',_,site',row'⟩ := alt
  have op : Listing.Op.bl imm = .bl imm' :=
    congrArg Prod.fst (Option.some.inj (row.symm.trans row'))
  cases op
  exact site.tgt.symm.trans site'.tgt

/-- Project the live return destination. No stack, frame or permission
property can be the cause of a failed equality here. -/
theorem resume_iff {s₀ z dst : State} {out : StateSnap}
    (snap : atSnap s₀ out z) (ret : RetPost z dst retX30Fields) :
    dst.regs._PC = pc + 4#64 ↔ out.g[30] = pc + 4#64 := by
  rw [ret.pc,snap.2.1]

def shiftLR (out : StateSnap) : StateSnap :=
  { out with g := out.g.set 30 (out.g[30] + 4#64) (by decide) }

/-- Apply to a checked call row. The control must be accepted before
either mutation counts. Both mutations keep the original BL word. -/
structure Mutations (plan : AccessPlan) (E : Env) (pc target : VA) : Prop where
  control : CallRow plan E pc target
  wrongTarget : ¬ CallRow plan E pc (target + 4#64)
  wrongLR : ∀ out : StateSnap, out.g[30] = pc + 4#64 →
    (shiftLR out).g[30] ≠ pc + 4#64

theorem CallRow.mutations (h : CallRow plan E pc target) : Mutations plan E pc target := by
  refine ⟨h,fun alt => ?_,?_⟩
  · have := h.unique alt
    bv_omega
  · intro out correct
    simp only [shiftLR,Vector.getElem_set_self,correct]
    bv_omega

theorem Mutations.missesResume (h : Mutations plan E pc target)
    {out : StateSnap} (correct : out.g[30] = pc + 4#64)
    {s₀ z dst : State} (snap : atSnap s₀ (shiftLR out) z)
    (ret : RetPost z dst retX30Fields) : dst.regs._PC ≠ pc + 4#64 :=
  fun eq => h.wrongLR out correct ((resume_iff snap ret).mp eq)

end CertiFFI.Card.Entry.CallSafety.Return
end
