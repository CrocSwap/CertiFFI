/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Snapshot
public import CertiFFI.Card.Walk.CalleeFrame

/-! Composition at a relocated BL and a return through the link register.
The callee may establish any snapshot predicate that restores x30 and
does not depend on flags at the return site. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.OpStep
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open Region
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

variable {E : Env} {s₀ : State} {pc entry finish next : BitVec 64}
  {P : StateSnap → Prop} {t : StateSnap}

def linked (pc : BitVec 64) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds 30 (pc + 4#64), t.sp, none, t.V⟩

structure Link (E : Env) (pc entry : BitVec 64) (imm : BitVec 26) : Prop where
  code : E.code pc (Branch.BL.encode imm)
  continues : Continues (Branch.BL.encode imm)
  safe : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (Branch.BL.encode imm) = true
  form : classifyForm (Branch.BL.encode imm) = some Branch.BL.form
  dest : Table.destination pc imm = entry

theorem call {imm : BitVec 26} {w : BitVec 32}
    (good : E.Safe) (det : CodeDet E.code) (site : Link E pc entry imm)
    (target : E.code entry w) (low : entry.toNat < 2 ^ 55)
    (body : Contract E entry (pc + 4#64) (atSnap s₀ (linked pc t)) (holds s₀ P)) :
    Contract E pc (pc + 4#64) (atSnap s₀ t) (holds s₀ P) := by
  have bl : CalleeFrame.BlSite E pc entry (Branch.BL.encode imm) imm :=
    ⟨site.code,⟨w,target⟩,site.continues,site.form,rfl,site.safe,low,site.dest⟩
  refine CalleeFrame.compose_bl_call good det bl ?_ body (fun _ p => p)
  intro u v atPC h bp walk _
  refine ⟨h.1.trans walk,?_,?_,trivial,?_⟩
  · rw [bp.gpr,h.2.1,atPC]
    apply Vector.ext
    intro i hi
    simp [linked,Vector.setIfInBounds,Array.setIfInBounds]
    <;> rfl
  · exact bp.sp.trans h.2.2.1
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset,bp.frame q]
    exact h.2.2.2.2 q hq

theorem returnThroughLR {w : BitVec 32}
    (good : E.Safe) (det : CodeDet E.code)
    (ret : E.code finish (Branch.RET.encode ⟨30#5⟩))
    (resume : E.code next w) (low : next.toNat < 2 ^ 55)
    (lr : ∀ u, P u → u.g[30] = next)
    (forget : ∀ u, P u → P {u with fl := none}) :
    Contract E finish next (holds s₀ P) (holds s₀ P) := by
  have site : CalleeFrame.RetSite E finish next :=
    ⟨ret,⟨w,resume⟩,low⟩
  refine CalleeFrame.compose_ret good det (Contract.refl E finish (holds s₀ P)) site ?_ ?_
  · rintro s ⟨u,post,h⟩
    rw [h.2.1]
    exact lr u post
  · rintro s v ⟨u,post,h⟩ rp walk
    refine ⟨_,forget u post,h.1.trans walk,rp.gpr.trans h.2.1,rp.sp.trans h.2.2.1,trivial,?_⟩
    intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset,rp.frame q]
    exact h.2.2.2.2 q hq

end CertiFFI.Card.Walk.OpStep
end
