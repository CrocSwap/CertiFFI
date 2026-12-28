/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.CalleeFrame

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.Scalar
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-- Specialize the shared call rule to the register and byte snapshots of generated blocks. -/
theorem callSnap {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc target next : BitVec 64} {w : BitVec 32} {imm : BitVec 26}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {post : State → Prop}
    (site : CalleeFrame.BlSite E pc target w imm) (hn : pc + 4#64 = next)
    (callee : Contract E target next
      (atState s₀ (g.setIfInBounds 30 (pc + 4#64)) sp none V) post) :
    Contract E pc next (atState s₀ g sp fl V) post := by
  subst next
  refine CalleeFrame.compose_bl_call good det site ?_ callee (fun _ h => h)
  intro u v hp h bp hw _
  refine ⟨h.1.trans hw, ?_, ?_, trivial, ?_⟩
  · rw [bp.gpr, h.2.1, hp]; apply Vector.ext; intro i hi
    simp [Vector.setIfInBounds, Array.setIfInBounds]; rfl
  · rw [bp.sp, h.2.2.1]
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, bp.frame q]
    exact h.2.2.2.2 q hq

theorem retSnap {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {entry pc lr : BitVec 64} {pre : State → Prop}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (body : Contract E entry pc pre (atState s₀ g sp fl V))
    (site : CalleeFrame.RetSite E pc lr) (hlr : g[30] = lr) :
    Contract E entry lr pre (atState s₀ g sp none V) := by
  refine CalleeFrame.compose_ret good det body site (fun s h => by rw [h.2.1, hlr]) ?_
  intro s t h rp hw
  refine ⟨h.1.trans hw, ?_, ?_, trivial, ?_⟩
  · rw [rp.gpr, h.2.1]
  · rw [rp.sp, h.2.2.1]
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, rp.frame q]
    exact h.2.2.2.2 q hq
end CertiFFI.Programs.Signer.Function.CTKernel.Scalar
end
