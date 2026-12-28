/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TimedLeaf
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Linked

/-! Compose generated straight-line blocks at actual BL and RET sites. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0CallTiming
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame
open CT0Linked
set_option autoImplicit false
set_option maxRecDepth 40000

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

def linked (pc : BitVec 64) (q : StateSnap) : StateSnap :=
  ⟨q.g.setIfInBounds 30 (pc + 4#64),q.sp,none,q.V⟩

def returned (q : StateSnap) : StateSnap := {q with fl := none}

theorem call {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc target : BitVec 64} (c : LinkedCall E pc target) (a : State) (q : StateSnap) :
    Timed 1 E pc target (atSnap a q) (atSnap a (linked pc q)) := by
  intro s hat hs
  obtain ⟨t,run,atT,bp,_⟩ := step_bl_at good det c.site hat
  refine ⟨t,.succ bp.cycle (.zero _),run,atT,hs.1.trans run.walk,?_,?_,trivial,?_⟩
  · rw [bp.gpr,hs.2.1,hat.1]
    apply Vector.ext
    intro i hi
    simp [linked,Vector.setIfInBounds,Array.setIfInBounds]
    rfl
  · rw [bp.sp,hs.2.2.1]; rfl
  intro b hb
  rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, bp.frame b]
  exact hs.2.2.2.2 b hb

theorem ret {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc retPC : BitVec 64} {w : BitVec 32} (a : State) {q : StateSnap}
    (mem : E.code pc 0xd65f03c0#32) (back : E.code retPC w)
    (lr : q.g[30] = retPC) :
    Timed 1 E pc retPC (atSnap a q) (atSnap a (returned q)) :=
  stepRetTimed (s₀ := a) (sp := q.sp) (fl := q.fl) (V := q.V)
    good det ⟨30⟩ mem back (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
    (by have := good.low _ _ back; omega) lr

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0CallTiming
