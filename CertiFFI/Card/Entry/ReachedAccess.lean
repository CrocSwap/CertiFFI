/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.RecordedAgreement

/-! Keep the current byte view when changing an access proof's state anchor.
Removing one instruction from code lookup has no effect on data writes. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry CertiFFI.Card.Walk.Region
open CertiFFI.Card.Rules.Release.Export KitMem SvebM1b
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false

variable {E : Env} {s₀ s : State} {v : StateSnap} {p : BitVec 64} {n : Nat}

theorem ReadOK.atReached {d : BitVec (n * 8)}
    (r : ReadOK s₀ v.V p n d) (h : atSnap s₀ v s) : ReadOK s v.V p n d :=
  ⟨r.bytes,fun j hj => h.1.normal (r.normal j hj),r.low⟩

theorem WriteNormalOK.atReached (w : WriteNormalOK E s₀ p n) (h : atSnap s₀ v s) :
    WriteNormalOK E s p n :=
  ⟨⟨w.access.carry h.1,w.inW⟩,fun j hj => h.1.normal (w.normal j hj)⟩

theorem WriteNormalOK.stopped (w : WriteNormalOK E s p n) (lr : BitVec 64) :
    WriteNormalOK (stopAt E lr) s p n :=
  ⟨⟨w.access,w.inW⟩,w.normal⟩

theorem atState.localAnchor (h : atSnap s₀ v s) : atSnap s v s :=
  ⟨.refl _,h.2⟩

end CertiFFI.Card.Walk.OpStep
end
