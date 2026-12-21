/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Snapshot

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

variable {E : Env} {s₀ : State} {pc entry finish next : BitVec 64}
  {P : StateSnap → Prop} {t : StateSnap}

def linked (pc : BitVec 64) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds 30 (pc + 4#64), t.sp, none, t.V⟩

structure Link (E : Env) (pc entry : BitVec 64) (imm : BitVec 26) : Prop where
  code : E.code pc (Branch.BL.encode imm)
  continues : Continues (Branch.BL.encode imm)
  safe : CardNoRetry.NonRaiserWord (Branch.BL.encode imm) = true
  form : classifyForm (Branch.BL.encode imm) = some Branch.BL.form
  dest : Table.destination pc imm = entry

theorem call {imm : BitVec 26} {w : BitVec 32}
    (good : E.Safe) (det : CodeDet E.code) (site : Link E pc entry imm)
    (target : E.code entry w) (low : entry.toNat < 2 ^ 55)
    (body : Contract E entry (pc + 4#64) (atSnap s₀ (linked pc t)) (holds s₀ P)) :
    Contract E pc (pc + 4#64) (atSnap s₀ t) (holds s₀ P) :=
  stepBlCall good det imm site.code target site.continues site.safe site.form rfl
    (by rw [site.dest]; exact low) site.dest body

theorem returnThroughLR {w : BitVec 32}
    (good : E.Safe) (det : CodeDet E.code)
    (ret : E.code finish (Branch.RET.encode ⟨30#5⟩))
    (resume : E.code next w) (low : next.toNat < 2 ^ 55)
    (lr : ∀ u, P u → u.g[30] = next)
    (forget : ∀ u, P u → P {u with fl := none}) :
    Contract E finish next (holds s₀ P) (holds s₀ P) := by
  apply fromHolds
  intro u post
  exact establish (stepRet good det ⟨30#5⟩ ret resume (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl rfl (by decide +kernel) low (lr u post)) (forget u post)

end CertiFFI.Card.Walk.OpStep
end
