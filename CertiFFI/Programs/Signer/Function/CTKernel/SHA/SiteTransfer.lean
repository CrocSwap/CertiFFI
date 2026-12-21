/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.HmacSite

/-! Move the HMAC access facts from the initial stack layout to the
current call snapshot. Only the round table is read from the old view. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac
open CertiFFI.Card Walk.OpStep
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false

variable {E : Env} {s₀ : State} {base ptr : BitVec 64} {ref t : StateSnap} {keys : View}

theorem Site.transfer (h : Site E s₀ base ref ptr keys)
    (sp : t.sp = ref.sp) (same : ∀ i, i < 256 →
      t.V (ptr + BitVec.ofNat 64 i) = ref.V (ptr + BitVec.ofNat 64 i)) :
    Site E s₀ base t ptr keys := by
  have eng := h.engine.transfer sp same
  cases ref
  cases t
  dsimp at sp
  subst_vars
  exact ⟨h.image,h.ret,eng,h.slots,h.write,⟨h.space.pair,h.space.byte⟩,h.digest,
    h.copy,h.pad,h.tail,h.first,h.body,h.innerLast,h.outerFirst,h.outerLast⟩

theorem Access.transfer {dst key msg : BitVec 64} {n : Nat}
    (h : Access E s₀ ref dst key msg n) (sp : t.sp = ref.sp) :
    Access E s₀ t dst key msg n := by
  cases ref
  cases t
  dsimp at sp
  subst_vars
  exact ⟨h.output,h.keySep,h.read,h.msgSep,h.normal,h.low⟩

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac
end
