/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.LinkedBudget
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.InitFront
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.NextFront

/-! The two RFC6979 frames share the same upper stack limit. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
open CertiFFI.Card Walk.OpStep Walk.CalleeFrame Walk.Region
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open SHA
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {E : Env} {c : Inner.Call}

theorem initSlots (p : Inner.Permissions E c) :
    SHA.Init.Front.Slots E c.s₀ (c.sp - 240#64) := by
  have b := p.nested.slice 223 240 (by decide)
  rw [show c.sp - 3808#64 + BitVec.ofNat 64 (16*223) = c.sp - 240#64 by bv_omega] at b
  refine ⟨?_,?_,(b.write 192 8 (by decide)).1,aligned8 b 192 (by decide),b.normal,b.low⟩
  · intro _
    simpa using b.alignBits 0 (by decide)
  · intro j hj
    exact ⟨b.write j 16 (by omega),aligned8 b j (by omega)⟩

theorem nextSlots (p : Inner.Permissions E c) :
    SHA.Next.Slots E c.s₀ (c.sp - 96#64) := by
  have b := p.nested.slice 232 96 (by decide)
  rw [show c.sp - 3808#64 + BitVec.ofNat 64 (16*232) = c.sp - 96#64 by bv_omega] at b
  refine ⟨?_,?_,(b.write 64 8 (by decide)).1,aligned8 b 64 (by decide),b.normal,b.low⟩
  · intro _
    simpa using b.alignBits 0 (by decide)
  · intro j hj
    exact ⟨b.write j 16 (by omega),aligned8 b j (by omega)⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
end
