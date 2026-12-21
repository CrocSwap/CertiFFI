/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.LinkedSites
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.LinkedRFC
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.LinkedSlots

/-! Assemble the static premises for the signing loop and prefix from
the mapped symbols, round table and incoming stack and buffer access. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
open CertiFFI.Card Walk.OpStep Walk.CalleeFrame Walk.Region
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open SHA
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {E : Env} {c : Inner.Call} {root : BitVec 64}

theorem flagAccess (p : Inner.Permissions E c) :
    WriteOK E c.s₀ (c.drbg + 64#64) 4 ∧ Mem.Store.isAligned (c.drbg + 64#64) 4 = true := by
  rw [show c.drbg + 64#64 = c.sp + 204#64 by unfold Inner.Call.drbg; bv_omega]
  exact ⟨(p.locals.write 204 4 (by decide)).1,aligned4 p.locals 204 (by decide)⟩

theorem Image.atInit (t : Image E root) (a : Inner.Start E c) (p : Inner.Permissions E c)
    (k : TableAt c (root + shaUnit)) :
    Inner.Key.InitSite E (root + innerUnit) c (table (root + shaUnit)) := by
  obtain ⟨one,two,three,four⟩ := t.initCalls
  refine ⟨t.init,t.rfc6979Init 86 (by decide),t.toInit,k.sep,
    macSite t.mac t.compress (t.hmacSha256 207 (by decide)) t.macCalls p k
      (size := 240) (Or.inr rfl),initUpdate p,generate p (size := 240) (Or.inr rfl),
    one,two,three,four,initSlots p,?_,?_,?_,(flagAccess p).1,(flagAccess p).2,?_,?_⟩
  · rw [show c.sp - 240#64 + 47#64 + 33#64 = window c 3648 by unfold window; bv_omega]
    exact externalCopy p _ 3648 p.key a.keySep (by decide)
  · intro h
    rw [show c.sp - 240#64 + 47#64 + 97#64 = window c 3712 by unfold window; bv_omega]
    exact externalCopy p _ 3712 (p.data h) (a.dataSep h) (by decide)
  · intro i hi
    unfold Inner.Call.drbg
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact (p.locals.write (140 + i) 1 (by omega)).1
  · rw [← vPtr,show c.sp - 240#64 + 47#64 = window c 3615 by unfold window; bv_omega]
    exact copyAt p.stack 3948 3615 32 (by decide) (by decide) (by decide)
  · rw [show c.sp - 240#64 + 79#64 = window c 3647 by unfold window; bv_omega]
    exact (p.stack.write 3647 1 (by decide)).1

theorem Image.atNext (t : Image E root) (p : Inner.Permissions E c)
    (k : TableAt c (root + shaUnit)) :
    Inner.NextSite E (root + innerUnit) c (table (root + shaUnit)) := by
  obtain ⟨one,two,three⟩ := t.nextCalls
  refine ⟨t.next,t.rfc6979Next 44 (by decide),t.toNext,k.sep,
    macSite t.mac t.compress (t.hmacSha256 207 (by decide)) t.macCalls p k
      (size := 96) (Or.inl rfl),nextUpdate p,generate p (size := 96) (Or.inl rfl),
    one,two,three,nextSlots p,(flagAccess p).2,?_,?_,?_,(flagAccess p).1⟩
  · rw [← vPtr,show c.sp - 96#64 + 15#64 = window c 3727 by unfold window; bv_omega]
    exact copyAt p.stack 3948 3727 32 (by decide) (by decide) (by decide)
  · rw [show c.sp - 96#64 + 47#64 = window c 3759 by unfold window; bv_omega]
    exact (p.stack.write 3759 1 (by decide)).1
  · exact copyAt p.locals 140 72 32 (by decide) (by decide) (by decide)

theorem Image.program (t : Image E root) (a : Inner.Start E c) (p : Inner.Permissions E c)
    (k : TableAt c (root + shaUnit)) :
    Inner.Program E (root + innerUnit) (root + scalarUnit) c (table (root + shaUnit)) :=
  ⟨t.inner,t.decode,t.zero,t.atInit a p k,t.leaves,t.atNext p k,t.links,
    t.ecdsaSignInner 128 (by decide)⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
end
