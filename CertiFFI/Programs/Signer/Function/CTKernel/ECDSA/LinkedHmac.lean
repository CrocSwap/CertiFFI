/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.LinkedBudget
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.LinkedTable

/-! HMAC memory and table obligations for the two caller frame sizes. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
open CertiFFI.Card Walk.OpStep Walk.CalleeFrame Walk.Region
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open SHA
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open SHA.Hmac
variable {E : Env} {c : Inner.Call} {size : Nat} {base : BitVec 64}

def ref (c : Inner.Call) (size : Nat) := c.ref (BitVec.ofNat 64 size)

theorem macBudget (p : Inner.Permissions E c) (sz : size = 96 ∨ size = 240) :
    ByteBudget E c.s₀ (stack (ref c size)) 304 := by
  unfold stack ref Inner.Call.ref
  rcases sz with rfl|rfl
  · have b := p.nested.slice 213 304 (by decide)
    rw [show c.sp - 3808#64 + BitVec.ofNat 64 (16*213) =
      c.sp - 96#64 - 304#64 by bv_omega] at b
    exact b
  · have b := p.nested.slice 204 304 (by decide)
    rw [show c.sp - 3808#64 + BitVec.ofNat 64 (16*204) =
      c.sp - 240#64 - 304#64 by bv_omega] at b
    exact b

theorem subBudget (p : Inner.Permissions E c) (sz : size = 96 ∨ size = 240) :
    ByteBudget E c.s₀ (stack (ref c size) - 304#64) 304 := by
  unfold stack ref Inner.Call.ref
  rcases sz with rfl|rfl
  · have b := p.nested.slice 194 304 (by decide)
    rw [show c.sp - 3808#64 + BitVec.ofNat 64 (16*194) =
      c.sp - 96#64 - 304#64 - 304#64 by bv_omega] at b
    exact b
  · have b := p.nested.slice 185 304 (by decide)
    rw [show c.sp - 3808#64 + BitVec.ofNat 64 (16*185) =
      c.sp - 240#64 - 304#64 - 304#64 by bv_omega] at b
    exact b

theorem beyondMac {q : BitVec 64} (far : c.outside q) (sz : size = 96 ∨ size = 240) :
    Beyond (ref c size) q := by
  unfold Inner.Call.outside at far
  unfold Beyond stack ref Inner.Call.ref
  dsimp only [Inner.Call.sp]
  rcases sz with rfl|rfl <;>
    simp only [BitVec.toNat_sub,BitVec.toNat_ofNat] at far ⊢ <;> omega

theorem engine (im : Compression.Image E base)
    (p : Inner.Permissions E c) (keysAt : TableAt c base) (sz : size = 96 ∨ size = 240) :
    Hmac.Engine E c.s₀ base (ref c size) (tablePtr base) constants := by
  have h := macBudget p sz
  have b := subBudget p sz
  have read := readAt h 8 32 (by decide)
  refine ⟨im,expansion b,saves b,read.normal,read.low,?_,?_,Compression.constants_table,keysAt.read,
    fun i hi => beyondMac (keysAt.sep i hi) sz,Compression.relocated base⟩
  · intro i hi
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact aligned4 h _ (by omega)
  · intro i hi
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact (h.write _ 8 (by omega)).1

theorem macSite (im : Hmac.Image E base) (comp : Compression.Image E base)
    (ret : E.code (Gen.CtHmacSha256Blocks.pcAt base 207) (Gen.CtHmacSha256.words 207))
    (calls : Hmac.CallAt E base 45 ∧ Hmac.CallAt E base 52 ∧ Hmac.CallAt E base 81 ∧
      Hmac.CallAt E base 120 ∧ Hmac.CallAt E base 157 ∧ Hmac.CallAt E base 183)
    (p : Inner.Permissions E c) (keysAt : TableAt c base) (sz : size = 96 ∨ size = 240) :
    Hmac.Site E c.s₀ base (ref c size) (tablePtr base) constants := by
  have h := macBudget p sz
  obtain ⟨a,b,_,d,e,f⟩ := calls
  refine ⟨im,ret,engine comp p keysAt sz,macSaves h,?_,pad h,digest h,?_,?_,?_,a,b,d,e,f⟩
  · intro i hi
    exact ⟨h.write i 16 (by omega),aligned8 h i (by omega)⟩
  · exact copyAt h 40 136 32 (by decide) (by decide) (by decide)
  · exact (readAt h 72 64 (by decide)).normal
  · exact (readAt h 136 64 (by decide)).normal

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
end
