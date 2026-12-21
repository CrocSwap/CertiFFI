/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Permissions
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.HmacSite

/-! Split the combined HMAC and compression workspace into the two
304-byte frames, including unaligned byte copies and paired writes. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
open CertiFFI.Card Walk.OpStep Walk.CalleeFrame Walk.Region
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open SHA
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {E : Env} {s : State} {p : BitVec 64} {size : Nat}

theorem aligned4 (h : ByteBudget E s p size) (i : Nat) (div : i % 4 = 0) :
    Mem.Store.isAligned (p + BitVec.ofNat 64 i) 4 = true := by
  have a := h.alignBot
  unfold Mem.Store.isAligned at a ⊢
  simp only [beq_iff_eq] at a ⊢
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem aligned8 (h : ByteBudget E s p size) (i : Nat) (div : i % 8 = 0) :
    Mem.Store.isAligned (p + BitVec.ofNat 64 i) 8 = true := by
  simpa only [show 8 * (i / 8) = i by omega] using h.align8_at (i/8)

theorem readAt (h : ByteBudget E s p size) (i n : Nat) (fit : i+n ≤ size) :
    Inner.Readable s (p + BitVec.ofNat 64 i) n := by
  constructor
  · intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact h.normal _ (by omega)
  · have := h.low
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega

theorem copyAt (h : ByteBudget E s p size) (i j n : Nat)
    (src : i+n ≤ size) (dst : j+n ≤ size) (apart : i+n ≤ j ∨ j+n ≤ i) :
    Copy.Access E s (p + BitVec.ofNat 64 i) (p + BitVec.ofNat 64 j) n := by
  have rd := readAt h i n src
  refine ⟨rd.low,rd.normal,?_,?_⟩
  · intro k hk
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact (h.write _ 1 (by omega)).1
  · intro a b _
    rw [BitVec.add_assoc,← BitVec.ofNat_add,BitVec.add_assoc,← BitVec.ofNat_add]
    have := h.low
    intro eq
    have same := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at same
    omega

theorem expansion (h : ByteBudget E s p 304) : Expansion.Slots E s p := by
  have := h.low
  exact ⟨fun i hi => h.normal i (by omega),by omega,
    fun i _ => aligned4 h _ (by omega),fun i hi => (h.write _ 4 (by omega)).1⟩

theorem saves (h : ByteBudget E s p 304) : Frame.Slots E s p := by
  refine ⟨?_,fun i hi => (h.write _ 16 (by omega)).1,
    fun i _ => aligned8 h _ (by omega),fun j _ hj => h.normal j hj,h.low⟩
  intro _
  simpa using h.alignBits 0 (by decide)

theorem macSaves (h : ByteBudget E s p 304) : Hmac.Front.Slots E s p := by
  refine ⟨?_,fun i hi => (h.write _ 16 (by omega)).1,
    fun i _ => aligned8 h _ (by omega),fun j _ hj => h.normal j hj,h.low⟩
  intro _
  simpa using h.alignBits 0 (by decide)

theorem digest (h : ByteBudget E s p 304) : Hmac.Serialize.Space E s p :=
  ⟨fun i hi => ⟨h.write _ 8 (by omega),aligned4 h _ (by omega)⟩⟩

theorem pad {v : StateSnap} (h : ByteBudget E s (Hmac.stack v) 304) :
    Hmac.Padding.Space E s v := by
  constructor
  · intro i hi
    unfold Hmac.Padding.addr
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact ⟨h.write _ 16 (by omega),aligned8 h _ (by omega)⟩
  · intro i hi
    unfold Hmac.Padding.addr
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact (h.write _ 1 (by omega)).1

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
end
