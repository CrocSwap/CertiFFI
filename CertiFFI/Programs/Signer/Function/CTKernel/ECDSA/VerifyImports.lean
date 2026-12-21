/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyTests
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.ReadScalar

/-! Five scalar imports with paired writes in the verifier frame. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaVerifyKeyBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
open SHA.Next (moveX)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open CertiFFI.Math.Limbs4 Scalar.Math Walk.CalleeFrame

abbrev Octets := Vector (BitVec 8) 32

def part {n : Nat} (b : Bytes n) (k : Nat) (fit : k+32 ≤ n) : Octets :=
  Vector.ofFn fun i => (byte b ⟨k + i.val,by omega⟩).toBitVec

theorem source {s : State} {v : Walk.Bytes} {p : BitVec 64} {n : Nat} {b : Bytes n}
    (rd : Readable s p n) (buf : SHA.Buffer v p b) (k : Nat) (fit : k+32 ≤ n) :
    ScalarBuffer s v (p + BitVec.ofNat 64 k) (part b k fit) := by
  constructor
  · intro i hi
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    simpa [part] using buf ⟨k + i,by omega⟩
  · intro i hi
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact rd.normal _ (by omega)
  · have := rd.low
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega

structure Imports (E : Env) (base sc : BitVec 64) : Prop where
  code : Gen.CtScFromBytesBlocks.CodeAt E sc
  link : ∀ i : Nat, i = 10 ∨ i = 19 ∨ i = 28 ∨ i = 41 ∨ i = 78 →
    ∃ w imm, BlSite E (pcAt base i) (Gen.CtScFromBytesBlocks.pcAt sc 0) w imm

structure Imported (t : StateSnap) (p : BitVec 64) (bs : Octets) (u : StateSnap) : Prop
    extends Restored t u where
  mem : u.V = put t.V p (scFromBytes bs).1
  value : u.g[0] = (scFromBytes bs).2

variable {E : Env} {s : State} {base sc : BitVec 64} {t : StateSnap}

theorem importAt (im : Code E base) (sites : Imports E base sc)
    (i : Nat) (site : i = 10 ∨ i = 19 ∨ i = 28 ∨ i = 41 ∨ i = 78)
    (stack : ByteBudget E s t.sp 496) (k : Nat) (fit : 8*k+32 ≤ 496)
    (dst : t.g[0] = t.sp + BitVec.ofNat 64 (8*k))
    (bs : Octets) (src : ScalarBuffer s t.V t.g[1] bs) :
    ∃ u : StateSnap, Contract E (pcAt base i) (pcAt base (i+1)) (atSnap s t) (atSnap s u) ∧
      Imported t (t.sp + BitVec.ofNat 64 (8*k)) bs u := by
  have small : i+1 < Gen.CtEcdsaVerifyKey.count := by unfold Gen.CtEcdsaVerifyKey.count; omega
  have ret : RetSite E (Gen.CtScFromBytesBlocks.pcAt sc 40) (pcAt base (i+1)) :=
    ⟨sites.code 40 (by decide),im.code.2 _ small,im.low _ small⟩
  rw [nextPC] at ret ⊢
  have off : t.sp + BitVec.ofNat 64 (8*k) + 16#64 = t.sp + BitVec.ofNat 64 (8*(k+2)) := by
    rw [BitVec.add_assoc,show 8*(k+2) = 8*k+16 by omega,BitVec.ofNat_add]
  obtain ⟨u,call,ov,sp,mem,regs⟩ := importScalar im.good im.det t bs sites.code
    (sites.link i site) ret dst rfl src (stack.write _ _ (by omega)) (stack.align8_at k)
    (by rw [off]; exact stack.write _ _ (by omega)) (by rw [off]; exact stack.align8_at (k+2))
  exact ⟨u,call,⟨⟨sp,fun j lo hi => regs j.val hi lo⟩,mem,ov⟩⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
end
