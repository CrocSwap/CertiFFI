/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Mask
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtHmacSha256Region
public import CertiFFI.Card.Walk.Snapshot

/-! Instantiation of the generated HMAC key-mask loops. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open Gen.CtHmacSha256Blocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {E : Env} {base : BitVec 64}

structure Image (E : Env) (base : BitVec 64) : Prop where
  good : E.Safe
  det : CodeDet E.code
  code : CodeAt E base
  low : ∀ i, i < Gen.CtHmacSha256.count → (pcAt base i).toNat < 2 ^ 55

theorem Image.target (im : Image E base) (j : Nat) (hj : j < Gen.CtHmacSha256.count)
    {i : Nat} {imm : BitVec 19}
    (off : Walk.Table.destination (BitVec.ofNat 64 (4 * i)) imm =
      BitVec.ofNat 64 (4 * j)) :
    (Walk.Table.destination (pcAt base i) imm).toNat < 2 ^ 55 := by
  unfold pcAt
  rw [bcond_taken_eq _ _ _ _ _ off]
  exact im.low j hj

namespace Mask

structure Progress (outer : Bool) (init : StateSnap) (key : Bytes 32)
    (k : Nat) (t : StateSnap) : Prop where
  cursor : Copy.Cursor (source outer init.g) init.g[8] key (mask outer) k t.V
    (source outer t.g) t.g[8] t.g[9]
  constant : lowByte (low t.g[10]) = (mask outer).toBitVec
  stack : t.sp = init.sp
  saved : ∀ r : Fin 31, 13 ≤ r.val → (outer = true → r.val ≠ 20) → t.g[r.val] = init.g[r.val]
  memory : ∀ q : BitVec 64, (∀ i : Fin 32, q ≠ init.g[8] + BitVec.ofNat 64 i.val) →
    t.V q = init.V q

section
variable {outer : Bool} {init : StateSnap} {key : Bytes 32} {s₀ : State}

theorem start (buf : Buffer init.V (source outer init.g) key)
    (m : lowByte (low init.g[10]) = (mask outer).toBitVec)
    (n : (init.g[9].setWidth 32).toNat = 32) :
    Progress outer init key 0 init :=
  ⟨Copy.Cursor.beginLoop buf _ _ n, m, rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem update (base : BitVec 64) (g : Vector (BitVec 64) 31)
    (sp : BitVec 64) (fl : Option (BitVec 4)) (V : Walk.Bytes) (i : Fin 32)
    (a : Copy.Access E s₀ (source outer init.g) init.g[8] 32)
    (h : Progress outer init key i.val ⟨g,sp,fl,V⟩) :
    let d := (byte key i).toBitVec
    Ready outer base g sp fl V d E s₀ ∧
      Progress outer init key (i.val+1) (out outer base g sp fl V d) ∧
      condHolds 1#4 (flags outer base g sp fl V d) = (31 - i.val != 0) := by
  obtain ⟨cur,m,flag⟩ := advance outer base g sp fl V i h.cursor a h.constant
  refine ⟨access outer base g sp fl V i h.cursor a, ⟨cur, m, ?_, ?_, ?_⟩, flag⟩
  · cases outer <;> exact h.stack
  · intro r lo stable
    exact (untouched _ _ _ _ _ _ _ r lo stable).trans (h.saved r lo stable)
  · intro q outside
    have tgt : g[8] = init.g[8] + BitVec.ofNat 64 i.val := h.cursor.target
    exact (frame _ _ _ _ _ _ _ q (by rw [tgt]; exact outside i)).trans (h.memory q outside)

end

variable {init : StateSnap} {s₀ : State}

theorem innerLoop (im : Image E base)
    (a : Copy.Access E s₀ (source false init.g) init.g[8] 32) (kBytes : Bytes 32) :
    Contract E (pcAt base 16) (pcAt base 21)
      (holds s₀ (Progress false init kBytes 0)) (holds s₀ (Progress false init kBytes 32)) := by
  refine Gen.CtHmacSha256Region.loop0_dowhile E base 31
    (fun k => holds s₀ (Progress false init kBytes (31 - k))) _ ?_ ?_
  · intro k hk
    apply fromHolds
    rintro ⟨g,sp,fl,V⟩ h
    let i : Fin 32 := ⟨31 - (k+1), by omega⟩
    obtain ⟨ok,post,flag⟩ := update base g sp fl V i a h
    rw [show 31 - k = i.val+1 by dsimp [i]; omega]
    refine establish (block1_taken E im.good im.det s₀ base g sp fl V (byte kBytes i).toBitVec im.code
      ok (im.target 16 (by decide) (by decide +kernel)) ?_) post
    exact flag.trans (by simp [i]; omega)
  · apply fromHolds
    rintro ⟨g,sp,fl,V⟩ h
    let i : Fin 32 := ⟨31, by decide⟩
    obtain ⟨ok,post,flag⟩ := update base g sp fl V i a h
    exact establish (block1_fall E im.good im.det s₀ base g sp fl V (byte kBytes i).toBitVec im.code
      ok (im.target 16 (by decide) (by decide +kernel)) flag) post

theorem outerLoop (im : Image E base)
    (a : Copy.Access E s₀ (source true init.g) init.g[8] 32) (kBytes : Bytes 32) :
    Contract E (pcAt base 140) (pcAt base 145)
      (holds s₀ (Progress true init kBytes 0)) (holds s₀ (Progress true init kBytes 32)) := by
  refine Gen.CtHmacSha256Region.loop3_dowhile E base 31
    (fun k => holds s₀ (Progress true init kBytes (31 - k))) _ ?_ ?_
  · intro k hk
    apply fromHolds
    rintro ⟨g,sp,fl,V⟩ h
    let i : Fin 32 := ⟨31 - (k+1), by omega⟩
    obtain ⟨ok,post,flag⟩ := update base g sp fl V i a h
    rw [show 31 - k = i.val+1 by dsimp [i]; omega]
    refine establish (block18_taken E im.good im.det s₀ base g sp fl V (byte kBytes i).toBitVec im.code
      ok (im.target 140 (by decide) (by decide +kernel)) ?_) post
    exact flag.trans (by simp [i]; omega)
  · apply fromHolds
    rintro ⟨g,sp,fl,V⟩ h
    let i : Fin 32 := ⟨31, by decide⟩
    obtain ⟨ok,post,flag⟩ := update base g sp fl V i a h
    exact establish (block18_fall E im.good im.det s₀ base g sp fl V (byte kBytes i).toBitVec im.code
      ok (im.target 140 (by decide) (by decide +kernel)) flag) post

end Mask
end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac
end
