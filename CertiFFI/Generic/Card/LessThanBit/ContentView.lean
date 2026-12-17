/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CertiFFI.Generic.Card.LessThanBitJoin

/-!
# CertiFFI.Generic.Card.LessThanBit.ContentView

Doug D2376/D2382, piece P1: the card's code and data bytes stated over the OS contract's CONTENT
view (`AddrSpaceSpec.content k u va = u.mem va <|> stored k va`: the process's byte, resident or
not), not over the hardware EL0 view. Kernel migration, compaction, reclaim, KSM, THP and NUMA are
`setResidency` steps that keep `content`, so this invariant is migration-invariant BY CONSTRUCTION:
`xc_of_viewKept` needs no residency hypothesis. Where a byte is resident, content is the hardware
byte (`read_of_content`), so the old hardware-view `CodeImage`/`DataImage` follow from `XC` plus
residency (`image_of_xc`), and `x_of_viewKept` factors through `XC`
(`x_of_viewKept_via_xc`).
-/

@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Generic.Card.LessThanBit
open IsaWitness.Std IsaWitness.Std.UserView OSWitness.Machine OSWitness.Contract OSWitness.Standard
open IsaWitness.Std.Translate (el0ReadByte? el0FetchPA?)

section ContentView
variable (O : OSContract)

/-- Code bytes of word `j` in the content view. -/
def CodeWordC (k : O.K) (u : UserSide) (pc : BitVec 64) (b0 b1 b2 b3 : BitVec 8) : Prop :=
  O.space.content k u pc = some b0 ∧ O.space.content k u (pc + 1) = some b1 ∧
    O.space.content k u (pc + 2) = some b2 ∧ O.space.content k u (pc + 3) = some b3

/-- **XC, code half**: the card's 35 code words in the content view. -/
def CodeC (base : BitVec 64) (k : O.K) (u : UserSide) : Prop :=
  ∀ j, j < 35 → CodeWordC O k u (base + BitVec.ofNat 64 (4 * j)) (cb j 0) (cb j 1) (cb j 2) (cb j 3)

/-- **XC, data half**: the two limb objects in the content view. -/
def DataC (pa pb a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (k : O.K) (u : UserSide) : Prop :=
  ∀ i, i < 32 →
    O.space.content k u (pa + 8 + BitVec.ofNat 64 i) = some (limbByte a0 a1 a2 a3 i) ∧
    O.space.content k u (pb + 8 + BitVec.ofNat 64 i) = some (limbByte b0 b1 b2 b3 i)

/-- A resident byte is the content byte. -/
theorem content_of_mem {k : O.K} {u : UserSide} {va : VA} {b : BitVec 8} (h : u.mem va = some b) :
    O.space.content k u va = some b := by
  simp [AddrSpaceSpec.content, h]

/-- Where resident, the hardware byte is the content byte. -/
theorem read_of_content {k : O.K} {u : UserSide} {va : VA} {b : BitVec 8}
    (h : O.space.content k u va = some b) (hres : (u.mem va).isSome) : u.mem va = some b := by
  unfold AddrSpaceSpec.content at h
  cases h' : u.mem va with
  | none => rw [h'] at hres; cases hres
  | some b' => rw [h'] at h; simpa using h

/-- The code VAs are in `Fc`. -/
theorem inFc_code {base pa pb : BitVec 64} {j : Nat} (hj : j < 35) {i : Nat} (hi : i < 4) :
    InFc base pa pb (base + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 i) :=
  .inl ⟨4 * j + i, by omega, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩

/-- **Migration invariance.** `XC` is kept by any view-keeping env segment on `F ⊇ Fc`, with NO
residency hypothesis at either end. -/
theorem xc_of_viewKept {F : VA → Prop} {k k' : O.K} {u u' : UserSide}
    {base pa pb a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64}
    (hFc : ∀ va, InFc base pa pb va → F va) (hv : ViewKept O F k u k' u')
    (hC : CodeC O base k u) (hD : DataC O pa pb a0 a1 a2 a3 b0 b1 b2 b3 k u) :
    CodeC O base k' u' ∧ DataC O pa pb a0 a1 a2 a3 b0 b1 b2 b3 k' u' := by
  have hk : ∀ va, InFc base pa pb va → O.space.content k' u' va = O.space.content k u va :=
    fun va h => hv.2.2 va (hFc va h)
  refine ⟨fun j hj => ?_, fun i hi => ?_⟩
  · obtain ⟨c0, c1, c2, c3⟩ := hC j hj
    have e0 := hk _ (inFc_code (base := base) (pa := pa) (pb := pb) hj (i := 0) (by omega))
    simp only [BitVec.add_zero] at e0
    exact ⟨e0.trans c0, (hk _ (inFc_code hj (i := 1) (by omega))).trans c1,
      (hk _ (inFc_code hj (i := 2) (by omega))).trans c2,
      (hk _ (inFc_code hj (i := 3) (by omega))).trans c3⟩
  · obtain ⟨d0, d1⟩ := hD i hi
    exact ⟨(hk _ (.inr ⟨i, hi, .inl rfl⟩)).trans d0, (hk _ (.inr ⟨i, hi, .inr rfl⟩)).trans d1⟩

/-- **Entry.** The hardware-view images give `XC` (resident bytes are content). -/
theorem xc_of_image {k : O.K} {s : State} {base pa pb a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64}
    (hC : CodeImage base s) (hD : DataImage pa pb a0 a1 a2 a3 b0 b1 b2 b3 s) :
    CodeC O base k (userSide s) ∧ DataC O pa pb a0 a1 a2 a3 b0 b1 b2 b3 k (userSide s) := by
  refine ⟨fun j hj => ?_, fun i hi => ?_⟩
  · obtain ⟨r0, r1, r2, r3, -, -, -, -⟩ := hC j hj
    exact ⟨content_of_mem O (u := userSide s) r0, content_of_mem O (u := userSide s) r1,
      content_of_mem O (u := userSide s) r2, content_of_mem O (u := userSide s) r3⟩
  · obtain ⟨d0, d1⟩ := hD i hi
    exact ⟨content_of_mem O (u := userSide s) d0, content_of_mem O (u := userSide s) d1⟩

/-- **Where resident, XC is the hardware image.** `XC` at `s` plus residency of `Fc` at `s` give
the hardware-view `CodeImage`/`DataImage` the existing step proofs consume. -/
theorem image_of_xc {k : O.K} {s : State} {base pa pb a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64}
    (hC : CodeC O base k (userSide s)) (hD : DataC O pa pb a0 a1 a2 a3 b0 b1 b2 b3 k (userSide s))
    (hR : ResidentX base pa pb s) :
    CodeImage base s ∧ DataImage pa pb a0 a1 a2 a3 b0 b1 b2 b3 s := by
  have rd : ∀ va b, InFc base pa pb va → O.space.content k (userSide s) va = some b →
      el0ReadByte? s va = some b := fun va b hin h =>
    read_of_content O (u := userSide s) h (hR.1 va hin)
  have hfetch : ∀ j, j < 35 → ∀ i, i < 4 →
      (el0FetchPA? s (base + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 i)).isSome := by
    intro j hj i hi
    have h := hR.2 (4 * j + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at h
  refine ⟨fun j hj => ?_, fun i hi => ?_⟩
  · obtain ⟨c0, c1, c2, c3⟩ := hC j hj
    have i0 := inFc_code (base := base) (pa := pa) (pb := pb) hj (i := 0) (by omega)
    have f0 := hfetch j hj 0 (by omega)
    simp only [BitVec.add_zero] at i0 f0
    exact ⟨rd _ _ i0 c0, rd _ _ (inFc_code hj (i := 1) (by omega)) c1,
      rd _ _ (inFc_code hj (i := 2) (by omega)) c2, rd _ _ (inFc_code hj (i := 3) (by omega)) c3,
      f0, hfetch j hj 1 (by omega), hfetch j hj 2 (by omega), hfetch j hj 3 (by omega)⟩
  · obtain ⟨d0, d1⟩ := hD i hi
    exact ⟨rd _ _ (.inr ⟨i, hi, .inl rfl⟩) d0, rd _ _ (.inr ⟨i, hi, .inr rfl⟩) d1⟩

/-- **The old transfer factors through XC** (non-vacuity of the route: `x_of_viewKept`'s
conclusion is recovered as `image_of_xc ∘ xc_of_viewKept ∘ xc_of_image`; only the final
`image_of_xc` uses residency, and only at the state whose bytes are read). -/
theorem x_of_viewKept_via_xc {F : VA → Prop} {k k' : O.K} {t s' : State}
    {base pa pb a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64}
    (hFc : ∀ va, InFc base pa pb va → F va)
    (hv : ViewKept O F k (userSide t) k' (userSide s'))
    (hC : CodeImage base t) (hD : DataImage pa pb a0 a1 a2 a3 b0 b1 b2 b3 t)
    (hR : ResidentX base pa pb s') :
    CodeImage base s' ∧ DataImage pa pb a0 a1 a2 a3 b0 b1 b2 b3 s' := by
  obtain ⟨c, d⟩ := xc_of_image O (k := k) hC hD
  obtain ⟨c', d'⟩ := xc_of_viewKept O hFc hv c d
  exact image_of_xc O c' d' hR

/-- **XC across a cycle or an exception entry** (D2376 V3a-2): the content view depends on the user
side only through its memory, so equal memory carries `XC` at the same `k`: an own card cycle (the
card has no store) or an entry (the saved context keeps memory: `view_of_interrupt`, irqwitness V2).
Across env segments `XC` comes from TrustV B3's `ViewKept` by `xc_of_viewKept`; no env-chain lemma
is needed. -/
theorem xc_congr_mem {k : O.K} {u u' : UserSide} {base pa pb a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64}
    (hm : u'.mem = u.mem) (hC : CodeC O base k u) (hD : DataC O pa pb a0 a1 a2 a3 b0 b1 b2 b3 k u) :
    CodeC O base k u' ∧ DataC O pa pb a0 a1 a2 a3 b0 b1 b2 b3 k u' := by
  have e : ∀ va, O.space.content k u' va = O.space.content k u va := fun va => by
    simp only [AddrSpaceSpec.content, hm]
  refine ⟨fun j hj => ?_, fun i hi => ?_⟩
  · obtain ⟨c0, c1, c2, c3⟩ := hC j hj
    exact ⟨(e _).trans c0, (e _).trans c1, (e _).trans c2, (e _).trans c3⟩
  · obtain ⟨d0, d1⟩ := hD i hi
    exact ⟨(e _).trans d0, (e _).trans d1⟩

end ContentView
end CertiFFI.Generic.Card.LessThanBit
