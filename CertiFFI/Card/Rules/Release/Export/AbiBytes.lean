/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SvebAbiView
/-!
# IsaWitness.Release.Export.AbiBytes

Bytes from a word read, the converse of `SvebAbiView.readLE_of_bytes`. If `readLE v p n` reads
`m`, every byte `i < n` at `p + i` is readable with value `m / 256^i % 256`. So a 64-bit read
`read64 v p = some w` gives the eight bytes `w.extractLsb' (8 * j) 8` at `p + j`. A card uses this
to turn an ABI object field (`ObjAt`'s `read64` clause) into per-byte facts on the EL0 read view.
-/

@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Card.Rules.Release.Export.AbiBytes
open IsaWitness.Std.UserView.Abi

theorem addr_succ (p : VA) (i : Nat) : addr (addr p 1) i = addr p (i + 1) := by
  simp only [addr]; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega

/-- A little-endian read is bounded, and each of its bytes is readable with the matching digit. -/
theorem readLE_spec (v : View) : ∀ (n : Nat) (p : VA) (m : Nat), readLE v p n = some m →
    m < 256 ^ n ∧ ∀ i < n, ∃ b, v.mem (addr p i) = some b ∧ b.toNat = m / 256 ^ i % 256 := by
  intro n
  induction n with
  | zero =>
    intro p m h
    simp only [readLE, Option.some.injEq] at h
    subst h
    exact ⟨by decide, fun i hi => absurd hi (by omega)⟩
  | succ n ih =>
    intro p m h
    simp only [readLE, Option.bind_eq_bind, Option.pure_def] at h
    cases hb : v.mem p with
    | none => rw [hb] at h; cases h
    | some b =>
      cases hr : readLE v (addr p 1) n with
      | none => rw [hb] at h; simp [hr] at h
      | some rest =>
        rw [hb] at h
        simp only [Option.bind_some, hr, Option.some.injEq] at h
        obtain ⟨hlt, hbytes⟩ := ih (addr p 1) rest hr
        have hb8 : b.toNat < 256 := b.isLt
        refine ⟨?_, fun i hi => ?_⟩
        · rw [Nat.pow_succ]
          generalize 256 ^ n = X at hlt ⊢
          omega
        · cases i with
          | zero =>
            refine ⟨b, by simpa [addr] using hb, ?_⟩
            simp only [Nat.pow_zero, Nat.div_one]
            omega
          | succ i =>
            obtain ⟨b', hb', hv⟩ := hbytes i (by omega)
            refine ⟨b', by rw [← addr_succ]; exact hb', ?_⟩
            rw [hv, Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
            congr 2
            omega

/-- **Bytes of a 64-bit read.** -/
theorem read64_bytes {v : View} {p : VA} {w : BitVec 64} (h : read64 v p = some w) :
    ∀ j < 8, v.mem (addr p j) = some (w.extractLsb' (8 * j) 8) := by
  intro j hj
  unfold read64 at h
  cases hr : readLE v p 8 with
  | none => rw [hr] at h; cases h
  | some m =>
    rw [hr] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨hlt, hbytes⟩ := readLE_spec v 8 p m hr
    obtain ⟨b, hb, hv⟩ := hbytes j hj
    rw [hb]
    congr 1
    apply BitVec.eq_of_toNat_eq
    have hm : m % 2 ^ 64 = m := Nat.mod_eq_of_lt (by simpa using hlt)
    have hp : (256 : Nat) ^ j = 2 ^ (8 * j) := by rw [Nat.pow_mul]
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, hm, Nat.shiftRight_eq_div_pow, hv,
      hp]

end CertiFFI.Card.Rules.Release.Export.AbiBytes
end
