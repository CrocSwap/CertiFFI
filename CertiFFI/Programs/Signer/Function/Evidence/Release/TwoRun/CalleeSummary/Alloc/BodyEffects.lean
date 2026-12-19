/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Alloc.Body
/-! The cleared header, size halfword, list head and incremented count after the warm stores. -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Alloc
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open Rep
set_option autoImplicit false

private theorem zeroSlice (m : ByteMap) (b : BitVec 64) (n i : Nat) (h : i + n ≤ 8)
    (hb : b.toNat + 8 ≤ 2^64) :
    readLE (writeLE m b 8 0#64) (b + BitVec.ofNat 64 i) n = 0 := by
  rw [readLE_slice _ 8 n i b h, readLE_writeLE _ _ _ _ hb]
  simp

set_option maxHeartbeats 800000 in
theorem body_effects {M T : Mach} {p b : BitVec 64} {tail : List (BitVec 64)}
    {used : BitVec 32} {req : AllocRequest}
    (hp : p.toNat + 20 ≤ 2^64) (hb : b.toNat + 8 ≤ 2^64)
    (dis : b.toNat + 8 ≤ p.toNat ∨ p.toNat + 20 ≤ b.toNat)
    (hu : used.toNat < 2^16) (h0 : T.gpr.get ⟨0, by decide⟩ = b)
    (hm : T.mem = bodyMap M.mem p b (tail.headD 0#64) used (BitVec.ofNat 16 req.layout.bytes)) :
    AllocationEffects p b tail used.toNat req M T := by
  have p8 : (p + 8#64).toNat = p.toNat + 8 :=
    toNat_add_ofNat (a := p) (j := 8) (by omega)
  have p16 : (p + 16#64).toNat = p.toNat + 16 :=
    toNat_add_ofNat (a := p) (j := 16) (by omega)
  have b4 : (b + 4#64).toNat = b.toNat + 4 :=
    toNat_add_ofNat (a := b) (j := 4) (by omega)
  have b6 : (b + 6#64).toNat = b.toNat + 6 :=
    toNat_add_ofNat (a := b) (j := 6) (by omega)
  have b7 : (b + 7#64).toNat = b.toNat + 7 :=
    toNat_add_ofNat (a := b) (j := 7) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h0⟩
  · simp only [Header.read, hm, bodyMap]
    rw [readLE_writeLE_disjoint _ _ _ _ _ _ (by omega) (by omega),
      readLE_writeLE_disjoint _ _ _ _ _ _ (by omega) (by omega),
      readLE_writeLE_disjoint _ _ _ _ _ _ (by omega) (by omega)]
    simpa using zeroSlice M.mem b 4 0 (by decide) hb
  · simp only [Header.read, hm, bodyMap]
    exact readLE_writeLE _ _ _ _ (by omega)
  · simp only [Header.read, hm, bodyMap]
    rw [readLE_writeLE_disjoint _ _ _ _ _ _ (by omega) (by omega),
      readLE_writeLE_disjoint _ _ _ _ _ _ (by omega) (by omega),
      readLE_writeLE_disjoint _ _ _ _ _ _ (by omega) (by omega)]
    exact zeroSlice M.mem b 1 6 (by decide) hb
  · simp only [Header.read, hm, bodyMap]
    rw [readLE_writeLE_disjoint _ _ _ _ _ _ (by omega) (by omega),
      readLE_writeLE_disjoint _ _ _ _ _ _ (by omega) (by omega),
      readLE_writeLE_disjoint _ _ _ _ _ _ (by omega) (by omega)]
    exact zeroSlice M.mem b 1 7 (by decide) hb
  · rw [hm, bodyMap, readLE_writeLE_disjoint _ _ _ _ _ _ (by omega) (by omega),
      readLE_writeLE_disjoint _ _ _ _ _ _ (by omega) (by omega)]
    exact readLE_writeLE _ _ _ _ (by omega)
  · rw [hm, bodyMap, readLE_writeLE_disjoint _ _ _ _ _ _ (by omega) (by omega),
      readLE_writeLE _ _ _ _ (by omega), BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by change used.toNat + 1 < 2^32; omega)
  · intro x away
    have h1 := away _ List.mem_cons_self
    have h2 := away _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [InRegion] at h1 h2
    rw [hm, bodyMap, writeLE_out _ _ _ _ (by omega), writeLE_out _ _ _ _ (by omega),
      writeLE_out _ _ _ _ (by omega), writeLE_out _ _ _ _ (by omega)]

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Alloc
