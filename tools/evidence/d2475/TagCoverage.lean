module
public import TagTest
@[expose] public noncomputable section
open OSWitness.Machine OSWitness.Contract OSWitness.Linux
open CertiFFI.Programs.Signer.Runtime
namespace TagTest

/-- All the code and the sealed frame remain in F, including all top-byte aliases. -/
theorem protectedPrefix (x : VA) (hx : x.toNat % 2^56 < 0x140) :
    SignerFootprint recQ x := by
  refine ⟨?_, ?_, ?_⟩
  · have e : (x.toNat % 2^56).testBit 55 = false :=
      Nat.testBit_lt_two_pow (by omega)
    rw [Nat.testBit_mod_two_pow] at e
    simpa [BitVec.getLsbD] using e
  · rintro ⟨w, hw, i, hi, rfl⟩
    change i < 16384 at hi
    change (0x160#64 + BitVec.ofNat 64 i).toNat % 2^56 = _ at hw
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hw
    omega
  · rintro ⟨w, hw, b, hb, i, hi, rfl⟩
    have bound : 0x140 ≤ b.base.toNat ∧ b.base.toNat < 4096 ∧ b.len ≤ 8 := by
      simp only [linuxRseq, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl|rfl|rfl|rfl|rfl <;> decide
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hw
    omega

theorem codePreserved (x : VA) (hx : x.toNat % 2^56 < 0x140) : uNext.mem x = u.mem x :=
  same x (protectedPrefix x hx)
