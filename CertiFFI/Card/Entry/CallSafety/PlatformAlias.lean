/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.PlatformDefs
import CertiFFI.Card.Tests.State.W11.Slots

/-! A single mapped page makes low reads injective up to the top byte.
All walks read descriptors below the page, including write walks. -/
open IsaWitness.Release.Export.KitMem (WriteNoAlias untag)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.PlatformWrite
open CertiFFI.Card.Tests.State CertiFFI.Card.Rules.Release.Export
open SynCore KitMem
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release
open IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable [d : SynCore.Input]

private theorem mapped {x : BitVec 64} {pa : Nat} (hp : el0ReadPA? stS x = some pa) :
    0x20000 ≤ pa ∧ (upperHalf x = false → pa = 0x20000 + x.toNat % 2^56) := by
  unfold el0ReadPA? at hp
  cases hx : cfgAt stS x with
  | none => rw [hx] at hp; cases hp
  | some c =>
    rw [hx] at hp
    change (okResult (translate c (memOf stS) readAccess x)).bind
      (fun p => some p.1) = some pa at hp
    unfold okResult at hp
    split at hp
    · rename_i p attrs ng gp upd he
      cases hp
      have hm : (⟨.ok p attrs ng gp, upd⟩ : Alt) ∈ (translate c (memOf stS) readAccess x).alts :=
        by rw [he]; exact List.mem_singleton_self _
      have L : ChainLayout c (memOf stS) W11.tbM W11.tbM 0x20000 := layout_F ⟨(x,c),hx⟩
      obtain ⟨hlo,hpa⟩ := W11.chain_low L hm rfl
      refine ⟨by omega, ?_⟩
      intro low
      obtain ⟨_,_,_,_,_,good,_⟩ := ok_alt_src hm rfl
      have ia := (chainLayout_iff.mp L).2.1
      have valid : c.vaOutOfRange readAccess x = false := by
        simpa [Bool.or_eq_true] using (show c.vaOutOfRange readAccess x ≠ true from
          fun h => good (by simp [h]))
      have top : c.addrTop readAccess = 55 ∨ c.addrTop readAccess = 63 := by
        unfold Cfg.addrTop
        split <;> first | simp | split <;> simp
      rcases top with ht | ht <;>
        simp [Cfg.vaOutOfRange, ht, ia, low, field, Nat.shiftRight_eq_div_pow] at valid <;> omega
    · cases hp

private theorem clear {x v : BitVec 64} {pa : Nat} (hp : el0ReadPA? stS x = some pa)
    {c : Cfg} (hc : cfgAt stS v = some c) (acc : Access)
    (a : Nat) (ha : a ∈ (translate c (memOf stS) acc v).reads) : a + 8 ≤ pa := by
  have L : ChainLayout c (memOf stS) W11.tbM W11.tbM 0x20000 := layout_F ⟨(v,c),hc⟩
  obtain ⟨_,_,_,ub,_⟩ := chain_reads L acc v a ha
  unfold W11.tbM at ub
  have := (mapped hp).1
  omega

theorem noAlias {v : BitVec 64} {n : Nat} (low : v.toNat + n ≤ 2^55) :
    WriteNoAlias stS v n := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx j hj pa h k
    refine ⟨j, hj, ?_⟩
    have hv : upperHalf (v + BitVec.ofNat 64 j) = false := by
      apply Nat.testBit_lt_two_pow
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have e := Nat.add_left_cancel (((mapped k).2 hx).symm.trans ((mapped h).2 hv))
    apply BitVec.eq_of_toNat_eq
    simp only [untag, BitVec.toNat_and, show (0x00ffffffffffffff#64).toNat =
      2 ^ 56 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    exact e
  · intro j hj pa hp y c acc hc a ha
    exact fun bad => (Nat.not_lt.mpr (clear hp hc acc a ha)) bad.2
  · intro x pa _ hp j hj c acc hc a ha i hi
    have := clear hp hc acc a ha
    omega

end CertiFFI.Card.Entry.CallSafety.PlatformWrite
end
