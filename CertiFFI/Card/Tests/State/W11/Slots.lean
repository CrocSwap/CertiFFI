/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Tests.State.W11.Layout

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.Leak IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain
namespace CertiFFI.Card.Tests.State.W11
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

private theorem slots {c : Cfg} {m : PhysMem} {tb : Nat → Nat} {page : Nat}
    (L : ChainLayoutData c m tb tb page) (va : BitVec 64) (fuel l : Nat) (hl : l ≤ 3)
    (t : TablePerms) (ok : ∃ e, (c.walkFrom m va fuel l (tb l) t).2 = .ok e) :
    ∀ i, l ≤ i → i ≤ 3 → c.descAddr i (tb i) va = tb i := by
  induction fuel generalizing l t with
  | zero => simp [Cfg.walkFrom] at ok
  | succ fuel ih =>
    obtain ⟨e, he⟩ := ok
    obtain ⟨hlo, hhi, h8⟩ := descAddr_in L.g4 L.ia48 hl (L.tbAligned l hl) va
    simp only [Cfg.walkFrom] at he
    split at he
    · contradiction
    by_cases ha : c.descAddr l (tb l) va = tb l
    · intro i hlo' hhi'
      by_cases hi : i = l
      · exact hi.symm ▸ ha
      have lt : l < 3 := by omega
      obtain ⟨h0, h1, hn⟩ := L.table l lt
      have hne : (l != 3) = true := by simp; omega
      simp only [ha, h0, h1, hne, Bool.not_true, Bool.false_eq_true, ite_false, Bool.and_self,
        ite_true, hn] at he
      exact ih (l+1) lt _ ⟨e, he⟩ i (by omega) hhi'
    · have h0 := L.zero l hl _ hlo hhi h8 ha
      simp [h0] at he

private theorem index_zero {c : Cfg} {m : PhysMem} {tb : Nat → Nat} {page : Nat}
    (L : ChainLayoutData c m tb tb page) (va : BitVec 64) (i : Nat) (hi : i ≤ 3)
    (h : c.descAddr i (tb i) va = tb i) :
    va.toNat / 2 ^ ((3 - i)*9+12) % 512 = 0 := by
  simp only [Cfg.descAddr, L.g4, granuleBits, stride, startLevel0 L.g4 L.ia48, L.ia48,
    field, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow] at h
  have he : (if (i == 0) = true then 47 else (3 - i)*9+12+9-1) + 1 - ((3 - i)*9+12) = 9 := by
    split <;> rename_i h0 <;> simp at h0 <;> omega
  rw [he, or_page (L.tbAligned i hi) (by omega)] at h
  exact (Nat.mul_eq_zero.mp (Nat.add_left_cancel (h.trans (Nat.add_zero _).symm))).resolve_right
      (by decide)

theorem chain_low {c : Cfg} {m : PhysMem} {tb : Nat → Nat} {page : Nat}
    (L : ChainLayout c m tb tb page) {va : BitVec 64} {acc : Access} {a : Alt}
    {pa : Nat} {attrs : Attrs} {ng gp : Bool}
    (ha : a ∈ (translate c m acc va).alts) (ok : a.outcome = .ok pa attrs ng gp) :
    va.toNat % 2^48 < 4096 ∧ pa = page + va.toNat % 4096 := by
  have L : ChainLayoutData c m tb tb page := L
  obtain ⟨r, l, addr, d, t, _, hw, rfl⟩ := ok_alt_src ha ok
  obtain ⟨rfl, rfl, rfl⟩ := (walk_good L va).2 l addr d t (by rw [hw])
  rw [startLevel0 L.g4 L.ia48, L.base0] at hw
  have all := slots L va 4 0 (by decide) {} ⟨_, congrArg Prod.snd hw⟩
  constructor
  · have h (i) (hi : i ≤ 3) := index_zero L va i hi (all i (Nat.zero_le _) hi)
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    have h3 := h 3 (by decide)
    omega
  · simp only [okAltOf, Outcome.ok.injEq] at ok
    obtain ⟨rfl, -⟩ := ok
    obtain ⟨hp, h52⟩ := L.leaf
    rw [hp]
    have ho : c.outputAddr 3 page (readDesc m c.ee (tb 3)).toNat va = ((page >>> 12) <<< 12) |||
      (va.toNat % 2^12) := by
      simp [Cfg.outputAddr, Cfg.contiguous, L.g4, granuleBits, stride, isG64, isG16, isG4, h52]
    have he : (page >>> 12) <<< 12 = page := by
      rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; have := L.pageAligned; omega
    rw [ho, he, or_page L.pageAligned (Nat.mod_lt _ (by decide))]

end CertiFFI.Card.Tests.State.W11
