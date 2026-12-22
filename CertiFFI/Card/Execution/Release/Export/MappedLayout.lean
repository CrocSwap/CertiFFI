/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.Internal.L3A.ChainWalk
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainReadOnly
public import CertiFFI.Card.Execution.Release.Export.MappedLayoutDefs
public import IsaWitness.ModelIface.Step.Export.UserMappedPage
public import IsaWitness.ModelIface.Arch.Export.UserChainWalk
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

public import IsaWitness.ModelIface.Arch.Export.UserChainLow
public import CertiFFI.Card.Execution.Release.Export.MappedCompare

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.Leak CertiFFI.Card.Execution.Std.Leak IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain
namespace CertiFFI.Card.Execution.Memory.Atomic.MappedLayout
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

private def chainOk (m : PhysMem) (c : Translate.Cfg) : Bool :=
  (match c.tgx with | .TGx_4KB => true | _ => false) && c.iaBits == 48 && c.tableBase0 == 0 &&
  (readDesc m c.ee 0).toNat.testBit 0 && (readDesc m c.ee 0).toNat.testBit 1 &&
    c.nextTable (readDesc m c.ee 0).toNat == 0x1000 &&
  (readDesc m c.ee 0x1000).toNat.testBit 0 && (readDesc m c.ee 0x1000).toNat.testBit 1 &&
    c.nextTable (readDesc m c.ee 0x1000).toNat == 0x2000 &&
  (readDesc m c.ee 0x2000).toNat.testBit 0 && (readDesc m c.ee 0x2000).toNat.testBit 1 &&
    c.nextTable (readDesc m c.ee 0x2000).toNat == 0x3000 &&
  c.leafBase 3 (readDesc m c.ee 0x3000).toNat == 0x20000 && !(readDesc m c.ee
      0x3000).toNat.testBit 52

private theorem readDesc_zero (m : PhysMem) (ee : Bool) (a : Nat) (h : ∀ i < 8, m (a + i) = 0#8) :
    readDesc m ee a = 0#64 := by
  have h0 : m a = 0#8 := by simpa using h 0 (by decide)
  unfold readDesc
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, Nat.add_zero, h0, h 1 (by decide), h 2 (by decide),
      h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]
  cases ee <;> rfl

private theorem zero_gap {x : Nat} (h : 8 ≤ x%4096) : byte x = 0 := by
  have he : image.all (fun p => decide (p.1 % 4096 < 8)) = true := by decide +kernel
  have aux (l : List (Nat × BitVec 8)) (hl : ∀ p ∈ l, p.1 ≠ x) :
      l.foldl (fun v p => if p.1 = x then some p.2 else v) (none : Option (BitVec 8)) = none := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.foldl_cons, ite_eq_right (hl a (by simp))]
      exact ih (fun p hp => hl p (by simp [hp]))
  unfold byte lookup
  rw [aux image (by
    intro p hp eq
    have := of_decide_eq_true (List.all_eq_true.mp he p hp)
    omega)]
  rfl

private def works (c : Cfg) : Bool :=
  chainOk byte c

private theorem both :
    (cfgAt start 0#64).any works = true ∧
    (cfgAt start 0xFFFF000000000000#64).any works = true := by decide +kernel

private theorem half (va : BitVec 64) : (cfgAt start va).any works = true := by
  rcases IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainReadOnly.halves start va with h | h <;> rw [h]
  · exact both.1
  · exact both.2

theorem layout (va : BitVec 64) (c : Cfg) (hc : cfgAt start va = some c) :
    ChainLayout c (memOf start) tbM tbM 0x20000 := by
  have ok := half va
  rw [hc] at ok
  have hc : chainOk byte c = true := ok
  rw [show memOf start = byte from start_mem]
  simp only [chainOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', and_assoc] at hc
  obtain ⟨g, ia, b0, t00, t01, n0, t10, t11, n1, t20, t21, n2, lf, nc⟩ := hc
  refine chainLayout_iff.2 ⟨?_, ia, (by rw [b0]; rfl), ?_, ?_, ?_, ?_, ⟨lf, nc⟩, (by decide)⟩
  · revert g; cases c.tgx <;> intro g <;> first | rfl | cases g
  · intro l hl; simp only [tbM]; omega
  · intro l hl; simp only [tbM]; omega
  · intro l hl a h1 h2 h3 hne
    have hz : readDesc byte c.ee a = 0#64 := by
      apply readDesc_zero
      intro i hi
      apply zero_gap
      unfold tbM at *
      omega
    rw [hz]; decide
  · intro l hl
    have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact ⟨t00, t01, n0⟩
    · exact ⟨t10, t11, n1⟩
    · exact ⟨t20, t21, n2⟩


theorem offset {x : BitVec 64} {pa : Nat} {c : Cfg} {a : Alt} {attrs : Attrs}
    {ng gp : Bool} (hx : x.toNat < 2^55) (hc : cfgAt start x = some c)
    (ha : a ∈ (translate c (memOf start) IsaWitness.Std.Release.readAccess x).alts)
    (ok : a.outcome = .ok pa attrs ng gp) : pa = 0x20000 + x.toNat := by
  have L := layout x c hc
  obtain ⟨hlo, hpa⟩ := chain_low L ha ok
  obtain ⟨_, _, _, _, _, good, _⟩ := ok_alt_src ha ok
  have low : upperHalf x = false := by
    simp [upperHalf, BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hx]
  have ia := (chainLayout_iff.mp L).2.1
  have valid : c.vaOutOfRange IsaWitness.Std.Release.readAccess x = false := by
    simpa [Bool.or_eq_true] using (show c.vaOutOfRange IsaWitness.Std.Release.readAccess x ≠ true
      from
      fun h => good (by simp [h]))
  have top : c.addrTop IsaWitness.Std.Release.readAccess = 55 ∨ c.addrTop
    IsaWitness.Std.Release.readAccess = 63 := by
    unfold Cfg.addrTop
    split <;> first | simp | split <;> simp
  rcases top with ht | ht <;>
    simp [Cfg.vaOutOfRange, ht, ia, low, field, Nat.shiftRight_eq_div_pow] at valid <;> omega

end CertiFFI.Card.Execution.Memory.Atomic.MappedLayout
