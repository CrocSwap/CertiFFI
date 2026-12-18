/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.T3N.Ram
public import IsaWitness.ModelIface.Arch.Export.L6ChainWalk
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
/-!
# `T3N.Layout`: the launch state's one-page chain (D2469 T3, piece N2)

The W11L `Layout` port. Unlike W11L, all four levels use a non-zero slot: L0 `0x1ff`, L1 `0x1ff`,
L2 `0x11d`, L3 `0x12e`, at descriptor addresses `entL`. `layout` gives `ChainLayout`, `noWrite`
says no EL0 write translates (read-only leaf), and `total` says every VA has a configuration.
-/
@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.Leak IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain
namespace CertiFFI.Programs.Signer.Runtime.T3N
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

/-- The table page at level `l`. -/
def tbM (l : Nat) : Nat := l * 4096

/-- The valid descriptor's address at level `l` (the `tableSlots` addresses). -/
def entL (l : Nat) : Nat :=
  if l = 0 then 0xff8 else if l = 1 then 0x1ff8 else if l = 2 then 0x28e8 else 0x3970

private def chainOk (m : PhysMem) (c : Translate.Cfg) : Bool :=
  (match c.tgx with | .TGx_4KB => true | _ => false) && c.iaBits == 48 && c.tableBase0 == 0 &&
  (readDesc m c.ee 0xff8).toNat.testBit 0 && (readDesc m c.ee 0xff8).toNat.testBit 1 &&
    c.nextTable (readDesc m c.ee 0xff8).toNat == 0x1000 &&
  (readDesc m c.ee 0x1ff8).toNat.testBit 0 && (readDesc m c.ee 0x1ff8).toNat.testBit 1 &&
    c.nextTable (readDesc m c.ee 0x1ff8).toNat == 0x2000 &&
  (readDesc m c.ee 0x28e8).toNat.testBit 0 && (readDesc m c.ee 0x28e8).toNat.testBit 1 &&
    c.nextTable (readDesc m c.ee 0x28e8).toNat == 0x3000 &&
  c.leafBase 3 (readDesc m c.ee 0x3970).toNat == 0x20000 &&
    !(readDesc m c.ee 0x3970).toNat.testBit 52

private theorem readDesc_zero (m : PhysMem) (ee : Bool) (a : Nat) (h : ∀ i < 8, m (a + i) = 0#8) :
    readDesc m ee a = 0#64 := by
  have h0 : m a = 0#8 := by simpa using h 0 (by decide)
  unfold readDesc
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, Nat.add_zero, h0, h 1 (by decide), h 2 (by decide),
      h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]
  cases ee <;> rfl

/-- In the table pages, off the four slots, `byte` is zero. -/
private theorem byte_table_zero (x : Nat) (hx : x < 0x4000)
    (hs : ∀ s ∈ [0xff8, 0x1ff8, 0x28e8, 0x3970], ¬ (s ≤ x ∧ x < s + 8)) : byte x = 0#8 := by
  unfold byte
  have hf : tableSlots.find? (fun (a, _) => a ≤ x ∧ x < a + 8) = none := by
    rw [List.find?_eq_none]
    intro y hy
    simp only [tableSlots, List.mem_cons, List.not_mem_nil, or_false] at hy
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
    rcases hy with rfl | rfl | rfl | rfl <;> simp <;> omega
  simp only [hf]
  split
  · omega
  · rfl

private def works (c : Cfg) : Bool :=
  chainOk byte c && !(c.el0Perms {} (readDesc byte c.ee 0x3970).toNat).w

private theorem both :
    (cfgAt launch 0#64).any works = true ∧
    (cfgAt launch 0xFFFF000000000000#64).any works = true := by decide +kernel

private theorem half (va : BitVec 64) : (cfgAt launch va).any works = true := by
  rcases halves launch va with h | h <;> rw [h]
  · exact both.1
  · exact both.2

theorem layout (va : BitVec 64) (c : Cfg) (hc : cfgAt launch va = some c) :
    ChainLayout c (memOf launch) tbM entL 0x20000 := by
  have ok := half va
  rw [hc] at ok
  have hc := (Bool.and_eq_true_iff.mp (show works c = true from ok)).1
  rw [mem]
  simp only [chainOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', and_assoc] at hc
  obtain ⟨g, ia, b0, t00, t01, n0, t10, t11, n1, t20, t21, n2, lf, nc⟩ := hc
  refine chainLayout_iff.2 ⟨?_, ia, (by rw [b0]; rfl), ?_, ?_, ?_, ?_, ⟨lf, nc⟩, (by decide)⟩
  · revert g; cases c.tgx <;> intro g <;> first | rfl | cases g
  · intro l hl; simp only [tbM]; omega
  · intro l hl
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [entL, tbM]
  · intro l hl a h1 h2 h3 hne
    have hz : readDesc byte c.ee a = 0#64 := by
      apply readDesc_zero
      intro i hi
      apply byte_table_zero
      · simp only [tbM] at h2; omega
      · have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        rcases this with rfl | rfl | rfl | rfl <;> simp only [entL, tbM] at hne h1 h2 <;>
          simp at hne <;> omega
    rw [hz]; decide
  · intro l hl
    have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact ⟨t00, t01, n0⟩
    · exact ⟨t10, t11, n1⟩
    · exact ⟨t20, t21, n2⟩

theorem noWrite (va : BitVec 64) : el0WritePA? launch va = none := by
  refine readOnly layout ?_ va
  intro v c h
  have ok := half v
  rw [h] at ok
  rw [mem]
  change (c.el0Perms {} (readDesc byte c.ee 0x3970).toNat).w = false
  simpa only [Bool.not_eq_true'] using
    (Bool.and_eq_true_iff.mp (show works c = true from ok)).2

theorem total (va : BitVec 64) : (cfgAt launch va).isSome := by
  have h := half va
  cases e : cfgAt launch va <;> simp [e] at h ⊢

end CertiFFI.Programs.Signer.Runtime.T3N
