/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.PlatformOutput
public import CertiFFI.Card.Walk.ByteBudget

/-! Concrete leaf frames in a linked image. Check the largest writable span
once. Each entry grants only its own suffix, ending at its actual SP. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Platform.Linked
open CertiFFI.Card.Rules.Release.Export KitMem
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.CalleeFrame
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- Check the model's SP alignment test at every possible live depth,
including the original SP at the top of the allocation. -/
def stackAligned (base depth : Nat) : Bool :=
  (List.range (depth / 16 + 1)).all fun k =>
    let p := BitVec.ofNat 64 base + BitVec.ofNat 64 (16 * k)
    p == ArmFull.Functions.Align_bits p 16

theorem stackBudget {m : Mapping} {bytes : Page} {sites : List Nat} {ret : BitVec 64}
    [d : SynCore.Input] (entry : BitVec 64) {first capacity : Nat}
    (ok : m.outputOK first capacity = true) (base depth : Nat)
    (inside : first ≤ base ∧ base + depth ≤ first + capacity)
    (aligned : base % 16 = 0 ∧ depth % 16 = 0)
    (bits : stackAligned base depth = true)
    (sp : (state m entry).regs.SP_EL0 = BitVec.ofNat 64 (base + depth)) :
    StackBudget (outputEnv bytes sites ret base depth) (state m entry)
      ((state m entry).regs.SP_EL0 - BitVec.ofNat 64 depth) depth := by
  rw [sp, BitVec.ofNat_add, BitVec.add_sub_cancel]
  have fit := ok
  simp only [Mapping.outputOK, Mapping.rangeOK, Bool.and_eq_true, decide_eq_true_eq] at fit
  have span := Mapping.outputWindow (d := d) (bytes := bytes) (sites := sites) (ret := ret)
    entry ok base depth inside.1 inside.2
  refine ⟨?_, ?_, span.normal, ?_, span.access.low, ?_⟩
  · unfold Mem.Store.isAligned
    rw [beq_iff_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show base < 2^64 by omega)]
    exact aligned.1
  · intro k hk
    have h := List.all_eq_true.mp bits k (List.mem_range.mpr (by omega))
    simpa using h
  · intro k hk
    rw [← BitVec.ofNat_add]
    exact (Mapping.outputWindow (d := d) (bytes := bytes) (sites := sites) (ret := ret)
      entry ok (base + 16 * k) 16 (by omega) (by omega)).access
  · rintro q ⟨j,hj,tag⟩
    refine ⟨_,?_,tag⟩
    change base ≤ (BitVec.ofNat 64 base + BitVec.ofNat 64 j).toNat ∧
      (BitVec.ofNat 64 base + BitVec.ofNat 64 j).toNat < base + depth
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

/-- The same checked mapping grants every byte individually, so an indexed
word store can use a subrange of an aligned pair. -/
theorem byteBudget {m : Mapping} {bytes : Page} {sites : List Nat} {ret : BitVec 64}
    [d : SynCore.Input] (entry : BitVec 64) {first capacity : Nat}
    (ok : m.outputOK first capacity = true) (base depth : Nat)
    (inside : first ≤ base ∧ base + depth ≤ first + capacity)
    (aligned : base % 16 = 0 ∧ depth % 16 = 0)
    (bits : stackAligned base depth = true)
    (sp : (state m entry).regs.SP_EL0 = BitVec.ofNat 64 (base + depth)) :
    ByteBudget (outputEnv bytes sites ret base depth) (state m entry)
      ((state m entry).regs.SP_EL0 - BitVec.ofNat 64 depth) depth := by
  refine ⟨stackBudget entry ok base depth inside aligned bits sp, ?_⟩
  intro j hj
  rw [sp, BitVec.ofNat_add, BitVec.add_sub_cancel, ← BitVec.ofNat_add]
  exact (Mapping.outputWindow (d := d) (bytes := bytes) (sites := sites) (ret := ret)
    entry ok (base + j) 1 (by omega) (by omega)).access

end CertiFFI.Card.Entry.CallSafety.Platform.Linked
end
