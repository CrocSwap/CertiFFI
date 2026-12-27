/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.Leak.Flat.FlatLE
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.FlatLEProps
public import CertiFFI.Card.Execution.Memory.Atomic.OrderedCutRun
public import IsaWitness.ModelIface.Step.Export.UserMemFetch

open IsaWitness.Std.Leak (imageByte)
@[expose] public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Leak CertiFFI.Card.Execution.Std.Leak IsaWitness.Std.Translate
open IsaWitness.Std.Mem.Store
namespace CertiFFI.Card.Execution.Memory.Atomic
set_option autoImplicit false
variable [IsaWitness.ModelIface.Step.StepFacts]

private theorem addr {va : BitVec 64} {n i : Nat} (fit : va.toNat + n ≤ 2 ^ 64)
    (hi : i < n) : (va + BitVec.ofNat 64 i).toNat = va.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem cas_operand_agree {f g : State} {n : Nat} {va : BitVec 64}
    (cmp op : BitVec (8 * n)) (fit : va.toNat + n ≤ 2 ^ 64)
    (agree : ∀ i < n, imageByte f (va + BitVec.ofNat 64 i) =
      imageByte g (va + BitVec.ofNat 64 i)) :
    let value := fun s : State =>
      BitVec.ofNat (8 * n) (FlatLE.leVal (fun x => s.mem.getD x 0) va.toNat n)
    value f = value g ∧
      Atomic.result .MemAtomicOp_CAS (value f) cmp op =
        Atomic.result .MemAtomicOp_CAS (value g) cmp op := by
  intro value
  have h : value f = value g := by
    apply congrArg (BitVec.ofNat (8 * n))
    apply IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.FlatLEProps.leVal_congr
    intro i hi
    simpa only [imageByte, addr fit hi] using agree i hi
  exact ⟨h, by rw [h]⟩

theorem atomic_flat_return {f s : State} {n : Nat} {va : BitVec 64}
    {old u : BitVec (8 * n)} (fit : va.toNat + n ≤ 2 ^ 64)
    (vals : ∀ i < n, el0ReadByte? s (va + BitVec.ofNat 64 i) =
      some (old.extractLsb' (8 * i) 8))
    (agree : ∀ i < n, ∀ b, el0ReadByte? s (va + BitVec.ofNat 64 i) = some b →
      imageByte f (va + BitVec.ofNat 64 i) = b)
    (value : u.toNat = FlatLE.leVal (fun x => f.mem.getD x 0) va.toNat n) :
    u = old := by
  symm
  apply BitVec.eq_of_toNat_eq
  rw [value]
  have e := FlatLE.toNat_eq_leVal (old.cast (Nat.mul_comm 8 n)) (fun x => f.mem.getD x 0) va.toNat
  rw [BitVec.toNat_cast] at e
  apply e
  intro i hi
  have h := agree i hi _ (vals i hi)
  rw [imageByte, addr fit hi] at h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_cast, h, BitVec.extractLsb'_toNat]

end CertiFFI.Card.Execution.Memory.Atomic
