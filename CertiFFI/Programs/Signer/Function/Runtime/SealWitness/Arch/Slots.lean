/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Arch.Ram
import CertiFFI.Card.Rules.Release.TwoRun.TranslatePres

open IsaWitness.Release.TwoRun (testBit_readDesc_applyUpdate_hit)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
variable {bt : ProgramWitness.Boot}
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.TwoRun IsaWitness.Release.TwoRun
open OSWitness.Machine ProgramWitness
set_option autoImplicit false
set_option maxRecDepth 20000

theorem actual {x : Nat} (h : tables x ∨ data x) : memOf (stateOf bt) x = byteOf bt x := by
  simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?,
    lookup h, Option.getD_some]

theorem programByteOf (v : VA) (hv : mapped v) :
    (stateOf bt).mem.get? (0x400000000 + v.toNat) = some (dataOf bt v) := by
  have low := mapped_low hv
  have d : data (0x400000000 + v.toNat) := by
    refine ⟨v.toNat/4096, by omega, ?_, v.toNat%4096, by omega, by omega⟩
    rw [Nat.mul_comm]
    exact hv
  rw [lookup (.inr d), byteOf, ite_eq_left (by unfold root; omega), Nat.add_sub_cancel_left,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem programByte (v : VA) (hv : mapped v) :
    state.mem.get? (0x400000000 + v.toNat) = some (virtualByte v) :=
  programByteOf (bt := .seal) v hv

private theorem extDesc {m m' : Translate.PhysMem} {a : Nat}
    (h : ∀ i < 8, m (a + i) = m' (a + i)) : readDesc m false a = readDesc m' false a := by
  unfold readDesc
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, h 0 (by decide), h 1 (by decide),
    h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide),
    h 6 (by decide), h 7 (by decide)]

private theorem assemble (m : Translate.PhysMem) (a : Nat) (w : BitVec 64)
    (h : ∀ i < 8, m (a + i) = BitVec.ofNat 8 (w.toNat >>> (8 * i))) :
    readDesc m false a = w := by
  let u : LeafUpdate := ⟨a, 0, w⟩
  refine Eq.trans (extDesc ?_) (testBit_readDesc_applyUpdate_hit false (initial .seal ∅) u)
  intro i hi
  exact (h i hi).trans (applyUpdate_memOf_hit (s := initial .seal ∅) (ee := false) (u := u) hi).symm

theorem tableWord (n : Nat) (hn : n < 1029*512) :
    readDesc (memOf (stateOf bt)) false (root + 8*n) = slot n := by
  apply assemble
  intro i hi
  have ht : tables (root + 8*n + i) := by unfold tables; omega
  rw [actual (.inl ht), byteOf, ite_eq_right (by omega),
    show (root + 8*n + i-root)/8 = n by omega, show (root + 8*n + i-root)%8 = i by omega,
    Nat.mul_comm i 8]
  rfl

end CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
end
