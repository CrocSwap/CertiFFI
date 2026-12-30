module
public import OpenDoor.rev_item.Memory
@[expose] public noncomputable section
namespace OpenDoor.rev_item
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std

/-- Element `n - 1 - idx` of `a`, or 0 when `idx < 0` or `idx ≥ n`. -/
def model (m : Mem) (_n idx : BitVec 32) : BitVec 64 :=
  if 0 ≤ idx.toInt ∧ idx.toInt.toNat < m.a.length then m.a.getD (m.a.length - 1 - idx.toInt.toNat) 0#64 else 0#64

private theorem sxtw_toNat {w : BitVec 32} (h : 0 ≤ w.toInt) :
    (BitVec.signExtend 64 w).toNat = w.toInt.toNat := by
  have hlt : w.toNat < 2 ^ 31 := by
    have := w.isLt; rw [BitVec.toInt_eq_toNat_cond] at h; split at h <;> omega
  have hmsb : w.msb = false := by rw [BitVec.msb_eq_decide]; simp; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : w.toNat < 2 ^ 64), BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega)]
  exact (Int.toNat_natCast _).symm

theorem result : Works code [] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove_at fun {_ _ s m0} c => by
    let n := BitVec.setWidth 32 s.regs.gpr[1]
    let idx := BitVec.setWidth 32 s.regs.gpr[2]
    have hlen : m0.a.length = n.toInt.toNat := c.a_count
    by_cases hok : ((0#32).toInt ≤ idx.toInt) ∧ (idx.toInt < n.toInt)
    · have hge0 : 0 ≤ idx.toInt := hok.1
      have hlt : idx.toInt < n.toInt := hok.2
      have hn_pos : 0 < n.toInt := by omega
      have hn_lt : n.toNat < 2 ^ 31 := by
        have := n.isLt; rw [BitVec.toInt_eq_toNat_cond] at hn_pos; split at hn_pos <;> omega
      have hi_lt : idx.toNat < 2 ^ 31 := by
        have := idx.isLt; rw [BitVec.toInt_eq_toNat_cond] at hge0; split at hge0 <;> omega
      have hn_eq : n.toInt = (n.toNat : Int) := by rw [BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega)]
      have hi_eq : idx.toInt = (idx.toNat : Int) := by rw [BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega)]
      have hdiff_nat : ((n - 1#32) - idx).toNat = n.toNat - 1 - idx.toNat := by
        rw [BitVec.toNat_sub, BitVec.toNat_sub]; simp; omega
      have hdiff_nonneg : 0 ≤ ((n - 1#32) - idx).toInt := by
        rw [BitVec.toInt_eq_toNat_cond, hdiff_nat, ite_eq_left (by omega)]; omega
      have hsimp : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (n - 1#32)) - idx)) = (n - 1#32) - idx := by
        rw [narrow32, narrow32]
      have hidx_nat : (BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (n - 1#32)) - idx)))).toNat =
          m0.a.length - 1 - idx.toInt.toNat := by
        rw [hsimp, sxtw_toNat hdiff_nonneg, BitVec.toInt_eq_toNat_cond, hdiff_nat, ite_eq_left (by omega), Int.toNat_natCast]
        omega
      have hin : (BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (n - 1#32)) - idx)))).toNat < m0.a.length := by
        rw [hidx_nat]; omega
      refine way0 c hok hin ?_
      change (if 0 ≤ idx.toInt ∧ idx.toInt.toNat < m0.a.length then m0.a.getD (m0.a.length - 1 - idx.toInt.toNat) 0#64 else 0#64) = _
      rw [ite_eq_left ⟨hge0, by omega⟩, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      congr 1
      exact hidx_nat.symm
    · refine way1 c hok ?_
      change (if 0 ≤ idx.toInt ∧ idx.toInt.toNat < m0.a.length then m0.a.getD (m0.a.length - 1 - idx.toInt.toNat) 0#64 else 0#64) = 0#64
      rw [ite_eq_right]
      intro ⟨h1, h2⟩
      apply hok
      exact ⟨h1, by omega⟩
end OpenDoor.rev_item
end
