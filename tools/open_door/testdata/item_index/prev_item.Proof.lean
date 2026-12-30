module
public import OpenDoor.prev_item.Memory
@[expose] public noncomputable section
namespace OpenDoor.prev_item
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std

/-- Element `idx - 1` of `a`, or 0 when `idx ≤ 0` or `idx > n`. -/
def model (m : Mem) (_n idx : BitVec 32) : BitVec 64 :=
  if 0 < idx.toInt then m.a.getD (idx.toInt.toNat - 1) 0#64 else 0#64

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
    by_cases hbad : (idx.toInt ≤ (0#32).toInt) ∨ (n.toInt < idx.toInt)
    · refine way0 c hbad ?_
      change (if 0 < idx.toInt then m0.a.getD (idx.toInt.toNat - 1) 0#64 else 0#64) = 0#64
      rcases hbad with hle | hgt
      · change idx.toInt ≤ 0 at hle
        rw [ite_eq_right (by omega)]
      · split
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        · rfl
    · have hpos : 0 < idx.toInt := by change ¬ (idx.toInt ≤ 0 ∨ n.toInt < idx.toInt) at hbad; omega
      have hle : idx.toInt ≤ n.toInt := by change ¬ (idx.toInt ≤ 0 ∨ n.toInt < idx.toInt) at hbad; omega
      have hsx : (BitVec.signExtend 64 idx).toNat = idx.toInt.toNat := sxtw_toNat (by omega)
      have hin : 1 ≤ (BitVec.signExtend 64 idx).toNat ∧ (BitVec.signExtend 64 idx).toNat - 1 < m0.a.length := by
        rw [hsx]; omega
      refine way1 c hbad hin ?_
      change (if 0 < idx.toInt then m0.a.getD (idx.toInt.toNat - 1) 0#64 else 0#64) = m0.a[(BitVec.signExtend 64 idx).toNat - 1]
      rw [ite_eq_left hpos, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      congr 1
      omega
end OpenDoor.prev_item
end
