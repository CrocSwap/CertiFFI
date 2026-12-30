module
public import OpenDoor.next_item.Memory
@[expose] public noncomputable section
namespace OpenDoor.next_item
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std

/-- Element `idx + 1` of `a`, or 0 when `idx < 0` or `idx + 1 ≥ n`. -/
def model (m : Mem) (_n idx : BitVec 32) : BitVec 64 :=
  if 0 ≤ idx.toInt then m.a.getD (idx.toInt.toNat + 1) 0#64 else 0#64

private theorem sxtw_toNat {w : BitVec 32} (h : 0 ≤ w.toInt) :
    (BitVec.signExtend 64 w).toNat = w.toInt.toNat := by
  have hlt : w.toNat < 2 ^ 31 := by
    have := w.isLt; rw [BitVec.toInt_eq_toNat_cond] at h; split at h <;> omega
  have hmsb : w.msb = false := by rw [BitVec.msb_eq_decide]; simp; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : w.toNat < 2 ^ 64), BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega)]
  exact (Int.toNat_natCast _).symm

private theorem sub1_toInt {w : BitVec 32} (h : 1 < w.toInt) : (w - 1#32).toInt = w.toInt - 1 := by
  have hlt : w.toNat < 2 ^ 31 := by
    have := w.isLt; rw [BitVec.toInt_eq_toNat_cond] at h; split at h <;> omega
  have hw : w.toInt = (w.toNat : Int) := by rw [BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega)]
  have hsub_nat : (w - 1#32).toNat = w.toNat - 1 := by
    rw [BitVec.toNat_sub]; simp; omega
  rw [BitVec.toInt_eq_toNat_cond, hsub_nat, ite_eq_left (by omega)]
  omega

theorem result : Works code [] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove_at fun {_ _ s m0} c => by
    let n := BitVec.setWidth 32 s.regs.gpr[1]
    let idx := BitVec.setWidth 32 s.regs.gpr[2]
    have hlen : m0.a.length = n.toInt.toNat := c.a_count
    by_cases h4 : (idx.toInt < (0#32).toInt) ∨ (n.toInt ≤ (1#32).toInt)
    · refine way0 c h4 ?_
      change (if 0 ≤ idx.toInt then m0.a.getD (idx.toInt.toNat + 1) 0#64 else 0#64) = 0#64
      rcases h4 with hneg | hle1
      · change idx.toInt < 0 at hneg
        rw [ite_eq_right (by omega)]
      · change n.toInt ≤ 1 at hle1
        split
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        · rfl
    · have hge0 : 0 ≤ idx.toInt := by change ¬ (idx.toInt < 0 ∨ n.toInt ≤ 1) at h4; omega
      have hgt1 : 1 < n.toInt := by change ¬ (idx.toInt < 0 ∨ n.toInt ≤ 1) at h4; omega
      have hsub : (n - 1#32).toInt = n.toInt - 1 := sub1_toInt hgt1
      by_cases h8 : (n - 1#32).toInt ≤ idx.toInt
      · refine way1 c h4 h8 ?_
        change (if 0 ≤ idx.toInt then m0.a.getD (idx.toInt.toNat + 1) 0#64 else 0#64) = 0#64
        rw [ite_eq_left hge0, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      · have hsx : (BitVec.signExtend 64 idx).toNat = idx.toInt.toNat := sxtw_toNat hge0
        have hin : (BitVec.signExtend 64 idx).toNat + 1 < m0.a.length := by rw [hsx]; omega
        refine way2 c h4 h8 hin ?_
        change (if 0 ≤ idx.toInt then m0.a.getD (idx.toInt.toNat + 1) 0#64 else 0#64) = m0.a[(BitVec.signExtend 64 idx).toNat + 1]
        rw [ite_eq_left hge0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        congr 1
        omega
end OpenDoor.next_item
end
