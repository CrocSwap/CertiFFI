module
public import OpenDoor.put_item.Memory
@[expose] public noncomputable section
namespace OpenDoor.put_item
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std

def model (m : Mem) (n idx : BitVec 32) (v : BitVec 64) : Mem :=
  if idx.toInt < 0 ∨ n.toInt ≤ idx.toInt then m
  else { m with a := m.a.set idx.toInt.toNat v }

private theorem sxtw_toNat {w : BitVec 32} (h : 0 ≤ w.toInt) :
    (BitVec.signExtend 64 w).toNat = w.toInt.toNat := by
  have hlt : w.toNat < 2 ^ 31 := by
    have := w.isLt; rw [BitVec.toInt_eq_toNat_cond] at h; split at h <;> omega
  have hmsb : w.msb = false := by rw [BitVec.msb_eq_decide]; simp; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : w.toNat < 2 ^ 64), BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega)]
  exact (Int.toNat_natCast _).symm

theorem result : Works code [] blocks arrays [] [] false 18 (.void) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove_at fun {_ _ s m0} c => by
    let n := BitVec.setWidth 32 s.regs.gpr[1]
    let idx := BitVec.setWidth 32 s.regs.gpr[2]
    have hlen : m0.a.length = n.toInt.toNat := c.a_count
    by_cases hbad : idx.toInt < (0#32).toInt ∨ n.toInt ≤ idx.toInt
    · refine way0 c hbad ?_
      have hbad' : idx.toInt < 0 ∨ n.toInt ≤ idx.toInt := hbad
      dsimp only [model]; rw [ite_eq_left hbad']
    · have hbad' : ¬(idx.toInt < 0 ∨ n.toInt ≤ idx.toInt) := hbad
      have hge : 0 ≤ idx.toInt := by omega
      have hlt : idx.toInt < n.toInt := by omega
      have hsx := sxtw_toNat hge
      have hin : (BitVec.signExtend 64 idx).toNat < m0.a.length := by
        rw [hsx, hlen]; omega
      refine way1 c hbad hin ?_
      dsimp only [model]; rw [ite_eq_right hbad', hsx]
end OpenDoor.put_item
end
