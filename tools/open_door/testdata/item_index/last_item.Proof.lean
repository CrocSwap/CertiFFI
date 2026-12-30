module
public import OpenDoor.last_item.Memory
@[expose] public noncomputable section
namespace OpenDoor.last_item
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std

/-- Last element of `a`, or 0 when `n ≤ 0` (`a` is empty). -/
def model (m : Mem) (_n : BitVec 32) : BitVec 64 :=
  m.a.getLastD 0#64

private theorem sxtw_toNat {w : BitVec 32} (h : 0 ≤ w.toInt) :
    (BitVec.signExtend 64 w).toNat = w.toInt.toNat := by
  have hlt : w.toNat < 2 ^ 31 := by
    have := w.isLt; rw [BitVec.toInt_eq_toNat_cond] at h; split at h <;> omega
  have hmsb : w.msb = false := by rw [BitVec.msb_eq_decide]; simp; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : w.toNat < 2 ^ 64), BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega)]
  exact (Int.toNat_natCast _).symm

private theorem getLastD_eq_getElem : ∀ (xs : List (BitVec 64)) (h : 0 < xs.length),
    xs.getLastD 0#64 = xs[xs.length - 1]
  | [], h => by simp at h
  | [x], _ => rfl
  | _ :: y :: ys, _ => by
    change (y :: ys).getLastD 0#64 = (y :: ys)[ys.length]
    exact getLastD_eq_getElem (y :: ys) (by simp)

theorem result : Works code [] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove_at fun {_ _ s m0} c => by
    let n := BitVec.setWidth 32 s.regs.gpr[1]
    have hlen : m0.a.length = n.toInt.toNat := c.a_count
    by_cases hle : n.toInt ≤ (0#32).toInt
    · have hnil : m0.a = [] := List.eq_nil_of_length_eq_zero (by change n.toInt ≤ 0 at hle; omega)
      exact way0 c hle (by simp [model, hnil])
    · have hpos : 0 < n.toInt := by change ¬ n.toInt ≤ 0 at hle; omega
      have hsx : (BitVec.signExtend 64 n).toNat = m0.a.length := by
        rw [sxtw_toNat (by omega), hlen]
      have hin : 1 ≤ (BitVec.signExtend 64 n).toNat ∧ (BitVec.signExtend 64 n).toNat - 1 < m0.a.length := by
        rw [hsx]; omega
      refine way1 c hle hin ?_
      change m0.a.getLastD 0#64 = m0.a[(BitVec.signExtend 64 n).toNat - 1]
      rw [getLastD_eq_getElem m0.a (by omega)]
      congr 1
      omega
end OpenDoor.last_item
end
