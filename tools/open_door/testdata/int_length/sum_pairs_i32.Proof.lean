module
public import OpenDoor.sum_pairs_i32.Memory
@[expose] public noncomputable section
namespace OpenDoor.sum_pairs_i32
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std

/-- Sum of all `2 * n` elements of `a` (0 if `n ≤ 0`, in which case `a` is empty). -/
def model (m : Mem) (_n : BitVec 32) : BitVec 64 :=
  m.a.foldl (· + ·) 0#64

private theorem end_ptr {s : State} {m0 : Mem}
    (hpos : ¬ (BitVec.setWidth 32 s.regs.gpr[1]).toInt ≤ (0#32).toInt)
    (hlen : m0.a.length = 2 * (BitVec.setWidth 32 s.regs.gpr[1]).toInt.toNat) :
    itemAt s aArray 0 + (BitVec.signExtend 64 (BitVec.setWidth 32 s.regs.gpr[1]) <<< (4 : Nat)) =
      itemAt s aArray m0.a.length := by
  let n := BitVec.setWidth 32 s.regs.gpr[1]
  have hn_pos : 0 < n.toInt := by change ¬ n.toInt ≤ 0 at hpos; omega
  have hn_lt : n.toNat < 2 ^ 31 := by
    have := n.isLt
    rw [BitVec.toInt_eq_toNat_cond] at hn_pos
    split at hn_pos <;> omega
  have hmsb : n.msb = false := by rw [BitVec.msb_eq_decide]; simp; omega
  have hlen' : m0.a.length = 2 * n.toInt.toNat := hlen
  have hnat : m0.a.length = 2 * n.toNat := by
    rw [hlen', BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega)]
    rw [Int.toNat_natCast]
  have hse : BitVec.signExtend 64 n = BitVec.ofNat 64 n.toNat := by
    rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : n.toNat < 2 ^ 64)]
  have hsh : BitVec.ofNat 64 n.toNat <<< (4 : Nat) = BitVec.ofNat 64 (8 * m0.a.length) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hnat]
    omega
  change itemAt s aArray 0 + (BitVec.signExtend 64 n <<< (4 : Nat)) = itemAt s aArray m0.a.length
  rw [hse, hsh]
  simp only [itemAt, Nat.mul_zero, BitVec.add_zero]

private theorem foldl_drop2 {xs : List (BitVec 64)} {i : Nat} (hi : i + 1 < xs.length) (acc : BitVec 64) :
    (xs.drop i).foldl (· + ·) acc = (xs.drop (i + 2)).foldl (· + ·) (acc + (xs[i] + xs[i + 1])) := by
  rw [List.drop_eq_getElem_cons (by omega), List.foldl_cons, List.drop_eq_getElem_cons hi, List.foldl_cons, BitVec.add_assoc]

private theorem loop_ok {plan : AccessPlan} {E : Env} {s : State} {m0 : Mem} (c : Ctx plan E s m0) :
    ∀ (rem i : Nat) (acc : BitVec 64), i + 2 * rem + 2 = m0.a.length →
      From5 plan E s m0 ((m0.a.drop i).foldl (· + ·) acc) m0 acc i (itemAt s aArray m0.a.length) := by
  intro rem
  induction rem with
  | zero =>
    intro i acc hi
    have hlt : i + 1 < m0.a.length := by omega
    have hlast : i + 2 = m0.a.length := by omega
    refine way3 c hlt (by rw [hlast]) (result := ?_)
    rw [foldl_drop2 hlt, List.drop_of_length_le (by omega), List.foldl_nil]
  | succ rem ih =>
    intro i acc hi
    have hlt : i + 1 < m0.a.length := by omega
    have hne : itemAt s aArray m0.a.length ≠ itemAt s aArray (i + 2) := by
      rw [ne_eq, c.call.a_same (Nat.le_refl _) (by omega)]; omega
    refine way2 c hlt hne ?_
    rw [foldl_drop2 hlt]
    exact ih (i + 2) (acc + (m0.a[i] + m0.a[i + 1])) (by omega)

theorem result : Works code [] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove_at fun {_ _ s m0} c => by
    have hlen : m0.a.length = 2 * (BitVec.setWidth 32 s.regs.gpr[1]).toInt.toNat := c.a_count
    by_cases hle : (BitVec.setWidth 32 s.regs.gpr[1]).toInt ≤ (0#32).toInt
    · have hnil : m0.a = [] := List.eq_nil_of_length_eq_zero (by rw [hlen]; change (BitVec.setWidth 32 s.regs.gpr[1]).toInt ≤ 0 at hle; omega)
      exact way0 c hle (by simp [model, hnil])
    · refine way1 c hle ?_
      rw [end_ptr hle hlen]
      have hpos : 0 < (BitVec.setWidth 32 s.regs.gpr[1]).toInt.toNat := by
        change ¬ (BitVec.setWidth 32 s.regs.gpr[1]).toInt ≤ 0 at hle; omega
      simpa [model] using loop_ok c ((BitVec.setWidth 32 s.regs.gpr[1]).toInt.toNat - 1) 0 0#64 (by omega)
end OpenDoor.sum_pairs_i32
end
