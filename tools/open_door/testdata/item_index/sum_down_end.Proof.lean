module
public import OpenDoor.sum_down_end.Memory
@[expose] public noncomputable section
namespace OpenDoor.sum_down_end
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std

/-- Sum of all elements of `a` (0 if `n ≤ 0`). -/
def model (m : Mem) (_n : BitVec 32) : BitVec 64 :=
  m.a.foldl (· + ·) 0#64

private theorem sxtw_toNat {w : BitVec 32} (h : 0 ≤ w.toInt) :
    (BitVec.signExtend 64 w).toNat = w.toInt.toNat := by
  have hlt : w.toNat < 2 ^ 31 := by
    have := w.isLt; rw [BitVec.toInt_eq_toNat_cond] at h; split at h <;> omega
  have hmsb : w.msb = false := by rw [BitVec.msb_eq_decide]; simp; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : w.toNat < 2 ^ 64), BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega)]
  exact (Int.toNat_natCast _).symm

private theorem foldl_add_shift : ∀ (ys : List (BitVec 64)) (a b : BitVec 64),
    ys.foldl (· + ·) (a + b) = a + ys.foldl (· + ·) b
  | [], _, _ => rfl
  | y :: ys, a, b => by
    simp only [List.foldl_cons, BitVec.add_assoc]
    exact foldl_add_shift ys a (b + y)

private theorem foldl_take_step : ∀ (xs : List (BitVec 64)) (k : Nat) (hk : k < xs.length) (acc : BitVec 64),
    (xs.take (k + 1)).foldl (· + ·) 0#64 + acc = (xs.take k).foldl (· + ·) 0#64 + (acc + xs[k])
  | [], _, hk, _ => by simp at hk
  | x :: _, 0, _, acc => by simp [BitVec.zero_add, BitVec.add_comm]
  | x :: xs, k + 1, hk, acc => by
    simp only [List.take_succ_cons, List.foldl_cons, List.getElem_cons_succ, BitVec.zero_add]
    rw [← BitVec.add_zero x, foldl_add_shift, foldl_add_shift, BitVec.add_assoc, BitVec.add_assoc]
    exact congrArg (x + ·) (foldl_take_step xs k (by simp only [List.length_cons] at hk; omega) acc)

private theorem loop_ok {plan : AccessPlan} {E : Env} {s : State} {m0 : Mem} (c : Ctx plan E s m0) :
    ∀ (k : Nat) (acc : BitVec 64), 1 ≤ k → k ≤ m0.a.length →
      From7 plan E s m0 ((m0.a.take k).foldl (· + ·) 0#64 + acc) m0 acc k := by
  intro k
  induction k with
  | zero => intro _ h1 _; omega
  | succ k ih =>
    intro acc _ hle
    have hlt : k < m0.a.length := by omega
    cases k with
    | zero =>
      refine way3 c ⟨by omega, by omega⟩ rfl ?_
      rw [foldl_take_step m0.a 0 hlt acc, List.take_zero, List.foldl_nil, BitVec.zero_add]
    | succ k' =>
      refine way2 c ⟨by omega, by omega⟩ (by omega) ?_
      rw [foldl_take_step m0.a (k' + 1) hlt acc]
      exact ih (acc + m0.a[k' + 1]) (by omega) (by omega)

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
      refine way1 c hle ?_
      rw [hsx]
      have h := loop_ok c m0.a.length 0#64 (by omega) (Nat.le_refl _)
      simpa [model, List.take_of_length_le (Nat.le_refl _), BitVec.add_zero] using h
end OpenDoor.sum_down_end
end
