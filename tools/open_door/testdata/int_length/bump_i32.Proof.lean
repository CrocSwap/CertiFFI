module
public import OpenDoor.bump_i32.Memory
@[expose] public noncomputable section
namespace OpenDoor.bump_i32
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std

/-- Increment every element of `a` by 1 (unchanged if `n ≤ 0`). -/
def model (m : Mem) (_n : BitVec 32) : Mem :=
  { m with a := m.a.map (· + 1#64) }

private def bumpFrom (xs : List (BitVec 64)) (i : Nat) : List (BitVec 64) :=
  xs.take i ++ (xs.drop i).map (· + 1#64)

private theorem end_ptr {s : State} {m0 : Mem}
    (hpos : ¬ (BitVec.setWidth 32 s.regs.gpr[1]).toInt ≤ (0#32).toInt)
    (hlen : m0.a.length = (BitVec.setWidth 32 s.regs.gpr[1]).toInt.toNat) :
    itemAt s aArray 0 + (BitVec.signExtend 64 (BitVec.setWidth 32 s.regs.gpr[1]) <<< (3 : Nat)) =
      itemAt s aArray m0.a.length := by
  let n := BitVec.setWidth 32 s.regs.gpr[1]
  have hn_pos : 0 < n.toInt := by change ¬ n.toInt ≤ 0 at hpos; omega
  have hn_lt : n.toNat < 2 ^ 31 := by
    have := n.isLt
    rw [BitVec.toInt_eq_toNat_cond] at hn_pos
    split at hn_pos <;> omega
  have hmsb : n.msb = false := by rw [BitVec.msb_eq_decide]; simp; omega
  have hlen' : m0.a.length = n.toInt.toNat := hlen
  have hnat : m0.a.length = n.toNat := by
    rw [hlen', BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega)]
    exact Int.toNat_natCast _
  have hse : BitVec.signExtend 64 n = BitVec.ofNat 64 m0.a.length := by
    rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, hnat, Nat.mod_eq_of_lt (by omega : n.toNat < 2 ^ 64)]
  have hsh : BitVec.ofNat 64 m0.a.length <<< (3 : Nat) = BitVec.ofNat 64 (8 * m0.a.length) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  change itemAt s aArray 0 + (BitVec.signExtend 64 n <<< (3 : Nat)) = itemAt s aArray m0.a.length
  rw [hse, hsh]
  simp only [itemAt, Nat.mul_zero, BitVec.add_zero]

private theorem bumpFrom_step {xs : List (BitVec 64)} {i : Nat} (hi : i < xs.length) :
    bumpFrom (xs.set i (xs[i] + 1#64)) (i + 1) = bumpFrom xs i := by
  apply List.ext_getElem
  · simp [bumpFrom]; omega
  · intro j hj1 hj2
    simp only [bumpFrom, List.getElem_append, List.length_take, List.length_set, List.getElem_take,
      List.getElem_map, List.getElem_drop, List.getElem_set]
    have hm1 : min (i + 1) xs.length = i + 1 := Nat.min_eq_left hi
    have hm2 : min i xs.length = i := Nat.min_eq_left (Nat.le_of_lt hi)
    simp only [hm1, hm2]
    split <;> split <;> split
    all_goals first | omega | rfl | (congr 1; congr 1; omega)

private theorem bumpFrom_last {xs : List (BitVec 64)} {i : Nat} (hi : i + 1 = xs.length) :
    bumpFrom xs i = xs.set i (xs[i] + 1#64) := by
  have hstep := bumpFrom_step (xs := xs) (i := i) (by omega)
  rw [← hstep]
  simp only [bumpFrom]
  rw [List.drop_of_length_le (by simp; omega), List.map_nil, List.append_nil, List.take_of_length_le (by simp; omega)]

private theorem loop_ok {plan : AccessPlan} {E : Env} {s : State} {m0 : Mem} (c : Ctx plan E s m0) :
    ∀ (rem i : Nat) (m : Mem), m.a.length = m0.a.length → i + rem + 1 = m0.a.length →
      From3 plan E s m0 { m with a := bumpFrom m.a i } m i (itemAt s aArray m0.a.length) := by
  intro rem
  induction rem with
  | zero =>
    intro i m hlen hi
    have hlt : i < m.a.length := by omega
    have hlast : i + 1 = m0.a.length := by omega
    refine way3 c hlt (by rw [hlast]) (result := ?_)
    rw [bumpFrom_last (by omega)]
  | succ rem ih =>
    intro i m hlen hi
    have hlt : i < m.a.length := by omega
    have hne : itemAt s aArray (i + 1) ≠ itemAt s aArray m0.a.length := by
      rw [ne_eq, c.call.a_same (by omega) (Nat.le_refl _)]; omega
    refine way2 c hlt hne ?_
    have hnext := ih (i + 1) { m with a := m.a.set i (m.a[i] + 1#64) } (by simp [hlen]) (by omega)
    simpa [bumpFrom_step hlt] using hnext

theorem result : Works code [] blocks arrays [] [] false 18 .void [] allowed (fun _ _ _ => 0) none (value model) :=
  prove_at fun {_ _ s m0} c => by
    have hlen : m0.a.length = (BitVec.setWidth 32 s.regs.gpr[1]).toInt.toNat := c.a_count
    by_cases hle : (BitVec.setWidth 32 s.regs.gpr[1]).toInt ≤ (0#32).toInt
    · have hnil : m0.a = [] := List.eq_nil_of_length_eq_zero (by rw [hlen]; change (BitVec.setWidth 32 s.regs.gpr[1]).toInt ≤ 0 at hle; omega)
      exact way0 c hle (by cases m0; simp only at hnil; simp [model, hnil])
    · refine way1 c hle ?_
      rw [end_ptr hle hlen]
      have hpos : 0 < m0.a.length := by rw [hlen]; change ¬ (BitVec.setWidth 32 s.regs.gpr[1]).toInt ≤ 0 at hle; omega
      have h0 : bumpFrom m0.a 0 = m0.a.map (· + 1#64) := by simp [bumpFrom]
      simpa [model, h0] using loop_ok c (m0.a.length - 1) 0 m0 rfl (by omega)
end OpenDoor.bump_i32
end
