module
public import OpenDoor.sum_i32_signed.Memory
@[expose] public noncomputable section
namespace OpenDoor.sum_i32_signed
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std

/-- Sum of the sign-extended 32-bit elements of `a` (0 if `n ≤ 0`). -/
def model (m : Mem) (_n : BitVec 32) : BitVec 64 :=
  m.a.foldl (fun acc x => acc + BitVec.signExtend 64 x) 0#64

private theorem sxtw_eq_ofNat {w : BitVec 32} (h : 0 ≤ w.toInt) :
    BitVec.signExtend 64 w = BitVec.ofNat 64 w.toInt.toNat := by
  have hlt : w.toNat < 2 ^ 31 := by
    have := w.isLt; rw [BitVec.toInt_eq_toNat_cond] at h; split at h <;> omega
  have hmsb : w.msb = false := by rw [BitVec.msb_eq_decide]; simp; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega), Int.toNat_natCast]

private theorem end_ptr_eq (s : State) {w : BitVec 32} (h : 0 ≤ w.toInt) :
    itemAt s aArray 0 + ((BitVec.signExtend 64 w) <<< (2 : Nat)) = itemAt s aArray w.toInt.toNat := by
  simp only [itemAt, Nat.mul_zero]
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, sxtw_eq_ofNat h]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have hlt : w.toInt.toNat < 2 ^ 31 := by
    have := w.isLt; rw [BitVec.toInt_eq_toNat_cond] at h ⊢; split at h <;> omega
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : w.toInt.toNat < 2 ^ 64)]
  rw [Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : w.toInt.toNat * 2 ^ 2 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 4 * w.toInt.toNat < 2 ^ 64)]
  omega

private theorem itemAt_ne_of_lt (s : State) {i n : Nat} (hi : i < n) (hn : n < 2 ^ 31) :
    itemAt s aArray i ≠ itemAt s aArray n := by
  intro heq
  simp only [itemAt] at heq
  have hsub : BitVec.ofNat 64 (4 * i) = BitVec.ofNat 64 (4 * n) := by
    have := congrArg (· - aArray.place.address s) heq
    simpa [BitVec.add_comm, BitVec.add_sub_cancel] using this
  have hnat := congrArg BitVec.toNat hsub
  simp only [BitVec.toNat_ofNat] at hnat
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  omega

private theorem foldl_drop_step (xs : List (BitVec 32)) (i : Nat) (hi : i < xs.length) (acc : BitVec 64) :
    (xs.drop i).foldl (fun a x => a + BitVec.signExtend 64 x) acc =
      (xs.drop (i + 1)).foldl (fun a x => a + BitVec.signExtend 64 x) (acc + BitVec.signExtend 64 xs[i]) := by
  rw [List.drop_eq_getElem_cons hi, List.foldl_cons]

private theorem loop_ok {plan : AccessPlan} {E : Env} {s : State} {m0 : Mem} (c : Ctx plan E s m0)
    (hlen_lt : m0.a.length < 2 ^ 31) :
    ∀ (rem : Nat) (i : Nat) (acc : BitVec 64),
      rem + i = m0.a.length → 0 < rem →
      From5 plan E s m0 ((m0.a.drop i).foldl (fun a x => a + BitVec.signExtend 64 x) acc)
        m0 acc i (itemAt s aArray m0.a.length) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ hpos; omega
  | succ rem ih =>
    intro i acc hsum _
    have hi : i < m0.a.length := by omega
    cases rem with
    | zero =>
      have heq : i + 1 = m0.a.length := by omega
      refine way3 c hi (by rw [heq]) ?_
      rw [foldl_drop_step m0.a i hi acc, heq, List.drop_length, List.foldl_nil]
    | succ rem' =>
      have hne : itemAt s aArray (i + 1) ≠ itemAt s aArray m0.a.length :=
        itemAt_ne_of_lt s (by omega) hlen_lt
      refine way2 c hi hne ?_
      rw [foldl_drop_step m0.a i hi acc]
      exact ih (i + 1) (acc + BitVec.signExtend 64 m0.a[i]) (by omega) (by omega)

theorem result : Works code [] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove_at fun {_ _ s m0} c => by
    let n := BitVec.setWidth 32 s.regs.gpr[1]
    have hlen : m0.a.length = n.toInt.toNat := c.a_count
    by_cases hle : n.toInt ≤ (0#32).toInt
    · have hnil : m0.a = [] := List.eq_nil_of_length_eq_zero (by change n.toInt ≤ 0 at hle; omega)
      exact way0 c hle (by simp [model, hnil])
    · have hpos : 0 < n.toInt := by change ¬ n.toInt ≤ 0 at hle; omega
      have hlt_n : n.toInt < 2 ^ 31 := by
        have := n.isLt; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
      have hlen_lt : m0.a.length < 2 ^ 31 := by rw [hlen]; omega
      refine way1 c hle ?_
      rw [end_ptr_eq s (w := n) (by omega), ← hlen]
      have h := loop_ok c hlen_lt m0.a.length 0 0#64 (by omega) (by omega)
      simpa [model, List.drop_zero] using h
end OpenDoor.sum_i32_signed
end
