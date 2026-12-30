module
public import OpenDoor.xor_sum_bytes.Memory
@[expose] public noncomputable section
namespace OpenDoor.xor_sum_bytes
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std

/-- Accumulate `a[i] ^^^ b[i]` across matching elements of `a` and `b`. -/
def xorSum : List (BitVec 64) → List (BitVec 64) → BitVec 64 → BitVec 64
  | x :: xs, y :: ys, acc => xorSum xs ys (acc + (x ^^^ y))
  | _, _, acc => acc

/-- Sum of `a[i] ^^^ b[i]` for `0 ≤ i < n` (0 if `n ≤ 0`). -/
def model (m : Mem) (_n : BitVec 64) : BitVec 64 :=
  xorSum m.a m.b 0#64

private theorem xorSum_drop_step (xs ys : List (BitVec 64)) (i : Nat)
    (hx : i < xs.length) (hy : i < ys.length) (acc : BitVec 64) :
    xorSum (xs.drop i) (ys.drop i) acc =
      xorSum (xs.drop (i + 1)) (ys.drop (i + 1)) (acc + (xs[i] ^^^ ys[i])) := by
  rw [List.drop_eq_getElem_cons hx, List.drop_eq_getElem_cons hy, xorSum]

private theorem ofNat_mul8_toNat {k n : Nat} (hk : k ≤ n) (hlow : 8 * n ≤ 2 ^ 55) :
    (BitVec.ofNat 64 (8 * k)).toNat = 8 * k := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

private theorem ofNat_mul8_add8 (k : Nat) :
    BitVec.ofNat 64 (8 * k) + 8#64 = BitVec.ofNat 64 (8 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [← Nat.add_mod, show 8 * k + 8 = 8 * (k + 1) by omega]

private theorem shl3_eq_ofNat_mul8 {x : BitVec 64} {n : Nat}
    (hpos : 0 < x.toInt) (hn : n = x.toInt.toNat) (hlow : 8 * n ≤ 2 ^ 55) :
    x <<< (3 : Nat) = BitVec.ofNat 64 (8 * n) := by
  have hx : x.toNat = n := by
    have := x.isLt
    rw [BitVec.toInt_eq_toNat_cond] at hpos hn
    split at hpos
    · rw [ite_eq_left (by assumption)] at hn; omega
    · omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, hx]
  have hlt : n * 2 ^ 3 < 2 ^ 64 := by omega
  have hlt2 : 8 * n < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt2]
  omega

private theorem loop_ok {plan : AccessPlan} {E : Env} {s : State} {m0 : Mem} (c : Ctx plan E s m0)
    (heq_len : m0.b.length = m0.a.length) (hlow : 8 * m0.a.length ≤ 2 ^ 55) :
    ∀ (rem i : Nat) (acc : BitVec 64),
      rem + i = m0.a.length → 0 < rem →
      From6 plan E s m0 (xorSum (m0.a.drop i) (m0.b.drop i) acc)
        m0 acc (BitVec.ofNat 64 (8 * i)) (BitVec.ofNat 64 (8 * m0.a.length)) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ hpos; omega
  | succ rem ih =>
    intro i acc hsum _
    have hi_a : i < m0.a.length := by omega
    have hi_b : i < m0.b.length := by omega
    have hto : (BitVec.ofNat 64 (8 * i)).toNat = 8 * i := ofNat_mul8_toNat (by omega) hlow
    have hdiv : 8 ∣ (BitVec.ofNat 64 (8 * i)).toNat := by rw [hto]; exact Nat.dvd_mul_right 8 i
    have hq : (BitVec.ofNat 64 (8 * i)).toNat / 8 = i := by rw [hto]; omega
    have hin6 : 8 ∣ (BitVec.ofNat 64 (8 * i)).toNat ∧ (BitVec.ofNat 64 (8 * i)).toNat / 8 < m0.a.length :=
      ⟨hdiv, by rw [hq]; exact hi_a⟩
    have hin7 : 8 ∣ (BitVec.ofNat 64 (8 * i)).toNat ∧ (BitVec.ofNat 64 (8 * i)).toNat / 8 < m0.b.length :=
      ⟨hdiv, by rw [hq]; exact hi_b⟩
    cases rem with
    | zero =>
      have hlast : i + 1 = m0.a.length := by omega
      have hwhen : BitVec.ofNat 64 (8 * m0.a.length) = BitVec.ofNat 64 (8 * i) + 8#64 := by
        rw [ofNat_mul8_add8, hlast]
      refine way3 c hin6 hin7 hwhen ?_
      rw [xorSum_drop_step m0.a m0.b i hi_a hi_b acc, hlast, List.drop_length]
      simp only [xorSum, hq]
    | succ rem' =>
      have hwhen : BitVec.ofNat 64 (8 * m0.a.length) ≠ BitVec.ofNat 64 (8 * i) + 8#64 := by
        rw [ofNat_mul8_add8]
        intro h
        have h1 := congrArg BitVec.toNat h
        rw [ofNat_mul8_toNat (Nat.le_refl _) hlow, ofNat_mul8_toNat (by omega) hlow] at h1
        omega
      refine way2 c hin6 hin7 hwhen ?_
      rw [xorSum_drop_step m0.a m0.b i hi_a hi_b acc, ofNat_mul8_add8]
      simpa only [hq] using ih (i + 1) (acc + (m0.a[i] ^^^ m0.b[i])) (by omega) (by omega)

theorem result : Works code [] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove_at fun {_ _ s m0} c => by
    have hlen_a : m0.a.length = s.regs.gpr[2].toInt.toNat := c.a_count
    have hlen_b : m0.b.length = s.regs.gpr[2].toInt.toNat := c.b_count
    have hlow : 8 * m0.a.length ≤ 2 ^ 55 := by
      have := c.call.a_given.low
      change (aArray.place.address s).toNat + 8 * m0.a.length ≤ 2 ^ 55 at this
      omega
    by_cases hle : s.regs.gpr[2].toInt ≤ (0#64).toInt
    · have hnil : m0.a = [] := List.eq_nil_of_length_eq_zero (by change s.regs.gpr[2].toInt ≤ 0 at hle; omega)
      exact way0 c hle (by simp [model, hnil, xorSum])
    · have hpos : 0 < s.regs.gpr[2].toInt := by change ¬ s.regs.gpr[2].toInt ≤ 0 at hle; omega
      refine way1 c hle ?_
      rw [shl3_eq_ofNat_mul8 hpos hlen_a hlow]
      have h := loop_ok c (by omega) hlow m0.a.length 0 0#64 (by omega) (by omega)
      simpa [model, List.drop_zero] using h
end OpenDoor.xor_sum_bytes
end
