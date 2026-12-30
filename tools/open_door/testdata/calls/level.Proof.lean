module
public import OpenDoor.level.Memory
@[expose] public noncomputable section
namespace OpenDoor.level
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- All eight elements become `x`. -/
def model (m : Mem) (x : BitVec 64) : Mem :=
  { m with a := List.replicate 8 x }
theorem result : Works code [] blocks arrays [] [] false 18 (.void) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove fun {plan E s m0} c x => by
    have hlen : m0.a.length = 8 := c.call.a_count
    have hrep : ∀ n (v : BitVec 64), List.replicate n v ++ [v] = List.replicate (n + 1) v := by
      intro n v; induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, ih]
    refine way0 c ?_
    have loop : ∀ k i, i + k = 8 → 0 < k →
        From2 plan E s m0 (model m0 x) m0 x (BitVec.ofNat 64 i) (List.replicate i x) := by
      intro k
      induction k with
      | zero => intro _ _ hk; omega
      | succ k ih =>
        intro i hi _
        have hnat : (BitVec.ofNat 64 i).toNat = i := by simp [BitVec.toNat_ofNat]; omega
        have hstep : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
        cases k with
        | zero =>
          refine way2 c (by simp [hnat]) (by omega) (by rw [hstep, show i + 1 = 8 by omega]) (by simp [hlen]; omega) ?_
          rw [hrep, show i + 1 = 8 by omega]; rfl
        | succ k' =>
          have hne : BitVec.ofNat 64 i + 1#64 ≠ 8#64 := by
            rw [hstep]
            intro heq
            have h1 := congrArg BitVec.toNat heq
            simp [BitVec.toNat_ofNat] at h1
            omega
          refine way1 c (by simp [hnat]) (by omega) hne ?_
          rw [hstep, hrep]
          exact ih (i + 1) (by omega) (Nat.succ_pos _)
    exact loop 8 0 rfl (by decide)
end OpenDoor.level
end
