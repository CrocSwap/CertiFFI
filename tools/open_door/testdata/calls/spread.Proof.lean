module
public import OpenDoor.spread.Memory
@[expose] public noncomputable section
namespace OpenDoor.spread
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- Every element becomes `x`. -/
def model (m : Mem) (_ x : BitVec 64) : Mem :=
  { m with a := List.replicate m.a.length x }
theorem result : Works code [] blocks arrays [] [] false 18 (.void) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove_at fun {plan E s m0} c => by
    have hlen := c.a_count
    have hrep : ∀ n (v : BitVec 64), List.replicate n v ++ [v] = List.replicate (n + 1) v := by
      intro n v; induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, ih]
    by_cases hz : s.regs.gpr[1] = 0#64
    · have h0 : m0.a.length = 0 := hlen.trans (by rw [hz]; rfl)
      exact way0 c hz h0.symm (by simp [model, h0])
    · have hpos : 0 < m0.a.length := by
        have hnz : s.regs.gpr[1].toNat ≠ 0 := fun e => hz (BitVec.eq_of_toNat_eq e)
        omega
      refine way1 c hz ?_
      rw [← hlen]
      have loop : ∀ k i, i + k = m0.a.length → 0 < k →
          From2 plan E s m0 (model m0 s.regs.gpr[1] s.regs.gpr[2]) m0 i m0.a.length s.regs.gpr[2] (List.replicate i s.regs.gpr[2]) := by
        intro k
        induction k with
        | zero => intro _ _ hk; omega
        | succ k ih =>
          intro i hi _
          cases k with
          | zero =>
            refine way3 c (by simp) (by omega) (Nat.le_refl _) (by omega) (by simp; omega) ?_
            rw [hrep, show i + 1 = m0.a.length by omega]; rfl
          | succ k' =>
            refine way2 c (by simp) (by omega) (Nat.le_refl _) (by omega) ?_
            rw [hrep]
            exact ih (i + 1) (by omega) (Nat.succ_pos _)
      exact loop m0.a.length 0 (Nat.zero_add _) hpos
end OpenDoor.spread
end
