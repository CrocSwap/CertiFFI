module
public import OpenDoor.limits.Memory
public import OpenDoor.restart.Proof
@[expose] public noncomputable section
namespace OpenDoor.limits
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- With n = 0 nothing happens. Otherwise the meter starts again at 0, and the result is `start` and n times the limit. -/
def model (m : Mem) (n start : BitVec 64) : BitVec 64 × Mem :=
  if n = 0 then (start, m) else (start + n * m.c.limit.setWidth 64, { m with c := { m.c with used := 0, rounds := 0 } })
/-- In front of a round, with k more behind it: i rounds are done, the sum is t. -/
theorem round {plan : AccessPlan} {E : Env} {s : State} {m0 : Mem} (c : Ctx plan E s m0) (n : BitVec 64) : ∀ (k : Nat) (m : Mem) (i t : BitVec 64),
    (n - i - 1).toNat = k → From11 plan E s m0 (t + (n - i) * m.c.limit.setWidth 64, { m with c := { m.c with used := 0, rounds := 0 } }) m i t n := by
  intro k
  induction k with
  | zero =>
    intro m i t h
    have e : n - i = 1#64 := by bv_omega
    exact call11 c OpenDoor.restart.result (way3 c (by bv_omega) (by rw [e, BitVec.one_mul]; rfl))
  | succ k ih =>
    intro m i t h
    refine call11 c OpenDoor.restart.result (way2 c (by bv_omega) ?_)
    have next := ih (OpenDoor.limits.model m 1 0).2 (i + 1#64) (t + m.c.limit.setWidth 64) (by bv_omega)
    have e : t + m.c.limit.setWidth 64 + (n - (i + 1#64)) * m.c.limit.setWidth 64 = t + (n - i) * m.c.limit.setWidth 64 := by
      have : n - i = (n - (i + 1#64)) + 1#64 := by bv_omega
      rw [this, BitVec.add_mul, BitVec.one_mul, BitVec.add_assoc, BitVec.add_comm (m.c.limit.setWidth 64)]
    have same : (OpenDoor.limits.model m 1 0).2.c.limit = m.c.limit := rfl
    rw [same, e] at next
    exact next
theorem result : Works code [OpenDoor.restart.code] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 48) none (value model) :=
  prove fun {_ _ _ m0} c n start => by
    by_cases none : n = 0#64
    · exact way0 c none (by simp [model, none])
    · refine way1 c none ?_
      have := round c n _ m0 0#64 start rfl
      simpa [model, none] using this
end OpenDoor.limits
end
