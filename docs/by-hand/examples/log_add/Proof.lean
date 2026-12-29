module
public import OpenDoor.log_add.Memory
@[expose] public noncomputable section
namespace OpenDoor.log_add
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std

def model (m : Mem) (v : BitVec 64) : After := { d := m.d.map (· + v) }

/-- What the function still has to do from element i on. -/
def fromOn (v : BitVec 64) (i : Nat) (xs : List (BitVec 64)) : List (BitVec 64) := xs.take i ++ (xs.drop i).map (· + v)
theorem fromOn_last (v : BitVec 64) (i : Nat) (xs : List (BitVec 64)) (h : i < xs.length) (last : i + 1 = xs.length) :
    fromOn v i xs = xs.set i (xs[i] + v) := by
  unfold fromOn; apply List.ext_getElem <;> grind
theorem fromOn_step (v : BitVec 64) (i : Nat) (xs : List (BitVec 64)) (h : i < xs.length) :
    fromOn v i xs = fromOn v (i + 1) (xs.set i (xs[i] + v)) := by
  unfold fromOn; apply List.ext_getElem <;> grind

/-- The loop: n rounds are left after this one. -/
theorem loop {plan : AccessPlan} {E : Env} {s : State} {m0 : Mem} (c : Ctx plan E s m0) (v : BitVec 64) :
    ∀ (n i : Nat) (m : Mem), m.l = m0.l → i + 1 + n = m.d.length → From4 plan E s m0 { d := fromOn v i m.d } m i v m.d.length
  | 0, i, m, same, left => way3 c (by omega) (by omega) (by omega) (by rw [fromOn_last v i m.d (by omega) (by omega)]) same
  | n + 1, i, m, same, left => way2 c (by omega) (by omega) (by omega) (by
      have next := loop c v n (i + 1) { m with d := m.d.set i (m.d[i] + v) } same (by simp; omega)
      rw [fromOn_step v i m.d (by omega)]
      simpa using next)

theorem result : Works code [] blocks arrays [] [] false 18 (.void) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove fun {_ _ _ m0} c v => by
  have count := c.call.d_count
  by_cases none_ : m0.l.cap = 0#32
  · exact way0 c none_ (by simp [model, List.eq_nil_of_length_eq_zero (count.trans (by rw [none_]; rfl))])
  · have some_ : m0.l.cap.toNat ≠ 0 := fun h => none_ (BitVec.eq_of_toNat_eq h)
    have go := loop c v (m0.d.length - 1) 0 m0 rfl (by omega)
    rw [count] at go
    exact way1 c none_ (by simpa [fromOn, model] using go)
end OpenDoor.log_add
