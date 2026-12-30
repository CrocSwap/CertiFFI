module
public import OpenDoor.sum_u32.Memory
@[expose] public noncomputable section
namespace OpenDoor.sum_u32
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std

/-- Sum of all elements of `a` (0 if `n = 0`). -/
def model (m : Mem) (_n : BitVec 32) : BitVec 64 :=
  m.a.foldl (· + ·) 0#64

private theorem end_ptr {s : State} {m0 : Mem}
    (hlen : m0.a.length = (BitVec.setWidth 32 s.regs.gpr[1]).toNat) :
    itemAt s aArray 0 + (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.gpr[1]) <<< (3 : Nat)) =
      itemAt s aArray m0.a.length := by
  have hn_lt : (BitVec.setWidth 32 s.regs.gpr[1]).toNat < 2 ^ 32 := (BitVec.setWidth 32 s.regs.gpr[1]).isLt
  have hze : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.gpr[1]) = BitVec.ofNat 64 m0.a.length := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, hlen]
  have hsh : BitVec.ofNat 64 m0.a.length <<< (3 : Nat) = BitVec.ofNat 64 (8 * m0.a.length) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  rw [hze, hsh]
  simp only [itemAt, Nat.mul_zero, BitVec.add_zero]

private theorem foldl_drop {xs : List (BitVec 64)} {i : Nat} (hi : i < xs.length) (acc : BitVec 64) :
    (xs.drop i).foldl (· + ·) acc = (xs.drop (i + 1)).foldl (· + ·) (acc + xs[i]) := by
  rw [List.drop_eq_getElem_cons hi, List.foldl_cons]

private theorem loop_ok {plan : AccessPlan} {E : Env} {s : State} {m0 : Mem} (c : Ctx plan E s m0) :
    ∀ (rem i : Nat) (acc : BitVec 64), i + rem + 1 = m0.a.length →
      From5 plan E s m0 ((m0.a.drop i).foldl (· + ·) acc) m0 acc i (itemAt s aArray m0.a.length) := by
  intro rem
  induction rem with
  | zero =>
    intro i acc hi
    have hlt : i < m0.a.length := by omega
    have hlast : i + 1 = m0.a.length := by omega
    refine way3 c hlt (by rw [hlast]) (result := ?_)
    rw [foldl_drop hlt, List.drop_of_length_le (by omega), List.foldl_nil]
  | succ rem ih =>
    intro i acc hi
    have hlt : i < m0.a.length := by omega
    have hne : itemAt s aArray (i + 1) ≠ itemAt s aArray m0.a.length := by
      rw [ne_eq, c.call.a_same (by omega) (Nat.le_refl _)]; omega
    refine way2 c hlt hne ?_
    rw [foldl_drop hlt]
    exact ih (i + 1) (acc + m0.a[i]) (by omega)

theorem result : Works code [] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove_at fun {_ _ s m0} c => by
    have hlen : m0.a.length = (BitVec.setWidth 32 s.regs.gpr[1]).toNat := c.a_count
    by_cases hz : BitVec.setWidth 32 s.regs.gpr[1] = 0#32
    · have hnil : m0.a = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, hz]; rfl)
      exact way0 c hz (by simp [model, hnil])
    · refine way1 c hz ?_
      rw [end_ptr hlen]
      have hpos : 0 < m0.a.length := by
        rw [hlen]
        exact Nat.pos_of_ne_zero fun h => hz (BitVec.eq_of_toNat_eq (by simpa using h))
      simpa [model] using loop_ok c (m0.a.length - 1) 0 0#64 (by omega)
end OpenDoor.sum_u32
end
