import OpenDoor.fill.Memory

/-! `fill` writes the 8 bytes of x, the lowest first, at every load address. -/
noncomputable section
namespace OpenDoor.fill
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
set_option autoImplicit false

/-- Byte `i` of x, as the code computes it. -/
def part (x : BitVec 64) (i : Nat) : BitVec 8 := (x >>> (8 * i)).setWidth 8
def parts8 (x : BitVec 64) (n : Nat) : List (BitVec 8) := (List.range n).map (part x)
def model (_ : Mem) (x : BitVec 64) : Mem := { b := parts8 x 8 }

theorem step (x : BitVec 64) {i : Nat} (hi : i < 8) :
    parts8 x i ++ [BitVec.setWidth 8 (x >>> (BitVec.toNat (BitVec.setWidth 64 ((BitVec.setWidth 32 (BitVec.ofNat 64 i)) <<< (3 : Nat))) % 64))] = parts8 x (i + 1) := by
  have e : BitVec.toNat (BitVec.setWidth 64 ((BitVec.setWidth 32 (BitVec.ofNat 64 i)) <<< (3 : Nat))) % 64 = 8 * i := by
    have : ∀ i : Fin 8, BitVec.toNat (BitVec.setWidth 64 ((BitVec.setWidth 32 (BitVec.ofNat 64 i.val)) <<< (3 : Nat))) % 64 = 8 * i.val := by decide +kernel
    exact this ⟨i, hi⟩
  rw [e, parts8, parts8, List.range_succ, List.map_append]
  rfl

theorem rounds {base : BitVec 64} {plan : AccessPlan} {E : Env} {s : State} {m0 : Mem} (c : Ctx (base := base) plan E s m0) (x : BitVec 64) :
    ∀ n i : Nat, i + n = 7 → From2 (base := base) plan E s m0 (model m0 x) m0 x (BitVec.ofNat 64 i) (parts8 x i) := by
  have len : ∀ i, (parts8 x i).length = i := fun i => by simp [parts8]
  have eight := c.call.b_count
  intro n
  induction n with
  | zero =>
    intro i hi
    obtain rfl : i = 7 := by omega
    exact way2 c (by rw [len]; rfl) (by rw [eight]; decide) (by decide) (by rw [step x (by decide), len, eight]) (by rw [step x (by decide)]; rfl)
  | succ n ih =>
    intro i hi
    have small : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat]; omega
    refine way1 c (by rw [len, small]) (by rw [eight, small]; omega) ?_ ?_
    · intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      omega
    · rw [step x (by omega), ← BitVec.ofNat_add]
      exact ih (i + 1) (by omega)

theorem result (base : BitVec 64) : Works (code base) [] blocks arrays [] [] false 18 (.void) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove (base := base) fun c _ => way0 c (rounds c _ 7 0 rfl)

end OpenDoor.fill
end
#print axioms OpenDoor.fill.result
