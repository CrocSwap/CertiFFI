/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Route

/-! Index local instructions by elapsed cycles, including the time spent in callees.
All sites along the route use one family of points on the caller's execution. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Timed
open CertiFFI.Card.Walk.Listing CT0Route
set_option autoImplicit false

variable {c : Context} {t : Text} {i j k n : Nat} {p q : Point}

structure Exact (h : Counted c n p q) (cycles : Nat) : Prop where
  steps : h.lock.steps = cycles
  calls : h.calleePC

structure Timed (r : Route c t i j) (p q : Point) (cycles : Nat) where
  input : r.Input p q
  exactTime : Exact (r.build input) cycles

structure Step (c : Context) (t : Text) (k : Nat) (p q : Point) (extra : Nat) where
  pc : At p (c.pc t k)
  inst : Instruction c t k p q
  exactTime : Exact (instruction inst) (1 + extra)

/-- A visit records the elapsed cycles before the instruction and its static index. -/
structure Plan (c : Context) (t : Text) (cost : Nat → Nat) (i j : Nat) where
  route : Route c t i j
  cycles : Nat
  visit : Nat → Nat → Prop
  build (S : Nat → Point) (start : Nat)
    (steps : ∀ age k, visit age k →
      Step c t k (S (start + age)) (S (start + age + (1 + cost k))) (cost k))
    (dest : At (S (start + cycles)) (c.pc t j)) :
    Timed route (S start) (S (start + cycles)) cycles
  source (S : Nat → Point) (start : Nat)
    (pc : ∀ age k, visit age k → At (S (start + age)) (c.pc t k))
    (dest : At (S (start + cycles)) (c.pc t j)) : At (S start) (c.pc t i)

def elapsed (cost : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | a+1 => elapsed cost i a + (1 + cost (i+a))

theorem chainExact (S : Nat → Point) (cost : Nat → Nat) (i l : Nat)
    (h : ∀ a, a < l → Counted c 1 (S a) (S (a+1)))
    (ok : ∀ a ha, Exact (h a ha) (1 + cost (i+a))) :
    Exact (Counted.chain S l h) (elapsed cost i l) := by
  induction l with
  | zero => exact ⟨rfl,trivial⟩
  | succ l ih =>
    have left := ih (fun a ha => h a (Nat.lt_succ_of_lt ha))
      (fun a ha => ok a (Nat.lt_succ_of_lt ha))
    have right := ok l (Nat.lt_succ_self _)
    rw [Counted.chain,elapsed]
    exact ⟨(congrArg (· + _) left.steps).trans (congrArg (_ + ·) right.steps), left.calls,right.calls⟩

theorem spanExact {last : Nat} {ok : check t i last j = true}
    (cost : Nat → Nat) (h : Span c t i last j p q)
    (each : ∀ a ha, Exact (instruction (h.word a ha)) (1 + cost (i+a))) :
    Exact ((span c t i last j ok).build h) (elapsed cost i (last - i+1)) := by
  rcases h with ⟨S,rfl,rfl,pc,dest,word⟩
  exact chainExact (c := c) S cost i (last - i + 1)
    (fun a ha => instruction (word a (by omega))) (fun a ha => each a (by omega))

def segment (c : Context) (t : Text) (cost : Nat → Nat) (i last j : Nat)
    (ok : check t i last j = true := by decide +kernel) : Plan c t cost i j where
  route := span c t i last j ok
  cycles := elapsed cost i (last - i+1)
  visit age k := ∃ a, a ≤ last - i ∧ age = elapsed cost i a ∧ k = i+a
  source S start pc _ := pc 0 i ⟨0,Nat.zero_le _,rfl,rfl⟩
  build S start steps dest := by
    have localStep (a : Nat) (ha : a ≤ last - i) :
        Step c t (i+a) (S (start + elapsed cost i a))
          (S (start + elapsed cost i (a+1))) (cost (i+a)) := by
      rw [elapsed,← Nat.add_assoc]
      exact steps _ _ ⟨a,ha,rfl,rfl⟩
    let h : Span c t i last j (S start) (S (start + elapsed cost i (last - i+1))) :=
      ⟨fun a => S (start + elapsed cost i a), rfl, rfl,
        fun a ha => (localStep a ha).pc,dest,fun a ha => (localStep a ha).inst⟩
    exact ⟨h,spanExact (ok := ok) cost h (fun a ha => (localStep a ha).exactTime)⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Timed
end
