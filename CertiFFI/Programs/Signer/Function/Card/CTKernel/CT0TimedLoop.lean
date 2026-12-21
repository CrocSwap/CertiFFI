/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TimedSpan

/-! Compose elapsed cycle indices through sequences and counted loops. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Timed
open CertiFFI.Card.Walk.Listing CT0Route
open CertiFFI.Card.Walk.RegionRelLoop
set_option autoImplicit false

variable {c : Context} {t : Text} {i j k n m : Nat} {p q r : Point} {cost : Nat → Nat}

def Timed.join {a : Route c t i j} {b : Route c t j k}
    (u : Timed a p q n) (v : Timed b q r m) : Timed (a.seq b) p r (n + m) :=
  ⟨⟨q,u.input,v.input⟩,⟨(congrArg (· + _) u.exactTime.steps).trans
    (congrArg (_ + ·) v.exactTime.steps),u.exactTime.calls,v.exactTime.calls⟩⟩

def Plan.seq (a : Plan c t cost i j) (b : Plan c t cost j k) : Plan c t cost i k where
  route := a.route.seq b.route
  cycles := a.cycles + b.cycles
  visit age x := a.visit age x ∨ ∃ d, b.visit d x ∧ age = a.cycles + d
  source S s pc dest := by
    rw [← Nat.add_assoc] at dest
    refine a.source S s (fun d x h => pc d x (.inl h)) (b.source S _ ?_ dest)
    intro d x h
    rw [Nat.add_assoc]
    exact pc _ _ (.inr ⟨d,h,rfl⟩)
  build S s steps dest := by
    rw [← Nat.add_assoc] at dest ⊢
    have mid := b.source S (s + a.cycles) (by
      intro d x h
      rw [Nat.add_assoc]
      exact (steps _ _ (.inr ⟨d,h,rfl⟩)).pc) dest
    refine (a.build S s (fun d x h => steps d x (.inl h)) mid).join (b.build S _ ?_ dest)
    intro d x h
    rw [Nat.add_assoc s]
    exact steps _ _ (.inr ⟨d,h,rfl⟩)

theorem loopExact (S : Nat → Point) (l : Nat)
    (h : ∀ a, a < l → Counted c n (S (a+1)) (S a))
    (ok : ∀ a ha, Exact (h a ha) m) :
    Exact (Counted.loop S l h) (l * m) := by
  refine ⟨?_,fun a ha => (ok a ha).calls⟩
  change (LockstepCert.loop (fun a => (S a).lab c) l (fun a ha => (h a ha).lock)).steps = _
  induction l with
  | zero => simp [LockstepCert.loop];rfl
  | succ l ih =>
    rw [LockstepCert.loop]
    change (h l _).lock.steps +
      (LockstepCert.loop (fun a => (S a).lab c) l
        (fun a ha => (h a (Nat.lt_succ_of_lt ha)).lock)).steps = _
    rw [(ok l _).steps, ih (fun a ha => h a (Nat.lt_succ_of_lt ha))
      (fun a ha => ok a (Nat.lt_succ_of_lt ha)),Nat.succ_mul,Nat.add_comm]

theorem iterationExact {a : Route c t i i} {l : Nat}
    (h : Iterations a l p q) (ok : ∀ d hd, Exact (a.build (h.body d hd)) m) :
    Exact ((a.loop l).build h) (l * m) := by
  rcases h with ⟨S,rfl,rfl,body⟩
  exact loopExact S l (fun d hd => a.build (body d hd)) ok

theorem loopPC (a : Plan c t cost i i) (l : Nat) (S : Nat → Point) (s : Nat)
    (pc : ∀ d, d < l → ∀ b x, a.visit b x → At (S (s + d * a.cycles + b)) (c.pc t x))
    (dest : At (S (s + l * a.cycles)) (c.pc t i)) :
    ∀ k, k ≤ l → At (S (s + (l - k) * a.cycles)) (c.pc t i) := by
  intro k hk
  induction k with
  | zero => exact dest
  | succ k ih =>
    have endPC := ih (by omega)
    rw [show l - k = (l - (k+1)) + 1 by omega,Nat.succ_mul,← Nat.add_assoc] at endPC
    exact a.source S _ (pc _ (by omega)) endPC

def Plan.loop (a : Plan c t cost i i) (l : Nat) : Plan c t cost i i where
  route := a.route.loop l
  cycles := l * a.cycles
  visit age x := ∃ d b, d < l ∧ a.visit b x ∧ age = d * a.cycles + b
  source S s pc dest := by
    have h := loopPC a l S s (by
      intro d hd b x v
      rw [Nat.add_assoc]
      exact pc _ _ ⟨d,b,hd,v,rfl⟩) dest l (Nat.le_refl l)
    simpa using h
  build S s steps dest := by
    let P := fun k => S (s + (l - k) * a.cycles)
    have pc : ∀ k, k ≤ l → At (P k) (c.pc t i) := by
      refine loopPC a l S s ?_ dest
      intro d hd b x h
      rw [Nat.add_assoc]
      exact (steps _ _ ⟨d,b,hd,h,rfl⟩).pc
    have body (k : Nat) (hk : k < l) : Timed a.route (P (k+1)) (P k) a.cycles := by
      have endPC := pc k (by omega)
      unfold P at endPC ⊢
      rw [show l - k = (l - (k+1)) + 1 by omega,Nat.succ_mul,← Nat.add_assoc] at endPC ⊢
      refine a.build S _ ?_ endPC
      intro b x h
      rw [Nat.add_assoc s]
      exact steps _ _ ⟨l - (k+1),b,by omega,h,rfl⟩
    let u : Iterations a.route l (S s) (S (s + l * a.cycles)) :=
      ⟨P,by simp [P],rfl,fun k hk => (body k hk).input⟩
    exact ⟨u,iterationExact u (fun k hk => (body k hk).exactTime)⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Timed
end
