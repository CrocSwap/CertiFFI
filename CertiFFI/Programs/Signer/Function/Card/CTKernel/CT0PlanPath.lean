/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TimedLoop

/-! A path records the chosen successor and the child duration at each visit.
The caller's predicate can depend on both elapsed time and listing position.
Two occurrences of the same BL may invoke different public child paths. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Plan
open CertiFFI.Card.Walk.Listing CT0Route CT0Timed
set_option autoImplicit false

variable {c : Context} {t : Text} {i j k : Nat}

def ordinary : Flow Int → Bool
  | .call _ _ => false
  | _ => true

def charge (t : Text) (cost : Nat → Nat) (x : Nat) :=
  if ordinary (t.flow x) then 0 else cost x

structure Path (c : Context) (t : Text) (i j : Nat) where
  route : Route c t i j
  cycles : Nat
  visit : Nat → Nat → Nat → Nat → Prop
  edge : ∀ age x y n, visit age x y n → x < t.count ∧ follows t x y = true ∧ (ordinary (t.flow x) = true → n = 0)
  build (S : Nat → Nat → Point) (s : Nat)
    (steps : ∀ age x y n, visit age x y n →
      Step c t x (S (s + age) x) (S (s + age + (1+n)) y) n)
    (dest : At (S (s + cycles) j) (c.pc t j)) :
    Timed route (S s i) (S (s + cycles) j) cycles
  source (S : Nat → Nat → Point) (s : Nat)
    (pc : ∀ age x y n, visit age x y n → At (S (s + age) x) (c.pc t x))
    (dest : At (S (s + cycles) j) (c.pc t j)) : At (S s i) (c.pc t i)

def index (i last j a : Nat) := if a ≤ last - i then i+a else j

def block (c : Context) (t : Text) (cost : Nat → Nat) (i last j : Nat)
    (ok : check t i last j = true := by decide +kernel) : Path c t i j where
  route := span c t i last j ok
  cycles := elapsed (charge t cost) i (last - i + 1)
  visit age x y n := ∃ a, a ≤ last - i ∧ age = elapsed (charge t cost) i a ∧
    x = i+a ∧ y = index i last j (a+1) ∧ n = charge t cost x
  edge := by
    rintro _ _ _ _ ⟨a,ha,rfl,rfl,rfl,rfl⟩
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨le,lt⟩,inside⟩,final⟩ := ok
    refine ⟨by omega,?_,fun h => by simp [charge,h]⟩
    unfold index
    split
    · rw [← Nat.add_assoc]
      exact List.all_eq_true.mp inside a (List.mem_range.mpr (by omega))
    · rwa [show i + a = last by omega]
  source S s pc _ := pc 0 i (index i last j 1) (charge t cost i) ⟨0,Nat.zero_le _,rfl,rfl,rfl,rfl⟩
  build S s steps dest := by
    let P := fun a => S (s + elapsed (charge t cost) i a) (index i last j a)
    have localStep (a : Nat) (ha : a ≤ last - i) :
        Step c t (i+a) (P a) (P (a+1)) (charge t cost (i+a)) := by
      unfold P
      rw [show index i last j a = i+a from ite_eq_left ha,elapsed,← Nat.add_assoc]
      exact steps _ _ _ _ ⟨a,ha,rfl,rfl,rfl,rfl⟩
    let h : Span c t i last j (S s i) (S (s + elapsed (charge t cost) i (last - i+1)) j) :=
      ⟨P,by simp [P,index,elapsed],by unfold P index; rw [ite_eq_right (by omega)],
        fun a ha => (localStep a ha).pc,dest,fun a ha => (localStep a ha).inst⟩
    exact ⟨h,spanExact (ok := ok) (charge t cost) h (fun a ha => (localStep a ha).exactTime)⟩

def Path.seq (a : Path c t i j) (b : Path c t j k) : Path c t i k where
  route := a.route.seq b.route
  cycles := a.cycles + b.cycles
  visit age x y n := a.visit age x y n ∨ ∃ d, b.visit d x y n ∧ age = a.cycles + d
  edge := by
    rintro _ _ _ _ (h | ⟨d,h,_⟩)
    · exact a.edge _ _ _ _ h
    · exact b.edge _ _ _ _ h
  source S s pc dest := by
    rw [← Nat.add_assoc] at dest
    refine a.source S s (fun d x y n h => pc d x y n (.inl h)) (b.source S _ ?_ dest)
    intro d x y n h
    rw [Nat.add_assoc]
    exact pc _ _ _ _ (.inr ⟨d,h,rfl⟩)
  build S s steps dest := by
    rw [← Nat.add_assoc] at dest ⊢
    have mid := b.source S (s + a.cycles) (by
      intro d x y n h
      rw [Nat.add_assoc]
      exact (steps _ _ _ _ (.inr ⟨d,h,rfl⟩)).pc) dest
    refine (a.build S s (fun d x y n h => steps d x y n (.inl h)) mid).join (b.build S _ ?_ dest)
    intro d x y n h
    rw [Nat.add_assoc s]
    exact steps _ _ _ _ (.inr ⟨d,h,rfl⟩)

theorem pathLoopPC (a : Path c t i i) (l : Nat) (S : Nat → Nat → Point) (s : Nat)
    (pc : ∀ d, d < l → ∀ b x y n, a.visit b x y n → At (S (s + d * a.cycles + b) x) (c.pc t x))
    (dest : At (S (s + l * a.cycles) i) (c.pc t i)) :
    ∀ k, k ≤ l → At (S (s + (l - k) * a.cycles) i) (c.pc t i) := by
  intro k hk
  induction k with
  | zero => exact dest
  | succ k ih =>
    have endPC := ih (by omega)
    rw [show l - k = (l - (k+1)) + 1 by omega,Nat.succ_mul,← Nat.add_assoc] at endPC
    exact a.source S _ (pc _ (by omega)) endPC

def Path.loop (a : Path c t i i) (l : Nat) : Path c t i i where
  route := a.route.loop l
  cycles := l * a.cycles
  visit age x y n := ∃ d b, d < l ∧ a.visit b x y n ∧ age = d * a.cycles + b
  edge := by
    rintro _ _ _ _ ⟨_,_,_,h,_⟩
    exact a.edge _ _ _ _ h
  source S s pc dest := by
    have h := pathLoopPC a l S s (by
      intro d hd b x y n v
      rw [Nat.add_assoc]
      exact pc _ _ _ _ ⟨d,b,hd,v,rfl⟩) dest l (Nat.le_refl l)
    simpa using h
  build S s steps dest := by
    let P := fun k => S (s + (l - k) * a.cycles) i
    have pc : ∀ k, k ≤ l → At (P k) (c.pc t i) := by
      refine pathLoopPC a l S s ?_ dest
      intro d hd b x y n h
      rw [Nat.add_assoc]
      exact (steps _ _ _ _ ⟨d,b,hd,h,rfl⟩).pc
    have body (k : Nat) (hk : k < l) : Timed a.route (P (k+1)) (P k) a.cycles := by
      have endPC := pc k (by omega)
      unfold P at endPC ⊢
      rw [show l - k = (l - (k+1)) + 1 by omega,Nat.succ_mul,← Nat.add_assoc] at endPC ⊢
      refine a.build S _ ?_ endPC
      intro b x y n h
      rw [Nat.add_assoc s]
      exact steps _ _ _ _ ⟨l - (k+1),b,by omega,h,rfl⟩
    let u : Iterations a.route l (S s i) (S (s + l * a.cycles) i) :=
      ⟨P,by simp [P],rfl,fun k hk => (body k hk).input⟩
    exact ⟨u,iterationExact u (fun k hk => (body k hk).exactTime)⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Plan
end
