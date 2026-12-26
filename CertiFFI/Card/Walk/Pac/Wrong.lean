/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3Pac.Body
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.C2
public import CertiFFI.Card.Bridge.Release.Instruction.Translation.TreeDisjoint
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
public import IsaWitness.Base.Tools.InputDecide
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.Release.Export.SveV1.Step
public import IsaWitness.Release.Export.WalkCongr
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3Pac.Prefix
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.Leak.Walk.Regime
public import CertiFFI.Card.Walk.OpStepNop
public import IsaWitness.Release.Export.UserSveReached
public import IsaWitness.ModelIface.Step.Export.UserPacFail
public import OSWitness.Standard.V1CallLinuxDefs
public import IsaWitness.ModelIface.Arch.Export.S3PacWpDet
public import CertiFFI.Card.Walk.Pac.Signed

/-! What the check does with an address that was changed. It is not a promise that every change is caught.

What a failed check does depends on the chip. With FEAT_FPAC the check raises an exception. Without it the program goes on
after the check with an address whose upper bits are wrong; that the return then fails is not proved here. -/
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ## The wrong case: what AUTIASP does with a changed address -/
namespace CertiFFI.Card.Walk.Pac
set_option autoImplicit false
set_option linter.unusedSectionVars false
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.ModelIface.Step.S3Pac
variable [IsaWitness.ModelIface.Step.StepFacts]

/-- Whenever `m` ends normally from `s`, the value has property `P`. An exception is allowed. -/
def Gives {α : Type} (m : SailM α) (s : State) (P : α → Prop) : Prop := ∀ v u, m s = .ok v u → P v
theorem gives_run {α β : Type} {m : SailM α} {f : α → SailM β} {s t : State} {v : α} {P : β → Prop} (h : m s = .ok v t)
    (k : Gives (f v) t P) : Gives (m >>= f) s P := by
  intro w u r
  simp only [Bind.bind, EStateM.bind, h] at r
  exact k w u r
theorem gives_any {α β : Type} {m : SailM α} {f : α → SailM β} {s : State} {P : β → Prop}
    (k : ∀ v t, Gives (f v) t P) : Gives (m >>= f) s P := by
  intro w u r
  simp only [Bind.bind, EStateM.bind] at r
  split at r
  · exact k _ _ w u r
  · cases r
theorem gives_pure {α : Type} {v : α} {s : State} {P : α → Prop} (h : P v) : Gives (pure v : SailM α) s P := by
  intro w u r; cases r; exact h

/-- The address without its signature bits. -/
def bare (n : Nat) (tb : Bool) (x : BitVec 64) : BitVec 64 := x &&& ~~~(fieldMask n tb)
theorem bit_bare (n : Nat) (tb : Bool) (x : BitVec 64) (i : Nat) (h : i < 64) :
    (bare n tb x).getLsbD i = (x.getLsbD i && !field n tb i) := by
  simp only [bare, BitVec.getLsbD_and, BitVec.getLsbD_not, bit_mask n tb i h, h, decide_true, Bool.true_and]
theorem field_low {n : Nat} {tb : Bool} {i : Nat} (l2 : n ≤ 52) (h : i < n) : field n tb i = false := by
  have a : ¬ n ≤ i := by omega
  have b : ¬ 56 ≤ i := by omega
  simp [field, a, b]
theorem field_mid {n : Nat} {tb : Bool} {i : Nat} (a : n ≤ i) (b : i ≤ 54) : field n tb i = true := by simp [field, a, b]
theorem field_top {n : Nat} {tb : Bool} {i : Nat} (a : 56 ≤ i) (b : i < 64) : field n tb i = !tb := by
  have c : ¬ i ≤ 54 := by omega
  have d : i ≤ 63 := by omega
  simp [field, a, c, d]
theorem field_55 {n : Nat} {tb : Bool} : field n tb 55 = false := by simp [field]

theorem bare64 {n : Nat} (l1 : 16 ≤ n) (l2 : n ≤ 52) (x : BitVec 64) (x55 : x.getLsbD 55 = false) :
    (Sail.BitVec.castWidth (Sail.BitVec.extractLsb (Sail.BitVec.replicateBits (0#1) 64) (Sail.Int.toNatChecked ((64 : Int) - n - 1)) 0 +++
      Sail.BitVec.extractLsb x (Sail.Int.toNatChecked ((n : Int) - 1)) 0) : BitVec 64) = bare n false x := by
  refine plain64 l1 l2 x _ (fun i h => ?_) fun i h => ?_
  · by_cases q : i < 64
    · rw [bit_bare _ _ _ _ q]
      have reg : i ≤ 54 ∨ i = 55 ∨ 56 ≤ i := by omega
      rcases reg with r | r | r
      · rw [field_mid h r]; simp
      · subst r; rw [x55]; rfl
      · rw [field_top r q]; simp
    · exact BitVec.getLsbD_of_ge _ _ (by omega)
  · rw [bit_bare _ _ _ _ (by omega), field_low l2 h]; simp
theorem bare56 {n : Nat} (l1 : 16 ≤ n) (l2 : n ≤ 52) (x : BitVec 64) (x55 : x.getLsbD 55 = false) :
    (Sail.BitVec.castWidth (Sail.BitVec.extractLsb x 63 56 +++ Sail.BitVec.extractLsb (Sail.BitVec.replicateBits (0#1) 64) (Sail.Int.toNatChecked ((56 : Int) - n - 1)) 0 +++
      Sail.BitVec.extractLsb x (Sail.Int.toNatChecked ((n : Int) - 1)) 0) : BitVec 64) = bare n true x := by
  bitwise l1 l2 i hi
  rw [bit_bare _ _ _ _ hi]
  have reg : i < n ∨ (n ≤ i ∧ i ≤ 54) ∨ i = 55 ∨ 56 ≤ i := by omega
  rcases reg with q | q | q | q
  · rw [ite_eq_left (by omega), decide_eq_true (by omega : i ≤ n - 1 - 0), field_low l2 q, Nat.zero_add]; simp
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), field_mid q.1 q.2]; simp
  · subst q; rw [ite_eq_right (by omega), ite_eq_left (by omega), x55]; simp
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), field_top q hi, show 56 + (i - (n - 1 - 0 + 1) - (55 - n - 0 + 1)) = i by omega,
      decide_eq_true (by omega : i - (n - 1 - 0 + 1) - (55 - n - 0 + 1) ≤ 63 - 56)]; simp

/-- The value that the newer check computes, as bits. -/
theorem xor_mid {n : Nat} (l1 : 16 ≤ n) (l2 : n ≤ 52) (x m : BitVec 64) (i : Nat) (hi : i < 64) :
    (Sail.BitVec.castWidth (Sail.BitVec.updateSubrange x 54 (Sail.Int.toNatChecked (n : Int))
      (Sail.BitVec.castWidth ((Sail.BitVec.castWidth (m := Sail.Int.toNatChecked ((54 : Int) - n + 1)) (Sail.BitVec.extractLsb x 54 (Sail.Int.toNatChecked (n : Int)))) ^^^
        (Sail.BitVec.castWidth (Sail.BitVec.extractLsb m 54 (Sail.Int.toNatChecked (n : Int))))))) : BitVec 64).getLsbD i =
      (x.getLsbD i ^^ (field n true i && m.getLsbD i)) := by
  simp (disch := first | assumption | omega | (simp only [c54 l2, nat_checked]; omega)) only
    [bit_cast, bit_part, bit_put, BitVec.getLsbD_xor, c54 l2, nat_checked]
  by_cases q : n ≤ i ∧ i ≤ 54
  · have a : i - n ≤ 54 - n := by omega
    rw [ite_eq_left q, show n + (i - n) = i by omega, field_mid q.1 q.2]; simp [a]
  · have : field n true i = false := by
      simp only [field, Bool.not_true, Bool.false_and, Bool.or_false, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [ite_eq_right q, this]; simp
theorem xor_top {n : Nat} (v x m : BitVec 64) (vb : ∀ i, i < 64 → v.getLsbD i = (x.getLsbD i ^^ (field n true i && m.getLsbD i)))
    (i : Nat) (hi : i < 64) :
    (Sail.BitVec.updateSubrange v 63 56 (Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb v 63 56) ^^^
      Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb m 63 56))).getLsbD i =
      (x.getLsbD i ^^ (field n false i && m.getLsbD i)) := by
  rw [bit_put _ _ _ _ _ (by omega) hi, BitVec.getLsbD_xor, bit_cast rfl, bit_cast rfl, bit_part, bit_part]
  by_cases q : 56 ≤ i ∧ i ≤ 63
  · have a : i - 56 ≤ 63 - 56 := by omega
    rw [ite_eq_left q, show 56 + (i - 56) = i by omega, vb i hi, field_top q.1 hi, field_top q.1 hi]; simp [a]
  · rw [ite_eq_right q, vb i hi]
    have : field n true i = field n false i := by
      have : ¬ 56 ≤ i := by omega
      simp [field, this]
    rw [this]

/-- From the bits: a clean result was signed for itself. -/
theorem clean_signed {n : Nat} {tb : Bool} (l2 : n ≤ 52) {x v y : BitVec 64} {K : BitVec 128} (x55 : x.getLsbD 55 = false)
    (vb : ∀ i, i < 64 → v.getLsbD i = (x.getLsbD i ^^ (field n tb i && (mac (bare n tb x) y K).getLsbD i)))
    (user : ∀ i, n ≤ i → v.getLsbD i = false) : x = signed n tb v y K := by
  have e : bare n tb x = v := by
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    rw [bit_bare _ _ _ _ hi]
    cases h : field n tb i
    · rw [vb i hi, h]; simp
    · have : n ≤ i := by
        by_cases q : i < n
        · rw [field_low l2 q] at h; cases h
        · omega
      rw [user i this]; simp
  rw [e] at vb
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [bit_signed _ _ _ _ _ _ hi, vb i hi]
  cases x.getLsbD i <;> cases (field n tb i && (mac v y K).getLsbD i) <;> rfl

theorem gives_mac {β : Type} {t s : State} {n : Nat} {tb : Bool} (L : Layout t n tb) (h : SameS t s) {y : BitVec 64}
    {K : BitVec 128} {z p : BitVec 64} {P : β → Prop} {f : BitVec 64 → SailM β} (e : z = p)
    (k : ∀ u, Gives (f (mac p y K)) u P) :
    Gives (ComputePAC z y (Sail.BitVec.extractLsb K 127 64) (Sail.BitVec.extractLsb K 63 0) false >>= f) s P := by
  subst e
  obtain ⟨u, r, -⟩ := mac_run z y K s (by rw [h.1]; exact L.imp) (by rw [h.1]; exact L.q3)
  exact gives_run r (k u)

/-- Older check: equal fields mean that the address carries the algorithm's value. -/
theorem mid_bits {n : Nat} (l1 : 16 ≤ n) (l2 : n ≤ 52) {x m : BitVec 64}
    (e : (Sail.BitVec.castWidth (m := Sail.Int.toNatChecked ((54 : Int) - n + 1)) (Sail.BitVec.extractLsb m 54 (Sail.Int.toNatChecked (n : Int)))) =
      Sail.BitVec.castWidth (Sail.BitVec.extractLsb x 54 (Sail.Int.toNatChecked (n : Int)))) (i : Nat) (a : n ≤ i) (b : i ≤ 54) :
    m.getLsbD i = x.getLsbD i := by
  have h := congrArg (fun z => z.getLsbD (i - n)) e
  try simp only at h
  rw [bit_cast (by rw [c54 l2, nat_checked]; omega), bit_cast (by rw [c54 l2, nat_checked]; omega), bit_part, bit_part, nat_checked,
    show n + (i - n) = i by omega, decide_eq_true (by omega : i - n ≤ 54 - n)] at h
  simpa using h
theorem top_bits {x m : BitVec 64} (e : Sail.BitVec.extractLsb m 63 56 = Sail.BitVec.extractLsb x 63 56) (i : Nat) (a : 56 ≤ i) (b : i < 64) :
    m.getLsbD i = x.getLsbD i := by
  have h := congrArg (fun z => z.getLsbD (i - 56)) e
  try simp only at h
  rw [bit_part, bit_part, show 56 + (i - 56) = i by omega, decide_eq_true (by omega : i - 56 ≤ 63 - 56)] at h
  simpa using h
theorem old_bits {n : Nat} {tb : Bool} {x m : BitVec 64} (e : ∀ i, i < 64 → field n tb i = true → m.getLsbD i = x.getLsbD i)
    (i : Nat) (hi : i < 64) : (bare n tb x).getLsbD i = (x.getLsbD i ^^ (field n tb i && m.getLsbD i)) := by
  rw [bit_bare _ _ _ _ hi]
  cases h : field n tb i
  · simp
  · rw [e i hi h]; simp

/-- The older check marks a wrong address: one of two high bits is set. -/
theorem mark53 (num : BitVec 1) (z : BitVec 64) :
    (Sail.BitVec.extractLsb z 63 55 +++ (num +++ Complement.complement num) +++ Sail.BitVec.extractLsb z 52 0 : BitVec 64).getLsbD 53 = true ∨
    (Sail.BitVec.extractLsb z 63 55 +++ (num +++ Complement.complement num) +++ Sail.BitVec.extractLsb z 52 0 : BitVec 64).getLsbD 54 = true := by
  have : num = 0#1 ∨ num = 1#1 := by revert num; decide
  rcases this with rfl | rfl
  · left; simp (config := {decide := true}) only [BitVec.getLsbD_append, ↓reduceIte]
  · right; simp (config := {decide := true}) only [BitVec.getLsbD_append, ↓reduceIte]
theorem mark61 (num a : BitVec 1) (z : BitVec 64) :
    (a +++ (num +++ Complement.complement num) +++ Sail.BitVec.extractLsb z 60 0 : BitVec 64).getLsbD 61 = true ∨
    (a +++ (num +++ Complement.complement num) +++ Sail.BitVec.extractLsb z 60 0 : BitVec 64).getLsbD 62 = true := by
  have : num = 0#1 ∨ num = 1#1 := by revert num; decide
  rcases this with rfl | rfl
  · left; simp (config := {decide := true}) only [BitVec.getLsbD_append, ↓reduceIte]
  · right; simp (config := {decide := true}) only [BitVec.getLsbD_append, ↓reduceIte]

/-- **If the check ends normally with an ordinary user address `v`, then the checked value was exactly the signed form of `v`**
for this modifier and key. The theorem speaks of values with bit 55 off, and says nothing about a run that ends in an exception. -/
theorem auth_only_signed {t : State} {n : Nat} {tb : Bool} (L : Layout t n tb) (x y : BitVec 64) (K : BitVec 128)
    (num : BitVec 1) (comb : Bool) (x55 : x.getLsbD 55 = false) :
    Gives (Auth x y K false num comb) t (fun v => (∀ i, n ≤ i → v.getLsbD i = false) → x = signed n tb v y K) := by
  have h0 : SameS t t := ⟨rfl, rfl, rfl⟩
  have l1 := L.lo; have l2 := L.hi
  have W := window l1 l2
  unfold Auth
  obtain ⟨_, s1, r1, h1⟩ := draw_same 1293 64 h0
  refine gives_run r1 ?_
  obtain ⟨_, s2, r2, h2⟩ := draw_same 1294 64 h1
  refine gives_run r2 ?_
  obtain ⟨_, s3, r3, h3⟩ := draw_same 1295 2 h2
  refine gives_run r3 ?_
  obtain ⟨s4, r4, h4⟩ := L.tbi _ s3 x55 h3
  obtain ⟨s5, r5, h5⟩ := L.mtx x s4 h4
  obtain ⟨s6, r6, h6⟩ := L.bottom s5 h5
  refine gives_run (show readReg Register.PSTATE s3 = .ok t.regs.PSTATE s3 by rw [← h3.1]; rfl) ?_
  refine gives_run (show EffectiveTBI x (!false) t.regs.PSTATE.EL s3 = _ by rw [L.el0]; exact r4) ?_
  refine gives_run (show readReg Register.PSTATE s4 = .ok t.regs.PSTATE s4 by rw [← h4.1]; rfl) ?_
  refine gives_run (show EffectiveMTX x (!false) t.regs.PSTATE.EL s4 = _ by rw [L.el0]; exact r5) ?_
  rw [half_bit x 55 (by omega) x55]
  refine gives_run r6 ?_
  cases tb <;>
    simp (config := {decide := true}) only [W.high, W.low, W.mid, W.wide, W.patch, BitVec.ofBool_true, BitVec.ofBool_false,
      Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ArmFull.assert,
      PreSail.assert, pure_bind, bind_assoc]
  · refine gives_mac L h6 (bare64 l1 l2 x x55) fun u => ?_
    refine gives_any fun f2 u2 => ?_
    split
    · refine gives_pure fun user => ?_
      rw [bare64 l1 l2 x x55] at user ⊢
      split at user
      · rename_i hm
        rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hm
        rw [ite_eq_left (by rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]; exact hm)]
        refine clean_signed l2 x55 (old_bits fun i hi hf => ?_) user
        by_cases q : 56 ≤ i
        · exact top_bits hm.2 i q hi
        · by_cases r : i = 55
          · subst r; rw [field_55] at hf; cases hf
          · refine mid_bits l1 l2 hm.1 i ?_ (by omega)
            by_cases w : i < n
            · rw [field_low l2 w] at hf; cases hf
            · omega
      · exfalso
        rcases mark61 num _ _ with h | h
        · rw [user 61 (by omega)] at h; cases h
        · rw [user 62 (by omega)] at h; cases h
    · refine gives_any fun c u3 => ?_
      have bits := xor_top (n := n) _ x _ (xor_mid l1 l2 x (mac (bare n false x) y K))
      repeat' (first
        | (refine gives_pure ?_; exact fun user => clean_signed l2 x55 bits user)
        | (refine gives_any fun _ _ => ?_)
        | split)
  · refine gives_mac L h6 (bare56 l1 l2 x x55) fun u => ?_
    refine gives_any fun f2 u2 => ?_
    split
    · refine gives_pure fun user => ?_
      rw [bare56 l1 l2 x x55] at user ⊢
      split at user
      · rename_i hm
        rw [beq_iff_eq] at hm
        rw [ite_eq_left (by rw [beq_iff_eq]; exact hm)]
        refine clean_signed l2 x55 (old_bits fun i hi hf => ?_) user
        by_cases q : 56 ≤ i
        · rw [field_top q hi] at hf; cases hf
        · by_cases r : i = 55
          · subst r; rw [field_55] at hf; cases hf
          · refine mid_bits l1 l2 hm i ?_ (by omega)
            by_cases w : i < n
            · rw [field_low l2 w] at hf; cases hf
            · omega
      · exfalso
        rcases mark53 num _ with h | h
        · rw [user 53 (by omega)] at h; cases h
        · rw [user 54 (by omega)] at h; cases h
    · refine gives_any fun c u3 => ?_
      have bits := xor_mid l1 l2 x (mac (bare n true x) y K)
      repeat' (first
        | (refine gives_pure ?_; exact fun user => clean_signed l2 x55 bits user)
        | (refine gives_any fun _ _ => ?_)
        | split)

/-- **A changed return address.** `p` was signed; the attacker puts another user address `q` under the same signature. The check lets
an ordinary user address through only if the algorithm gives `q` the same signature bits as `p`; then it is `q`. -/
theorem changed_address {t : State} {n : Nat} {tb : Bool} (L : Layout t n tb) (p q y : BitVec 64) (K : BitVec 128) (num : BitVec 1)
    (comb : Bool) (uq : ∀ i, n ≤ i → q.getLsbD i = false) :
    Gives (Auth (q ^^^ (fieldMask n tb &&& mac p y K)) y K false num comb) t (fun v => (∀ i, n ≤ i → v.getLsbD i = false) →
      v = q ∧ fieldMask n tb &&& mac q y K = fieldMask n tb &&& mac p y K) := by
  have l2 := L.hi
  have b : ∀ (z m : BitVec 64) i, i < 64 → (z ^^^ (fieldMask n tb &&& m)).getLsbD i = (z.getLsbD i ^^ (field n tb i && m.getLsbD i)) :=
    fun z m i hi => by rw [BitVec.getLsbD_xor, BitVec.getLsbD_and, bit_mask n tb i hi]
  intro v u r user
  have x55 : (q ^^^ (fieldMask n tb &&& mac p y K)).getLsbD 55 = false := by
    rw [b _ _ _ (by omega), field_55, uq 55 (by omega)]; rfl
  have e := auth_only_signed L _ y K num comb x55 v u r user
  have vq : v = q := by
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    by_cases w : n ≤ i
    · rw [user i w, uq i w]
    · have := congrArg (fun z => z.getLsbD i) e
      simp only [signed] at this
      rw [b _ _ _ hi, b _ _ _ hi, field_low l2 (by omega)] at this
      simpa using this.symm
  subst vq
  refine ⟨rfl, ?_⟩
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  have := congrArg (fun z => z.getLsbD i) e
  simp only [signed] at this
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor] at this
  revert this
  cases v.getLsbD i <;> cases (fieldMask n tb &&& mac p y K).getLsbD i <;> cases (fieldMask n tb &&& mac v y K).getLsbD i <;> decide
end CertiFFI.Card.Walk.Pac
end
