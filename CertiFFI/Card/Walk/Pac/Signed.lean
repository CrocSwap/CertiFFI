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
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Forms.Internal.PacSame
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Forms.Internal.PacCompute

/-! Signing an address and checking it with the same key and modifier gives the address back. -/
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ## Signing and checking for a fixed pointer layout -/
namespace CertiFFI.Card.Walk.Pac
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.ModelIface.Step.S3Pac IsaWitness.Std.UserView.Decode.PacSame
variable [IsaWitness.ModelIface.Step.StepFacts]
set_option linter.unusedSectionVars false

/-- The value of the published algorithm: a function of address, modifier and key only. -/
noncomputable def mac (data modifier : BitVec 64) (K : BitVec 128) : BitVec 64 :=
  Classical.choose (qarma3_same data modifier (Sail.BitVec.extractLsb K 127 64) (Sail.BitVec.extractLsb K 63 0) default default)

theorem mac_run (x y : BitVec 64) (K : BitVec 128) (s : State) (imp : featureAt s.regs .FEAT_PACIMP = false)
    (q3 : featureAt s.regs .FEAT_PACQARMA3 = true) :
    ∃ u, ComputePAC x y (Sail.BitVec.extractLsb K 127 64) (Sail.BitVec.extractLsb K 63 0) false s = .ok (mac x y K) u ∧
      RcSame s u := by
  rw [computePAC_auth_qarma3 _ _ _ _ s imp q3]
  obtain ⟨u0, u0', h0, -⟩ := Classical.choose_spec
    (qarma3_same x y (Sail.BitVec.extractLsb K 127 64) (Sail.BitVec.extractLsb K 63 0) default default)
  obtain ⟨v, u, u', h1, h2⟩ := qarma3_same x y (Sail.BitVec.extractLsb K 127 64) (Sail.BitVec.extractLsb K 63 0) default s
  have e : v = mac x y K := by
    have := h1.symm.trans h0
    injection this
  subst e
  obtain ⟨a, b, c, -⟩ := computePACQARMA3_frame _ _ _ _ _ _ _ h2
  exact ⟨u', h2, a, b, c⟩

theorem run_bind {α β : Type} {m : SailM α} {f : α → SailM β} {s t : State} {v : α} (h : m s = .ok v t)
    {r : EStateM.Result (Sail.Error exception) State β} (k : f v t = r) : (m >>= f) s = r := by
  simp only [Bind.bind, EStateM.bind, h]; exact k

/-- What the pointer code reads at a user state: the lowest signature bit `n`, whether the top byte is ignored for
instructions (`tb`), and the algorithm. -/
structure Layout (t : State) (n : Nat) (tb : Bool) : Prop where
  lo : 16 ≤ n
  hi : n ≤ 52
  el0 : t.regs.PSTATE.EL = EL0
  imp : featureAt t.regs .FEAT_PACIMP = false
  q3 : featureAt t.regs .FEAT_PACQARMA3 = true
  tbi : ∀ a s, a.getLsbD 55 = false → SameS t s → ∃ u, EffectiveTBI a true EL0 s = .ok (BitVec.ofBool tb) u ∧ SameS t u
  mtx : ∀ a s, SameS t s → ∃ u, EffectiveMTX a true EL0 s = .ok 0#1 u ∧ SameS t u
  ranges : ∀ s, SameS t s → ∃ v u, PtrHasUpperAndLowerAddRanges () s = .ok v u ∧ SameS t u
  regime : ∀ s, SameS t s → ∃ u, S1TranslationRegime__1 () s = .ok (LdstKit.regime0 t.regs) u ∧ SameS t u
  bottom : ∀ s, SameS t s → ∃ u, CalculateBottomPACBit 0#1 s = .ok (n : Int) u ∧ SameS t u

/-- The bits that carry the signature. -/
def field (n : Nat) (tb : Bool) (i : Nat) : Bool := (decide (n ≤ i) && decide (i ≤ 54)) || (!tb && decide (56 ≤ i) && decide (i ≤ 63))
def fieldMask (n : Nat) (tb : Bool) : BitVec 64 :=
  ((BitVec.allOnes 64 >>> 9) &&& (BitVec.allOnes 64 <<< n)) ||| (if tb then 0#64 else BitVec.allOnes 64 <<< 56)
theorem bit_mask (n : Nat) (tb : Bool) (i : Nat) (h : i < 64) : (fieldMask n tb).getLsbD i = field n tb i := by
  have a : (9 + i < 64) ↔ i ≤ 54 := by omega
  have b : i ≤ 63 := by omega
  have c (k : Nat) : (!decide (i < k)) = decide (k ≤ i) := by
    by_cases q : i < k
    · have : ¬ k ≤ i := by omega
      simp [q, this]
    · have : k ≤ i := by omega
      simp [q, this]
  have d : i - 56 < 64 := by omega
  have e : i - n < 64 := by omega
  cases tb <;> simp only [fieldMask, field, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, a, b, c, d, e, h, decide_true, Bool.true_and, Bool.and_true,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_zero, Bool.false_and,
    Bool.and_comm (decide (i ≤ 54))]
/-- The signed address. -/
noncomputable def signed (n : Nat) (tb : Bool) (p y : BitVec 64) (K : BitVec 128) : BitVec 64 :=
  p ^^^ (fieldMask n tb &&& mac p y K)

theorem bit_cast {n m : Nat} (h : n = m) (x : BitVec n) (i : Nat) :
    (Sail.BitVec.castWidth x : BitVec m).getLsbD i = x.getLsbD i := by subst h; simp
theorem bit_part {w : Nat} (x : BitVec w) (hi lo i : Nat) :
    (Sail.BitVec.extractLsb x hi lo).getLsbD i = (decide (i ≤ hi - lo) && x.getLsbD (lo + i)) := by
  simp only [Sail.BitVec.extractLsb, BitVec.getLsbD_extractLsb, Nat.lt_succ_iff]
theorem bit_put {w : Nat} (x : BitVec w) (hi lo i : Nat) (y : BitVec (hi - lo + 1)) (h : lo ≤ hi) (k : i < w) :
    (Sail.BitVec.updateSubrange x hi lo y).getLsbD i =
      if lo ≤ i ∧ i ≤ hi then y.getLsbD (i - lo) else x.getLsbD i := by
  simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.truncate_eq_setWidth,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes, k, decide_true, Bool.true_and]
  by_cases a : lo ≤ i
  · by_cases b : i ≤ hi
    · have c : i - lo < hi - lo + 1 := by omega
      have d : i - lo < w := by omega
      have e : ¬ i < lo := by omega
      simp [a, b, c, d, e]
    · have c : ¬ i - lo < hi - lo + 1 := by omega
      have f : y.getLsbD (i - lo) = false := BitVec.getLsbD_of_ge _ _ (by omega)
      simp [b, c, f]
  · have e : i < lo := by omega
    simp [a, e]
/-- From the definition: `toNatChecked` is `toNat` for every number that is not negative. -/
theorem checked_nonneg (n : Int) (h : 0 ≤ n) : Sail.Int.toNatChecked n = n.toNat := by
  unfold Sail.Int.toNatChecked; exact if_pos h
theorem nat_checked (k : Nat) : Sail.Int.toNatChecked (k : Int) = k := checked_nonneg k (Int.natCast_nonneg k)
theorem bit_signed (n : Nat) (tb : Bool) (p y : BitVec 64) (K : BitVec 128) (i : Nat) (h : i < 64) :
    (signed n tb p y K).getLsbD i = (p.getLsbD i ^^ (field n tb i && (mac p y K).getLsbD i)) := by
  simp only [signed, BitVec.getLsbD_xor, BitVec.getLsbD_and, bit_mask n tb i h]

theorem draw_same (site width : Nat) {t s : State} (h : SameS t s) :
    ∃ v u, (do let l ← PreSail.occLabel site; undefined_bitvector_at l width) s = .ok v u ∧ SameS t u := by
  exact ⟨_, _, rfl, h⟩
/-- `m` ends in the value `p`. The state may differ from `t` only in RC (and outside of registers, memory and tags): RC holds the round
constants of the cipher, nothing of the key, the address or the signature. -/
def Ends (t : State) {α : Type} (m : SailM α) (s : State) (p : α) : Prop := ∃ u, m s = .ok p u ∧ RcSame t u
theorem ends_bind {α β : Type} {t s u : State} {m : SailM α} {f : α → SailM β} {v : α} {p : β} (h : m s = .ok v u)
    (k : Ends t (f v) u p) : Ends t (m >>= f) s p := by
  obtain ⟨w, e, r⟩ := k
  exact ⟨w, by simp only [Bind.bind, EStateM.bind, h]; exact e, r⟩
theorem same_rc {t s u : State} (h : SameS t s) (k : RcSame s u) : RcSame t u := by
  obtain ⟨a, b, c⟩ := h; obtain ⟨d, e, f⟩ := k
  exact ⟨by rw [← a, d], e.trans b, f.trans c⟩
theorem same_trans {t s u : State} (h : SameS t s) (k : SameS s u) : SameS t u :=
  ⟨k.1.trans h.1, k.2.1.trans h.2.1, k.2.2.trans h.2.2⟩
theorem rc_feat {t u : State} (h : RcSame t u) (f : Feature) : featureAt u.regs f = featureAt t.regs f :=
  featureAt_congr (congrArg (fun r : Regs => r.FeatureImpl) h.1) f
theorem rc_run {t u : State} (h : RcSame t u) (f : Feature) : IsFeatureImplemented f u = .ok (featureAt t.regs f) u := by
  rw [_root_.IsaWitness.Std.feature_run, rc_feat h]
theorem half_bit (x : BitVec 64) (k : Nat) (hk : k < 64) (h : x.getLsbD k = false) :
    BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access x k]) = 0#1 := by
  have e : x[k]! = false := by rw [getElem!_pos x k hk, ← BitVec.getLsbD_eq_getElem hk, h]
  have a : Sail.BitVec.access x k = 0#1 := by unfold Sail.BitVec.access; rw [e]; rfl
  rw [a]; decide

/-- The assertions on slices hold. -/
structure Window (n : Nat) : Prop where
  high : ((n : Int) ≥b (55 : Int)) = false
  low : ((0 ≤b ((n : Int) - 1)) && (((n : Int) - 1) <b 64)) = true
  mid : ((0 ≤b ((56 : Int) - n - 1)) && (((56 : Int) - n - 1) <b 64)) = true
  wide : ((0 ≤b ((64 : Int) - n - 1)) && (((64 : Int) - n - 1) <b 64)) = true
  patch : ((0 ≤b (n : Int)) && ((n : Int) ≤b 54)) = true
theorem window {n : Nat} (a : 16 ≤ n) (b : n ≤ 52) : Window n where
  high := by change decide (55 ≤ (n : Int)) = false; exact decide_eq_false (by omega)
  low := by
    change (decide (0 ≤ (n : Int) - 1) && decide ((n : Int) - 1 < 64)) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  mid := by
    change (decide (0 ≤ (56 : Int) - n - 1) && decide ((56 : Int) - n - 1 < 64)) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  wide := by
    change (decide (0 ≤ (64 : Int) - n - 1) && decide ((64 : Int) - n - 1 < 64)) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  patch := by
    change (decide (0 ≤ (n : Int)) && decide ((n : Int) ≤ 54)) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega

theorem bit_zeros (k i : Nat) : (Sail.BitVec.replicateBits (0#1) k).getLsbD i = false := by
  unfold Sail.BitVec.replicateBits
  rw [BitVec.getLsbD_replicate]; simp
theorem c64 {n : Nat} (h : n ≤ 52) : Sail.Int.toNatChecked ((64 : Int) - n - 1) = 63 - n := by
  rw [checked_nonneg _ (by omega)]; omega
theorem c56 {n : Nat} (h : n ≤ 52) : Sail.Int.toNatChecked ((56 : Int) - n - 1) = 55 - n := by
  rw [checked_nonneg _ (by omega)]; omega
theorem c1 {n : Nat} (h : 16 ≤ n) : Sail.Int.toNatChecked ((n : Int) - 1) = n - 1 := by
  rw [checked_nonneg _ (by omega)]; omega
theorem c54 {n : Nat} (h : n ≤ 52) : Sail.Int.toNatChecked ((54 : Int) - n + 1) = 55 - n := by
  rw [checked_nonneg _ (by omega)]; omega
theorem c55 {n : Nat} (h : n ≤ 52) : Sail.Int.toNatChecked ((55 : Int) - n) = 55 - n := by
  rw [checked_nonneg _ (by omega)]; omega
theorem c640 {n : Nat} (h : n ≤ 52) : Sail.Int.toNatChecked ((64 : Int) - n) = 64 - n := by
  rw [checked_nonneg _ (by omega)]; omega

/-- Compare bit by bit; widths are settled by arithmetic. Needs `l1 : 16 ≤ n`, `l2 : n ≤ 52`. -/
macro "bitwise" l1:ident l2:ident i:ident hi:ident : tactic => `(tactic| (
  refine BitVec.eq_of_getLsbD_eq fun $i $hi => ?_
  simp (disch := first | assumption | omega | (simp only [c64 $l2, c56 $l2, c1 $l1, c54 $l2, c55 $l2, c640 $l2, nat_checked]; omega)) only
    [bit_cast, bit_part, bit_put, bit_zeros, BitVec.getLsbD_append, BitVec.getLsbD_xor, c64 $l2, c56 $l2, c1 $l1, c54 $l2, c55 $l2, c640 $l2,
      nat_checked]))

theorem plain64 {n : Nat} (l1 : 16 ≤ n) (l2 : n ≤ 52) (x p : BitVec 64) (user : ∀ i, n ≤ i → p.getLsbD i = false)
    (low : ∀ i, i < n → x.getLsbD i = p.getLsbD i) :
    (Sail.BitVec.castWidth (Sail.BitVec.extractLsb (Sail.BitVec.replicateBits (0#1) 64) (Sail.Int.toNatChecked ((64 : Int) - n - 1)) 0 +++
      Sail.BitVec.extractLsb x (Sail.Int.toNatChecked ((n : Int) - 1)) 0) : BitVec 64) = p := by
  bitwise l1 l2 i hi
  by_cases q : i < n
  · rw [ite_eq_left (by omega), decide_eq_true (by omega : i ≤ n - 1 - 0), Bool.true_and, Nat.zero_add, low i q]
  · rw [ite_eq_right (by omega), Bool.and_false, user i (by omega)]
theorem plain56 {n : Nat} (l1 : 16 ≤ n) (l2 : n ≤ 52) (x p : BitVec 64) (user : ∀ i, n ≤ i → p.getLsbD i = false)
    (low : ∀ i, i < n → x.getLsbD i = p.getLsbD i) (top : ∀ i, 56 ≤ i → i < 64 → x.getLsbD i = false) :
    (Sail.BitVec.castWidth (Sail.BitVec.extractLsb x 63 56 +++ Sail.BitVec.extractLsb (Sail.BitVec.replicateBits (0#1) 64) (Sail.Int.toNatChecked ((56 : Int) - n - 1)) 0 +++
      Sail.BitVec.extractLsb x (Sail.Int.toNatChecked ((n : Int) - 1)) 0) : BitVec 64) = p := by
  bitwise l1 l2 i hi
  by_cases q : i < n
  · rw [ite_eq_left (by omega), decide_eq_true (by omega : i ≤ n - 1 - 0), Bool.true_and, Nat.zero_add, low i q]
  · rw [ite_eq_right (by omega), user i (by omega)]
    split
    · simp
    · rw [show 56 + (i - (n - 1 - 0 + 1) - (55 - n - 0 + 1)) = i by omega, top i (by omega) hi, Bool.and_false]
theorem ends_mac {β : Type} {t s : State} {n : Nat} {tb : Bool} (L : Layout t n tb) (h : SameS t s) {y : BitVec 64}
    {K : BitVec 128} {z p : BitVec 64} {q : β} {f : BitVec 64 → SailM β} (e : z = p)
    (k : ∀ u, RcSame t u → Ends t (f (mac p y K)) u q) :
    Ends t (ComputePAC z y (Sail.BitVec.extractLsb K 127 64) (Sail.BitVec.extractLsb K 63 0) false >>= f) s q := by
  subst e
  obtain ⟨u, r, hu⟩ := mac_run z y K s (by rw [h.1]; exact L.imp) (by rw [h.1]; exact L.q3)
  exact ends_bind r (k u (same_rc h hu))
theorem ends_pure {α : Type} {t u : State} {v p : α} (h : RcSame t u) (e : v = p) : Ends t (pure v : SailM α) u p :=
  ⟨u, by subst e; rfl, h⟩

/-- The two arms of the check, as bits. `x` is the signed address, `m` the algorithm's value. -/
def Signed (n : Nat) (tb : Bool) (x p m : BitVec 64) : Prop :=
  ∀ i, i < 64 → x.getLsbD i = (p.getLsbD i ^^ (field n tb i && m.getLsbD i))

theorem mid_same {n : Nat} {tb : Bool} (l1 : 16 ≤ n) (l2 : n ≤ 52) {x p m : BitVec 64} (user : ∀ i, n ≤ i → p.getLsbD i = false)
    (xb : Signed n tb x p m) :
    (Sail.BitVec.castWidth (m := Sail.Int.toNatChecked ((54 : Int) - n + 1)) (Sail.BitVec.extractLsb m 54 (Sail.Int.toNatChecked (n : Int)))) =
    Sail.BitVec.castWidth (Sail.BitVec.extractLsb x 54 (Sail.Int.toNatChecked (n : Int))) := by
  bitwise l1 l2 i hi
  have a : i ≤ 54 - n := by rw [c54 l2] at hi; omega
  rw [xb (n + i) (by omega), user (n + i) (by omega)]
  have b : n + i ≤ 54 := by omega
  simp [field, b]
theorem top_same {n : Nat} (l1 : 16 ≤ n) (l2 : n ≤ 52) {x p m : BitVec 64} (user : ∀ i, n ≤ i → p.getLsbD i = false)
    (xb : Signed n false x p m) : Sail.BitVec.extractLsb m 63 56 = Sail.BitVec.extractLsb x 63 56 := by
  bitwise l1 l2 i hi
  have b : 56 + i ≤ 63 := by omega
  rw [xb (56 + i) (by omega), user (56 + i) (by omega)]
  simp [field, b]
/-- With the newer signing (FEAT_PAuth2) the check removes the signature by exclusive or: ignored top byte. -/
theorem off_mid {n : Nat} (l1 : 16 ≤ n) (l2 : n ≤ 52) {x p m : BitVec 64} (user : ∀ i, n ≤ i → p.getLsbD i = false)
    (xb : Signed n true x p m) :
    (Sail.BitVec.castWidth (Sail.BitVec.updateSubrange x 54 (Sail.Int.toNatChecked (n : Int))
      (Sail.BitVec.castWidth ((Sail.BitVec.castWidth (m := Sail.Int.toNatChecked ((54 : Int) - n + 1)) (Sail.BitVec.extractLsb x 54 (Sail.Int.toNatChecked (n : Int)))) ^^^
        (Sail.BitVec.castWidth (Sail.BitVec.extractLsb m 54 (Sail.Int.toNatChecked (n : Int))))))) : BitVec 64) = p := by
  bitwise l1 l2 i hi
  by_cases q : n ≤ i ∧ i ≤ 54
  · have a : i - n ≤ 54 - n := by omega
    rw [ite_eq_left q, show n + (i - n) = i by omega, xb i hi]
    simp [field, a, q.1, q.2]
  · rw [ite_eq_right q, xb i hi]
    have : field n true i = false := by
      simp only [field, Bool.not_true, Bool.false_and, Bool.or_false, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    simp [this]
theorem off_top {n : Nat} (l1 : 16 ≤ n) (l2 : n ≤ 52) {x p m : BitVec 64} (user : ∀ i, n ≤ i → p.getLsbD i = false)
    (xb : Signed n false x p m) {v : BitVec 64}
    (e : v = (Sail.BitVec.castWidth (Sail.BitVec.updateSubrange x 54 (Sail.Int.toNatChecked (n : Int))
      (Sail.BitVec.castWidth ((Sail.BitVec.castWidth (m := Sail.Int.toNatChecked ((54 : Int) - n + 1)) (Sail.BitVec.extractLsb x 54 (Sail.Int.toNatChecked (n : Int)))) ^^^
        (Sail.BitVec.castWidth (Sail.BitVec.extractLsb m 54 (Sail.Int.toNatChecked (n : Int))))))) : BitVec 64)) :
    Sail.BitVec.updateSubrange v 63 56 (Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb v 63 56) ^^^
      Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb m 63 56)) = p := by
  have vb : ∀ i, i < 64 → v.getLsbD i = if n ≤ i ∧ i ≤ 54 then p.getLsbD i else x.getLsbD i := by
    subst e
    intro i hi
    simp (disch := first | assumption | omega | (simp only [c54 l2, nat_checked]; omega)) only
      [bit_cast, bit_part, bit_put, BitVec.getLsbD_xor, c54 l2, nat_checked]
    by_cases q : n ≤ i ∧ i ≤ 54
    · have a : i - n ≤ 54 - n := by omega
      rw [ite_eq_left q, ite_eq_left q, show n + (i - n) = i by omega, xb i hi]
      simp [field, a, q.1, q.2]
    · rw [ite_eq_right q, ite_eq_right q]
  bitwise l1 l2 i hi
  by_cases q : 56 ≤ i ∧ i ≤ 63
  · have a : i - 56 ≤ 63 - 56 := by omega
    have b : ¬ (n ≤ i ∧ i ≤ 54) := by omega
    rw [ite_eq_left q, show 56 + (i - 56) = i by omega, vb i hi, ite_eq_right b, xb i hi]
    simp [field, a, q.1, q.2]
  · rw [ite_eq_right q, vb i hi]
    split
    · rfl
    · have : field n false i = false := by
        simp only [field, Bool.not_false, Bool.true_and, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [xb i hi]; simp [this]
theorem clean {n k w : Nat} (l1 : 16 ≤ n) (l2 : n ≤ 52) (hk : 54 ≤ k) {p : BitVec 64} (user : ∀ i, n ≤ i → p.getLsbD i = false)
    (c : Int) (hw : k - n + 1 = w) (hc : Sail.Int.toNatChecked c = w) :
    ((Sail.BitVec.castWidth (m := w) (Sail.BitVec.extractLsb p k (Sail.Int.toNatChecked (n : Int)))) !=
      (Sail.BitVec.castWidth (Sail.BitVec.replicateBits (BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access p 55]))
        (Sail.Int.toNatChecked c)))) = false := by
  rw [half_bit p 55 (by omega) (user 55 (by omega)), bne_eq_false_iff_eq]
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [bit_cast (by rw [nat_checked]; exact hw), bit_cast (by rw [hc]; omega), bit_part, bit_zeros, nat_checked, user (n + i) (by omega), Bool.and_false]

/-- **Checking a signed address gives the address back** (part 1: the check). -/
theorem auth_signed {t : State} {n : Nat} {tb : Bool} (L : Layout t n tb) (p y : BitVec 64) (K : BitVec 128)
    (num : BitVec 1) (user : ∀ i, n ≤ i → p.getLsbD i = false) :
    Ends t (Auth (signed n tb p y K) y K false num false) t p := by
  have h0 : SameS t t := ⟨rfl, rfl, rfl⟩
  have l1 := L.lo; have l2 := L.hi
  have W := window l1 l2
  have x55 : (signed n tb p y K).getLsbD 55 = false := by
    rw [bit_signed _ _ _ _ _ _ (by omega), user 55 (by omega)]; simp [field]
  have xbit := fun i (h : i < 64) => bit_signed n tb p y K i h
  generalize signed n tb p y K = x at x55 xbit ⊢
  have low : ∀ i, i < n → x.getLsbD i = p.getLsbD i := fun i h => by
    have a : ¬ n ≤ i := by omega
    have b : ¬ 56 ≤ i := by omega
    rw [xbit i (by omega)]; simp [field, a, b]
  unfold Auth
  obtain ⟨_, s1, r1, h1⟩ := draw_same 1293 64 h0
  refine ends_bind r1 ?_
  obtain ⟨_, s2, r2, h2⟩ := draw_same 1294 64 h1
  refine ends_bind r2 ?_
  obtain ⟨_, s3, r3, h3⟩ := draw_same 1295 2 h2
  refine ends_bind r3 ?_
  obtain ⟨s4, r4, h4⟩ := L.tbi _ s3 x55 h3
  obtain ⟨s5, r5, h5⟩ := L.mtx x s4 h4
  obtain ⟨s6, r6, h6⟩ := L.bottom s5 h5
  refine ends_bind (show readReg Register.PSTATE s3 = .ok t.regs.PSTATE s3 by rw [← h3.1]; rfl) ?_
  refine ends_bind (show EffectiveTBI x (!false) t.regs.PSTATE.EL s3 = _ by rw [L.el0]; exact r4) ?_
  refine ends_bind (show readReg Register.PSTATE s4 = .ok t.regs.PSTATE s4 by rw [← h4.1]; rfl) ?_
  refine ends_bind (show EffectiveMTX x (!false) t.regs.PSTATE.EL s4 = _ by rw [L.el0]; exact r5) ?_
  rw [half_bit x 55 (by omega) x55]
  refine ends_bind r6 ?_
  have fF2 := fun u (hu : RcSame t u) => rc_run hu .FEAT_PAuth2
  have fFC := fun u (hu : RcSame t u) => rc_run hu .FEAT_FPACCOMBINE
  have fFP := fun u (hu : RcSame t u) => rc_run hu .FEAT_FPAC
  cases tb <;>
    simp (config := {decide := true}) only [W.high, W.low, W.mid, W.wide, W.patch, BitVec.ofBool_true, BitVec.ofBool_false,
      Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ArmFull.assert,
      PreSail.assert, pure_bind, bind_assoc, HaveEnhancedPAC2, HaveFPACCombined, HaveFPAC]
  · refine ends_mac L h6 (plain64 l1 l2 x p user low) fun u hu => ?_
    refine ends_bind (fF2 u hu) ?_
    cases e2 : featureAt t.regs .FEAT_PAuth2 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    · refine ends_pure hu ?_
      rw [ite_eq_left (by rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]; exact ⟨mid_same l1 l2 user xbit, by rw [top_same l1 l2 user xbit]⟩)]
      exact plain64 l1 l2 x p user low
    · refine ends_bind (fFC u hu) ?_
      have off := off_top l1 l2 user xbit rfl
      refine ends_bind (v := featureAt t.regs .FEAT_FPACCOMBINE || featureAt t.regs .FEAT_FPAC) (u := u) ?_ ?_
      · cases featureAt t.regs .FEAT_FPACCOMBINE
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, Bool.not_false, Bool.and_true]
          exact (run_bind (fFP u hu) rfl)
        · rfl
      rw [off]
      split
      · rw [clean l1 l2 (by omega) user]
        · exact ends_pure hu rfl
        all_goals (repeat rw [checked_nonneg _ (by omega)])
        all_goals omega
      · exact ends_pure hu rfl
  · refine ends_mac L h6 (plain56 l1 l2 x p user low (fun i a b => by rw [xbit i b, user i (by omega)]; simp [field]; omega)) fun u hu => ?_
    refine ends_bind (fF2 u hu) ?_
    cases e2 : featureAt t.regs .FEAT_PAuth2 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    · refine ends_pure hu ?_
      rw [ite_eq_left (by rw [beq_iff_eq]; exact mid_same l1 l2 user xbit)]
      exact plain56 l1 l2 x p user low (fun i a b => by rw [xbit i b, user i (by omega)]; simp [field]; omega)
    · refine ends_bind (fFC u hu) ?_
      have off := off_mid l1 l2 user xbit
      refine ends_bind (v := featureAt t.regs .FEAT_FPACCOMBINE || featureAt t.regs .FEAT_FPAC) (u := u) ?_ ?_
      · cases featureAt t.regs .FEAT_FPACCOMBINE
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, Bool.not_false, Bool.and_true]
          exact (run_bind (fFP u hu) rfl)
        · rfl
      rw [off]
      split
      · rw [clean l1 l2 (by omega) user]
        · exact ends_pure hu rfl
        all_goals (repeat rw [checked_nonneg _ (by omega)])
        all_goals omega
      · exact ends_pure hu rfl

theorem unused_free {n : Nat} {p M : BitVec 64} (user : ∀ i, n ≤ i → p.getLsbD i = false)
    (e : ∀ i, i < 64 → i < n → M.getLsbD i = false) : p &&& M = 0#64 := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  by_cases q : n ≤ i
  · rw [user i q, Bool.false_and]
  · rw [e i hi (by omega), Bool.and_false]
theorem zeros_bit (i : Nat) : (Zeros (n := 64)).getLsbD i = false := by
  have : (Zeros (n := 64)) = 0#64 := by unfold Zeros; decide
  rw [this, BitVec.getLsbD_zero]
theorem skip_fix {n : Nat} {p M : BitVec 64} (user : ∀ i, n ≤ i → p.getLsbD i = false)
    (e : ∀ i, i < 64 → i < n → M.getLsbD i = false) : ((!(IsZero (p &&& M))) && ((p &&& M) != M)) = false := by
  have : IsZero (0#64) = true := by unfold IsZero; decide
  rw [unused_free user e, this]; rfl

/-! ## Signing -/
def RetS {α : Type} (m : SailM α) (t s : State) (P : α → Prop) : Prop := ∃ v u, m s = .ok v u ∧ SameS t u ∧ P v
theorem retS_bind {α β : Type} {m : SailM α} {f : α → SailM β} {t s : State} {P : α → Prop} {R : β → Prop}
    (h : RetS m t s P) (k : ∀ v u, P v → SameS t u → RetS (f v) t u R) : RetS (m >>= f) t s R := by
  obtain ⟨v, u, r, hu, hp⟩ := h
  obtain ⟨w, z, r', hz, hq⟩ := k v u hp hu
  exact ⟨w, z, by simp only [Bind.bind, EStateM.bind, r]; exact r', hz, hq⟩
theorem retS_pure {α : Type} {v : α} {t s : State} {P : α → Prop} (h : SameS t s) (p : P v) :
    RetS (pure v : SailM α) t s P := ⟨v, s, rfl, h, p⟩
theorem retS_read {α : Type} (r : RegisterRef Regs α) {t s : State} (h : SameS t s) : RetS (readReg r) t s (fun _ => True) :=
  ⟨_, s, rfl, h, trivial⟩
theorem retS_feat (f : Feature) {t s : State} (h : SameS t s) : RetS (IsFeatureImplemented f) t s (fun _ => True) :=
  ⟨_, s, _root_.IsaWitness.Std.feature_run f s, h, trivial⟩
theorem retS_assert {β : Type} {c : Bool} {msg : String} {f : Unit → SailM β} {t s : State} {R : β → Prop} (hc : c = true)
    (k : RetS (f ()) t s R) : RetS (ArmFull.assert c msg >>= f) t s R := by
  subst hc
  obtain ⟨w, u, h, hu, hq⟩ := k
  exact ⟨w, u, by rw [← h]; rfl, hu, hq⟩

/-- **Signing** (the other part): the signed address carries the algorithm's value in the free bits. -/
theorem add_signed {t : State} {n : Nat} {tb : Bool} (L : Layout t n tb) (p y : BitVec 64) (K : BitVec 128)
    (user : ∀ i, n ≤ i → p.getLsbD i = false) : Ends t (AddPAC p y K false) t (signed n tb p y K) := by
  have h0 : SameS t t := ⟨rfl, rfl, rfl⟩
  have l1 := L.lo; have l2 := L.hi
  have W := window l1 l2
  have b55 := half_bit p 55 (by omega) (user 55 (by omega))
  have b63 := half_bit p 63 (by omega) (user 63 (by omega))
  have xbit := fun i (h : i < 64) => bit_signed n tb p y K i h
  have hreg : LdstKit.regime0 t.regs = EL1 ∨ LdstKit.regime0 t.regs = EL2 := by
    unfold LdstKit.regime0; split <;> simp
  have S1s : ∀ s, SameS t s → RetS (S1TranslationRegime__1 ()) t s (fun v => v = LdstKit.regime0 t.regs) := fun s h => by
    obtain ⟨u, r, hu⟩ := L.regime s h
    exact ⟨_, u, r, hu, rfl⟩
  unfold AddPAC
  obtain ⟨_, s1, r1, h1⟩ := draw_same 1296 64 h0
  refine ends_bind r1 ?_
  obtain ⟨_, s2, r2, h2⟩ := draw_same 1297 64 h1
  refine ends_bind r2 ?_
  obtain ⟨_, s3, r3, h3⟩ := draw_same 1298 1 h2
  refine ends_bind r3 ?_
  obtain ⟨s4, r4, h4⟩ := L.tbi p s3 (user 55 (by omega)) h3
  obtain ⟨s5, r5, h5⟩ := L.mtx p s4 h4
  refine ends_bind (show readReg Register.PSTATE s3 = .ok t.regs.PSTATE s3 by rw [← h3.1]; rfl) ?_
  refine ends_bind (show EffectiveTBI p (!false) t.regs.PSTATE.EL s3 = _ by rw [L.el0]; exact r4) ?_
  refine ends_bind (show readReg Register.PSTATE s4 = .ok t.regs.PSTATE s4 by rw [← h4.1]; rfl) ?_
  refine ends_bind (show EffectiveMTX p (!false) t.regs.PSTATE.EL s4 = _ by rw [L.el0]; exact r5) ?_
  obtain ⟨w4, s6, r6, h6⟩ := L.ranges s5 h5
  refine ends_bind r6 ?_
  rw [b55, b63]
  have sel : ∀ {m : SailM (BitVec 1)}, RetS m t s6 (fun v => v = 0#1) → ∀ {f : BitVec 1 → SailM (BitVec 64)} {q : BitVec 64},
      (∀ s, SameS t s → Ends t (f 0#1) s q) → Ends t (m >>= f) s6 q := by
    rintro m ⟨v, u, r, hu, rfl⟩ f q k
    exact ends_bind r (k u hu)
  refine sel ?_ fun s7 h7 => ?_
  · split
    · refine retS_bind (P := fun b => b = true)
        (retS_bind (S1s s6 h6) fun r1 s8 hr1 q8 =>
          retS_bind (P := fun c => c = (LdstKit.regime0 t.regs == EL1)) (retS_pure q8 (by rw [hr1]))
            fun c s9 hc q9 => ?_)
        fun w7 s10 hw7 q10 => ?_
      · subst hc
        split
        · exact retS_pure q9 rfl
        · rename_i hne
          refine retS_bind (S1s s9 q9) fun r2 s11 hr2 q11 => retS_pure q11 ?_
          rw [hr2]
          rcases hreg with h | h <;> simp_all
      · subst hw7
        refine retS_assert rfl ?_
        refine retS_bind (S1s s10 q10) fun r3 s12 hr3 q12 => ?_
        subst hr3
        repeat' (first
          | exact retS_pure (by assumption) (by first | exact True.intro | exact ite_self _ | rfl)
          | exact retS_read _ (by assumption)
          | split
          | refine retS_bind (P := fun _ => True) ?_ fun _ _ _ _ => ?_
          | dsimp only)
    · exact retS_pure h6 (by split <;> rfl)
  have const : ∀ {f : Bool → SailM (BitVec 64)} {q : BitVec 64}, (∀ b s, SameS t s → Ends t (f b) s q) →
      Ends t ((do let c ← HaveEnhancedPAC2 (); if (c : Bool) then ConstPACField () else (pure false)) >>= f) s7 q := by
    intro f q k
    have : RetS (do let c ← HaveEnhancedPAC2 (); if (c : Bool) then ConstPACField () else (pure false)) t s7 (fun _ => True) := by
      refine retS_bind (retS_feat .FEAT_PAuth2 h7) fun c u _ hu => ?_
      split
      · exact retS_feat _ hu
      · exact retS_pure hu trivial
    obtain ⟨v, u, r, hu, -⟩ := this
    exact ends_bind r (k v u hu)
  refine const fun w31 s8 h8 => ?_
  rw [show (if (w31 : Bool) then (0#1 : BitVec 1) else 0#1) = 0#1 by split <;> rfl]
  obtain ⟨s9, r9, h9⟩ := L.bottom s8 h8
  refine ends_bind r9 ?_
  have fF2 := fun u (hu : RcSame t u) => rc_run hu .FEAT_PAuth2
  cases tb <;>
    simp (config := {decide := true}) only [W.high, W.low, W.mid, W.wide, W.patch, BitVec.ofBool_true, BitVec.ofBool_false,
      Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ArmFull.assert,
      PreSail.assert, pure_bind, bind_assoc, HaveEnhancedPAC2, HaveEnhancedPAC]
  · refine ends_mac L h9 (plain64 l1 l2 p p user fun _ _ => rfl) fun u hu => ?_
    rw [skip_fix user (by
      intro i hi q
      rw [bit_cast rfl, bit_put _ _ _ _ _ (by rw [nat_checked]; omega) hi, nat_checked, ite_eq_right (by omega), zeros_bit])]
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    refine ends_bind (fF2 u hu) ?_
    split
    all_goals
      refine ends_pure hu ?_
      bitwise l1 l2 i hi
      rw [xbit i hi]
      have f55 : field n false 55 = false := by simp [field]
      have reg : i < n ∨ (n ≤ i ∧ i ≤ 54) ∨ i = 55 ∨ (56 ≤ i ∧ i ≤ 63) := by omega
      rcases reg with q | q | q | q
      · have e : field n false i = false := by
          have a : ¬ n ≤ i := by omega
          have b : ¬ 56 ≤ i := by omega
          simp [field, a, b]
        have a : i ≤ n - 1 - 0 := by omega
        rw [ite_eq_left (by omega), e, decide_eq_true a, Nat.zero_add]; simp
      · have e : field n false i = true := by simp [field, q.1, q.2]
        have a : n + (i - (n - 1 - 0 + 1)) = i := by omega
        have b : i - (n - 1 - 0 + 1) ≤ 54 - n := by omega
        rw [ite_eq_right (by omega), ite_eq_left (by omega), a, e, decide_eq_true b, user i q.1]; simp
      · subst q
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), f55, user 55 (by omega)]
        simp
      · have a : 56 + (i - (n - 1 - 0 + 1) - (54 - n + 1) - 1) = i := by omega
        have b : i - (n - 1 - 0 + 1) - (54 - n + 1) - 1 ≤ 63 - 56 := by omega
        have e : field n false i = true := by simp [field, q.1, q.2]; try omega
        have a' : 56 + (i - (n - 1 - 0 + 1) - (55 - n) - 1) = i := by omega
        have b' : i - (n - 1 - 0 + 1) - (55 - n) - 1 ≤ 63 - 56 := by omega
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), e]
        first
          | rw [a, decide_eq_true b, user i (by omega)]
          | rw [a', decide_eq_true b', user i (by omega)]
        simp
  · refine ends_mac L h9 (plain56 l1 l2 p p user (fun _ _ => rfl) (fun i a _ => user i (by omega))) fun u hu => ?_
    rw [skip_fix user (by
      intro i hi q
      rw [bit_put _ _ _ _ _ (by omega) hi, ite_eq_right (by omega), bit_cast rfl, bit_put _ _ _ _ _ (by rw [nat_checked]; omega) hi, nat_checked, ite_eq_right (by omega), zeros_bit])]
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    refine ends_bind (fF2 u hu) ?_
    split
    all_goals
      refine ends_pure hu ?_
      bitwise l1 l2 i hi
      rw [xbit i hi]
      have f55 : field n true 55 = false := by simp [field]
      have reg : i < n ∨ (n ≤ i ∧ i ≤ 54) ∨ i = 55 ∨ (56 ≤ i ∧ i ≤ 63) := by omega
      rcases reg with q | q | q | q
      · have e : field n true i = false := by
          have a : ¬ n ≤ i := by omega
          have b : ¬ 56 ≤ i := by omega
          simp [field, a, b]
        have a : i ≤ n - 1 - 0 := by omega
        rw [ite_eq_left (by omega), e, decide_eq_true a, Nat.zero_add]; simp
      · have e : field n true i = true := by simp [field, q.1, q.2]
        have a : n + (i - (n - 1 - 0 + 1)) = i := by omega
        have b : i - (n - 1 - 0 + 1) ≤ 54 - n := by omega
        rw [ite_eq_right (by omega), ite_eq_left (by omega), a, e, decide_eq_true b, user i q.1]; simp
      · subst q
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), f55, user 55 (by omega)]
        simp
      · have a : 56 + (i - (n - 1 - 0 + 1) - (54 - n + 1) - 1) = i := by omega
        have b : i - (n - 1 - 0 + 1) - (54 - n + 1) - 1 ≤ 63 - 56 := by omega
        have e : field n true i = false := by simp [field, q.1, q.2]; try omega
        have a' : 56 + (i - (n - 1 - 0 + 1) - (55 - n) - 1) = i := by omega
        have b' : i - (n - 1 - 0 + 1) - (55 - n) - 1 ≤ 63 - 56 := by omega
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), e]
        first
          | rw [a, decide_eq_true b, user i (by omega)]
          | rw [a', decide_eq_true b', user i (by omega)]
        simp
end CertiFFI.Card.Walk.Pac
end
