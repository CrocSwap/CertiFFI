/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimFacts
import CertiFFI.Card.Entry.CallSafety.AssumedConsistent
/-! # What a description reads is fixed by the state at the call (second half of `JointClaimNever`)
`finds_fixed`: two readings of one state agree in the contents of all areas that the function reads, in the lengths, the variables and errno. So a sound and fair description asks the same of both. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

variable {E E' : Env} {s : State} {base : BitVec 64} {own : Own} {hist : History}

theorem blocks_fixed : (bs : List Block) → {x y : Ins bs} → All E s bs x → All E' s bs y → SameBlocks bs x y
  | [], _, _, _, _ => trivial
  | b :: bs, x, y, a, c => by
    refine ⟨?_, blocks_fixed bs a.2 c.2⟩
    have no : ∀ {F u}, BlockGiven b F s u → b.place.absent s → False :=
      fun g h => g.some (absent_zero s b.place h)
    have one : b.use.reads = true → ∀ {u v}, BlockGiven b E s u → BlockGiven b E' s v → u = v := by
      intro reads u v g h
      have r : b.use = .read ∨ b.use = .update := by simpa [Use.reads] using reads
      exact contents_one b.parts (g.read r).2.1 (h.read r).2.1
    have a := a.1
    have c := c.1
    obtain ⟨place, size, align, parts, use, null, loose⟩ := b
    cases null with
    | false =>
      split
      · exact one ‹_› a c
      · rfl
    | true =>
      rcases hx : x.1 with _ | x1 <;> rcases hy : y.1 with _ | y1 <;> simp only [OrNull.option, hx, hy] at a c
      · split <;> rfl
      · exact (no c a).elim
      · exact (no a c).elim
      · split
        · exact congrArg some (one ‹_› a c)
        · rfl

/-- A shorter complete text would have a stop element strictly inside the longer text,
or it would already have reached their common limit. -/
theorem text_le {k : Nat} {V : Bytes} {p : BitVec 64} {stop : Ranges} {lim : Option Nat}
    {xs ys : List (BitVec (k * 8))}
    (a : ∃ b z, xs = b ++ z.toList ∧ EndsAt stop lim b z)
    (c : ∃ b z, ys = b ++ z.toList ∧ EndsAt stop lim b z)
    (u : StoreLoop.Words V p k xs) (v : StoreLoop.Words V p k ys) : ys.length ≤ xs.length := by
  obtain ⟨b, z, rfl, _, ez⟩ := a
  obtain ⟨d, t, rfl, clean, et⟩ := c
  by_cases lt : (b ++ z.toList).length < (d ++ t.toList).length
  · exfalso
    cases z with
    | none =>
      cases lim <;> cases t <;> simp_all only [Option.toList_none, Option.toList_some, List.length_append,
        List.length_nil, List.length_cons] <;> omega
    | some z =>
      have hit : stop.has z.toNat := by cases lim with
        | none => exact ez
        | some n => exact ez.1
      have hd : b.length < d.length := by cases t <;> simp at lt <;> omega
      have hb : b.length < (b ++ (some z).toList).length := by simp
      have h := word_one (u b.length hb) (v b.length (Nat.lt_trans hb lt))
      have he : z = d[b.length] := by
        simpa [List.getElem?_append_left hd, hd] using h
      rw [he] at hit
      exact clean _ (List.getElem_mem hd) hit
  · omega

def ArrayChecks (as_ : List ArrayArg) : Prop :=
  ∀ a ∈ as_, 0 < a.size ∧ a.length ≠ .given ∧ (a.use.reads = true ∨ a.length.settled = true)

theorem array_length_fixed {a : ArrayArg} {x y : List (BitVec (a.size * 8))}
    (ok : 0 < a.size ∧ a.length ≠ .given ∧ (a.use.reads = true ∨ a.length.settled = true))
    (g : ArrayGiven a E s x) (h : ArrayGiven a E' s y) : x.length = y.length := by
  obtain ⟨pos, ng, r⟩ := ok
  have c := g.count
  have d := h.count
  cases e : a.length <;> simp only [e] at c d
  all_goals first
    | exact c.symm.trans d
    | exact c.trans d.symm
    | exact (ng e).elim
    | (apply Nat.eq_of_mul_eq_mul_left pos
       have l := g.low
       have m := h.low
       have k := congrArg BitVec.toNat (c.symm.trans d)
       simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at k
       omega)
    | (have read : a.use = .read ∨ a.use = .update := by simpa [e, Length.settled, Use.reads] using r
       exact Nat.le_antisymm (text_le d c (h.read read).2 (g.read read).2)
         (text_le c d (g.read read).2 (h.read read).2))

theorem supply_some_nil : (i : Nat) → (as_ : List ArrayArg) → {x : Rows as_} →
    Supply E s as_ x → SupplySome [] E s i as_ x
  | _, [], _, _ => trivial
  | i, _ :: more, _, h => ⟨by simpa using h.1, supply_some_nil (i+1) more h.2⟩

theorem supplies_some {l : List Nat} {as_ : List ArrayArg} {x : Rows as_} (h : Supplies l E s as_ x) :
    SupplySome l E s 0 as_ x := by
  cases l with
  | nil => exact supply_some_nil 0 as_ h
  | cons => exact h

theorem rows_fixed {l : List Nat} : (i : Nat) → (as_ : List ArrayArg) → ArrayChecks as_ →
    {x y : Rows as_} → SupplySome l E s i as_ x → SupplySome l E' s i as_ y → SameArrays as_ x y
  | _, [], _, _, _, _, _ => trivial
  | i, a :: more, ok, x, y, g, h => by
    refine ⟨?_, rows_fixed (i+1) more (fun b m => ok b (List.mem_cons_of_mem _ m)) g.2 h.2⟩
    have gx := g.1
    have hy := h.1
    by_cases n : i ∈ l ∧ a.place.address s = 0
    · rw [ite_eq_left n] at gx hy
      rw [gx, hy]
      split <;> rfl
    · rw [ite_eq_right n] at gx hy
      have len := array_length_fixed (ok a List.mem_cons_self) gx hy
      cases r : a.use.reads with
      | false => exact len
      | true =>
        have read : a.use = .read ∨ a.use = .update := by simpa [Use.reads] using r
        exact words_one len (gx.read read).2 (hy.read read).2

theorem vars_fixed : (vs : List Variable) → {x y : Before vs} →
    VariablesGiven base E s vs x → VariablesGiven base E' s vs y → x = y
  | [], _, _, _, _ => rfl
  | v :: vs, _, _, g, h => Prod.ext (contents_one v.parts g.1.read.2 h.1.read.2) (vars_fixed vs g.2 h.2)

theorem errno_fixed : (e : Bool) → {x y : Errno e} →
    ErrnoGiven own hist E s e x → ErrnoGiven own hist E' s e y → x = y
  | false, _, _, _, _ => rfl
  | true, _, _, g, h => word_one (n := 4) g.2.2.2.2.2.2 h.2.2.2.2.2.2

theorem codes_fixed : (cs : List CodedArg) → (∀ c ∈ cs, c.Settled) → {x y : Codes cs} →
    CodedAll s cs x → CodedAll s cs y → x = y
  | [], _, _, _, _, _ => rfl
  | c :: cs, ok, _, _, g, h => Prod.ext (CodedGiven.unique (ok c List.mem_cons_self) g.1 h.1)
      (codes_fixed cs (fun b m => ok b (List.mem_cons_of_mem _ m)) g.2 h.2)

theorem Described.same_self (d : Described) (x : Args) : d.SameArguments x x := by
  refine ⟨fun _ _ => rfl, fun a _ => ?_, fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  split
  · rfl
  · trivial

variable {d : Described} {value : d.Model} {H : Header} {a : Assumption}
abbrev Described.Input (d : Described) := Held d.blocks d.arrays d.vars d.errno d.coded
abbrev Described.Output (d : Described) := Gives d.answer d.float d.blocks d.arrays d.vars d.errno

theorem array_checks (sound : Assumption.sound H a = true) (said : a.says = .described d) :
    ArrayChecks d.arrays := by
  unfold Assumption.sound at sound
  rw [said] at sound
  simp only [Bool.and_eq_true] at sound
  have rows := sound.2.1.1.1.1.1.1.1.2
  intro b hb
  have k := List.all_eq_true.1 rows b hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.or_eq_true] at k
  exact ⟨k.1.1.1, k.1.2, k.2⟩

/-- All inputs of a fair model agree, even for two different access environments. -/
theorem finds_fixed (sound : Assumption.sound H a = true) (said : a.says = .described d)
    (fair : Says.Fair (.described d) value) {m m' : d.Input}
    (g : d.Finds base own hist E s m) (h : d.Finds base own hist E' s m') :
    SameBlocks d.blocks m.blocks m'.blocks ∧ SameArrays d.arrays m.arrays m'.arrays ∧
    m.vars = m'.vars ∧ m.errno = m'.errno ∧ m.coded = m'.coded ∧
    value (seen d.floats s) m = value (seen d.floats s) m' := by
  have b := blocks_fixed d.blocks g.1 h.1
  have ar := rows_fixed 0 d.arrays (array_checks sound said) (supplies_some g.2.1) (supplies_some h.2.1)
  have v := vars_fixed d.vars g.2.2.2.1 h.2.2.2.1
  have e := errno_fixed d.errno g.2.2.2.2.1 h.2.2.2.2.1
  have c := codes_fixed d.coded fair.1 g.2.2.1 h.2.2.1
  exact ⟨b, ar, v, e, c, (fair.2.2 _ _ m m' (d.same_self _) rfl b ar v e c).1⟩
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
