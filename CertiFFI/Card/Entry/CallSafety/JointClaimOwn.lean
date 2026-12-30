/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimNever
/-! # The assumptions about functions with system calls can all hold together
`described_can_hold`: if every function with system calls in the header is DESCRIBED and deals with no blocks, and no two of them start at one address (or only one function that stands there twice, called from other places, see `Header.Distinct`), then for every start there is a memory of the library with which all these assumptions hold. So they do not contradict each other, and a claim that rests on them is not empty for that reason.
`NeverContradicts` says it for one function and one call; here it is all of them and every call, with ONE relation `comes`.
WHAT IT DOES NOT SAY
1. That the real functions keep their descriptions, or that the machine comes to such a state.
2. Anything about functions that hand out or take back blocks, or about functions of the C library under `.system`.
3. That the assumptions about functions WITHOUT system calls hold: there a run of the code would have to be shown; nor that a quiet function that holds with the memory of the `Example` still holds with this one. So for a header with both kinds nobody has shown that all assumptions fit together.
`example_can_hold` is the same with the premises in the words of `Example`.
"No two start at one address" is needed (by thought; no counterexample is made in Lean): two pointers can be equal, their descriptions can promise different answers, and at a last jump nothing in the state says which one is meant. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- The assumption number `k` of the list is `a`, and its model is `x`. -/
inductive Picks : (l : List Assumption) → Models l → Nat → (a : Assumption) → a.says.Model → Prop
  | here {a : Assumption} {more : List Assumption} {x : a.says.Model} {r : Models more} : Picks (a :: more) (x, r) 0 a x
  | there {a b : Assumption} {more : List Assumption} {x : a.says.Model} {y : b.says.Model} {r : Models more} {k : Nat} : Picks more r k b y → Picks (a :: more) (x, r) (k + 1) b y

theorem Picks.get {l : List Assumption} {ms : Models l} {k : Nat} {a : Assumption} {x : a.says.Model} (p : Picks l ms k a x) : l[k]? = some a := by
  induction p with
  | here => rfl
  | there _ ih => simpa using ih

theorem Picks.same {l : List Assumption} {ms : Models l} {k : Nat} {a b : Assumption} {x : a.says.Model} {y : b.says.Model}
    (p : Picks l ms k a x) (q : Picks l ms k b y) : (⟨a, x⟩ : (a : Assumption) × a.says.Model) = ⟨b, y⟩ := by
  induction p with
  | here => cases q; rfl
  | there _ ih => cases q with | there q => exact ih q

theorem Each.pick {P : (a : Assumption) → a.says.Model → Prop} {l : List Assumption} {ms : Models l} {k : Nat} {a : Assumption} {x : a.says.Model}
    (e : Each P l ms) (p : Picks l ms k a x) : P a x := by
  induction p with
  | here => exact e.1
  | there _ ih => exact ih e.2

theorem EachFrom.of_picks {P : Nat → (a : Assumption) → a.says.Model → Prop} : ∀ (l : List Assumption) (ms : Models l) (n : Nat),
    (∀ k a x, Picks l ms k a x → P (n + k) a x) → EachFrom P n l ms
  | [], _, _, _ => trivial
  | _ :: more, (_, r), n, all => ⟨all 0 _ _ .here, of_picks more r (n + 1) fun k a x p => by
      have := all (k + 1) a x (.there p)
      rwa [show n + (k + 1) = n + 1 + k by omega] at this⟩

theorem EachFrom.pick {P : Nat → (a : Assumption) → a.says.Model → Prop} {l : List Assumption} {ms : Models l} {k : Nat} {a : Assumption} {x : a.says.Model}
    (p : Picks l ms k a x) : ∀ n, EachFrom P n l ms → P (n + k) a x := by
  induction p with
  | here => exact fun _ e => e.1
  | @there _ _ _ _ _ _ k _ ih =>
    intro n e
    have := ih (n + 1) e.2
    rwa [show n + 1 + k = n + (k + 1) by omega] at this

theorem Picks.of_mem {a : Assumption} : ∀ {l : List Assumption} (ms : Models l), a ∈ l → ∃ k x, Picks l ms k a x
  | b :: more, (_, r), m => by
      rcases List.mem_cons.mp m with e | m
      · subst e
        exact ⟨0, _, .here⟩
      · obtain ⟨k, x, p⟩ := of_mem r m
        exact ⟨k + 1, x, .there p⟩

/-- `Comes` says from which place the call came: the only way in is a BL, and that writes x30. -/
theorem Assumption.CalledFrom.of_comes {o : Outside} {fars : List Far} {own : Own} {E : Env} {s v : State} {base target : BitVec 64} {a : Assumption} {how : How} {d : Nat} {h : History}
    (mem : d ∈ a.places how) (c : Comes o fars own E s a.entry how (base + BitVec.ofNat 64 d) target h v) : a.CalledFrom base v := by
  intro only
  simp only [Assumption.onlyCalled, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at only
  obtain ⟨⟨⟨⟨⟨named, _⟩, inner⟩, jumps⟩, _⟩, _⟩ := only
  cases how with
  | inner => rw [Assumption.places, inner] at mem; cases mem
  | last => rw [Assumption.places, jumps] at mem; cases mem
  | call =>
    obtain ⟨u, _, here, goes, _⟩ := c
    cases e : a.entry with
    | behind p => rw [e] at named; cases named
    | behindVar p => rw [e] at named; cases named
    | at_ p =>
      rw [e] at goes
      exact ⟨d, mem, by rw [goes.link, here.1]⟩
/-- A function that deals with blocks stays alone at its address. -/
theorem Assumption.CalledFrom.of_blocks {base : BitVec 64} {a : Assumption} {v : State} (blocks : a.outside.allocates = true ∨ a.outside.isTold = true) : a.CalledFrom base v := by
  intro only
  simp only [Assumption.onlyCalled, Bool.and_eq_true, Bool.not_eq_true'] at only
  rcases blocks with x | x
  · exact absurd (only.1.2.symm.trans x) (by decide)
  · exact absurd (only.2.symm.trans x) (by decide)

theorem Assumption.not_both {base : BitVec 64} {v : State} {a b : Assumption} (apart : ∀ d ∈ a.everywhere, d ∉ b.everywhere)
    (small : ∀ d ∈ a.everywhere, d < 2^54) (small' : ∀ d ∈ b.everywhere, d < 2^54) (only : a.onlyCalled = true) (only' : b.onlyCalled = true)
    (from_ : a.CalledFrom base v) (from' : b.CalledFrom base v) : False := by
  obtain ⟨d, hd, x⟩ := from_ only
  obtain ⟨e, he, y⟩ := from' only'
  have md : d ∈ a.everywhere := by simp [Assumption.everywhere, hd]
  have me : e ∈ b.everywhere := by simp [Assumption.everywhere, he]
  have ld := small d md
  have le := small' e me
  suffices eq : d = e from apart d md (eq ▸ me)
  have same : base + BitVec.ofNat 64 d + 4#64 = base + BitVec.ofNat 64 e + 4#64 := x.symm.trans y
  bv_omega
theorem Assumption.small_of_sound {H : Header} {a : Assumption} (ok : Assumption.sound H a = true) : ∀ d ∈ a.everywhere, d < 2^54 := by
  simp only [Assumption.sound, Bool.and_eq_true] at ok
  intro d m
  have x := List.all_eq_true.mp ok.1.1.2 d m
  simp only [Bool.and_eq_true, decide_eq_true_eq] at x
  exact x.1

/-- Address and place of the call together name the entry. -/
theorem Header.Distinct.same {H : Header} {base : BitVec 64} {s v : State} (sound : ∀ a ∈ H.assumed, Assumption.sound H a = true) (distinct : H.Distinct base s) {j k : Nat} {a b : Assumption}
    (ha : H.assumed[k]? = some a) (hb : H.assumed[j]? = some b) (nz : a.entry.start base s ≠ 0#64) (eq : a.entry.start base s = b.entry.start base s)
    (from_ : a.CalledFrom base v) (from' : b.CalledFrom base v) : k = j := by
  unfold Header.Distinct at distinct
  rw [List.pairwise_iff_getElem] at distinct
  obtain ⟨hk, ea⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj, eb⟩ := List.getElem?_eq_some_iff.mp hb
  have sa := Assumption.small_of_sound (sound a (List.mem_of_getElem? ha))
  have sb := Assumption.small_of_sound (sound b (List.mem_of_getElem? hb))
  rcases Nat.lt_trichotomy k j with lt | same | lt
  · have x := distinct k j hk hj lt
    rw [ea, eb] at x
    obtain ⟨_, oa, ob, y⟩ := x nz eq
    exact (Assumption.not_both y sa sb oa ob from_ from').elim
  · exact same
  · have x := distinct j k hj hk lt
    rw [ea, eb] at x
    obtain ⟨_, ob, oa, y⟩ := x (eq ▸ nz) eq.symm
    exact (Assumption.not_both y sb sa ob oa from' from_).elim

/-- The library's memory as at the start, after all calls. -/
def Own.calm (start : Own) (comes : History → State → State → Dealt → Prop) : Own where
  bytes _ := start.bytes []
  errno := start.errno
  given _ := start.given []
  whole := start.whole
  comes := comes

/-- What can come back from a call that begins in `v`: every state that keeps the description of the function that starts there. -/
def Header.back (H : Header) (models : Models H.assumed) (base : BitVec 64) (start : Own) (E : Env) (s : State) (h : History) (v t : State) (_ : Dealt) : Prop :=
  let own := start.calm fun _ _ _ _ => False
  ∀ k a x, Picks H.assumed models k a x → a.outside ≠ .quiet → v.regs._PC = a.entry.start base s → a.CalledFrom base v → ∀ how, Owed E s a.entry how (a.entry.start base s) a.room v →
    (a.contract x H.caller base own h).Owes a.room E v → Kept a.outside H.signs how (a.contract x H.caller base own h) E a.room v t own h

theorem Owed.pc {E : Env} {s v : State} {e : Entry} {how : How} {target : BitVec 64} {room : Nat} (o : Owed E s e how target room v) : v.regs._PC = target := by
  have t := o.there
  cases e with
  | at_ d => exact t.1
  | behind p => cases how <;> exact t.1
  | behindVar d => cases how <;> exact t.1

/-- What is kept at a call is enough at a last jump, and a call and an inner jump ask for the same. -/
theorem Kept.how {o : Outside} {signs : Bool} {how how' : How} {c : Library.Contract} {E : Env} {room : Nat} {v t : State} {own : Own} {h : History}
    (sys : o ≠ .quiet) (call : how ≠ .last) (k : Kept o signs how c E room v t own h) : Kept o signs how' c E room v t own h := by
  cases o with
  | quiet => exact absurd rfl sys
  | system b =>
    have k : At E v.regs.gpr[30] t ∧ BackSystem c E room v t own h (.system b) ∧ (signs = true → IsaWitness.Std.Agree Pac.kernelLocs (seeReset v).regs (seeReset t).regs) := by
      cases how with
      | last => exact absurd rfl call
      | call | inner => exact k
    cases how' with
    | last => exact k.2.1
    | call | inner => exact k

/-- A contract does not look at `comes`. -/
theorem contract_calm (a : Assumption) (x : a.says.Model) (us : Caller) (base : BitVec 64) (start : Own) (c c' : History → State → State → Dealt → Prop) (h : History) :
    a.contract x us base (start.calm c) h = a.contract x us base (start.calm c') h := by
  obtain ⟨_, _, _, _, _, _, o, w⟩ := a
  cases w with
  | library f => cases f <;> cases o with | quiet => rfl | system b => cases b <;> rfl
  | described d | dealing d _ => cases o with | quiet => rfl | system b => cases b <;> rfl

theorem Kept.calm {signs : Bool} {how : How} {k : Library.Contract} {E : Env} {room : Nat} {v t : State} {start : Own} {c : History → State → State → Dealt → Prop} {h : History}
    (c' : History → State → State → Dealt → Prop) (kept : Kept (.system .none) signs how k E room v t (start.calm c) h) : Kept (.system .none) signs how k E room v t (start.calm c') h := by
  have move : BackSystem k E room v t (start.calm c) h (.system .none) → BackSystem k E room v t (start.calm c') h (.system .none) :=
    fun b => ⟨b.stays, b.sp, b.saved, b.float, b.same, b.gives⟩
  cases how with
  | last => exact move kept
  | call | inner => exact ⟨kept.1, move kept.2.1, kept.2.2⟩

theorem fits_none {H : Header} {a : Assumption} {base : BitVec 64} {own : Own}
    {h : History} {v t : State} {r : Dealt}
    (ok : Assumption.sound H a = true) (none : a.outside = .system .none)
    (x : a.says.Model) : a.says.Fits base own h v t r x := by
  obtain ⟨_,_,_,_,_,_,o,w⟩ := a
  change o = .system .none at none
  subst o
  cases w with
  | library _ | described _ => trivial
  | dealing _ _ => simp [Assumption.sound] at ok

theorem described_can_hold (H : Header) (models : Models H.assumed) (base : BitVec 64) (start : Own) (E : Env) (s : State)
    (sound : ∀ a ∈ H.assumed, Assumption.sound H a = true) (fair : Each (fun a m => a.says.Fair m) H.assumed models) (safe : E.Safe)
    (plain : ∀ a ∈ H.assumed, a.outside ≠ .quiet → a.outside = .system .none ∧ a.says.described? = true)
    (code : ∀ a ∈ H.assumed, a.outside ≠ .quiet → a.entry.start base s ≠ 0#64 →
      (∃ i, E.code (a.entry.start base s) i) ∧ (a.entry.pointer = true → Through.Apart (a.entry.start base s) (H.code base :: H.reaches base)))
    (distinct : H.Distinct base s) :
    ∃ own : Own, own.errno = start.errno ∧ (∀ q, own.whole q ↔ start.whole q) ∧ (∀ q, own.bytes [] q ↔ start.bytes [] q) ∧
      (∀ p m, own.given [] p m ↔ start.given [] p m) ∧ own.Steady ∧ (∀ h c, own.GoesOn h c .quiet) ∧
      ∀ touch, EachFrom (fun k a value => a.outside ≠ .quiet → a.Holds value H.caller base own E s (H.code base :: H.reaches base)
        (H.fars base own s) touch k) 0 H.assumed models := by
  refine ⟨start.calm (H.back models base start E s), rfl, fun _ => .rfl, fun _ => .rfl, fun _ _ => .rfl, fun _ _ => ⟨fun _ => .rfl, fun _ _ => .rfl⟩,
    fun _ _ => ⟨fun _ => .rfl, fun _ _ => .rfl⟩, fun touch => .of_picks _ _ _ ?_⟩
  intro k a x pick sys there
  have mem : a ∈ H.assumed := List.mem_of_getElem? pick.get
  obtain ⟨none, desc⟩ := plain a mem sys
  refine ⟨(code a mem sys there).1, (code a mem sys there).2, ?_⟩
  intro how d md h v comes_ owed owes _
  have from_ : a.CalledFrom base v := .of_comes md comes_
  have only : ∀ t, Kept a.outside H.signs how (a.contract x H.caller base (start.calm fun _ _ _ _ => False) h) E a.room v t (start.calm fun _ _ _ _ => False) h →
      Kept a.outside H.signs how (a.contract x H.caller base (start.calm (H.back models base start E s)) h) E a.room v t (start.calm (H.back models base start E s)) h := by
    intro t kept
    rw [contract_calm a x H.caller base start _ (fun _ _ _ _ => False) h]
    rw [none] at kept ⊢
    exact kept.calm _
  have can (stays : a.says.mayEnd = false) : ∃ t, Library.Returned v.regs.gpr[30] v.regs.SP_EL0 t ∧ ∀ how', Owed E s a.entry how' (a.entry.start base s) a.room v →
      Kept a.outside H.signs how' (a.contract x H.caller base (start.calm fun _ _ _ _ => False) h) E a.room v t (start.calm fun _ _ _ _ => False) h := by
    have one := fun how' o => never_contradicts H a x base (start.calm fun _ _ _ _ => False) E s v how' h mem (sound a mem) desc (fair.pick pick) safe o owes stays
    by_cases call : ∃ how', how' ≠ .last ∧ Owed E s a.entry how' (a.entry.start base s) a.room v
    · obtain ⟨how', ne, o⟩ := call
      obtain ⟨t, ret, kept⟩ := one how' o
      exact ⟨t, ret, fun _ _ => kept.how sys ne⟩
    · have last : ∀ how', Owed E s a.entry how' (a.entry.start base s) a.room v → how' = .last := fun how' o => Classical.byContradiction fun ne => call ⟨how', ne, o⟩
      obtain ⟨t, ret, kept⟩ := one how owed
      exact ⟨t, ret, fun how' o => by rw [last how' o, ← last how owed]; exact kept⟩
  refine ⟨Answers.of (fun stays => ?_) ?_, ?_⟩
  · obtain ⟨t, ret, kept⟩ := can stays
    refine ⟨t, .none, ?_⟩
    rw [none]
    refine ⟨ret, ?_, rfl⟩
    intro j b y other sys' pc from' how' o due
    have e : k = j := distinct.same sound pick.get other.get there (owed.pc.symm.trans pc) from_ from'
    subst e
    cases pick.same other
    exact kept how' o
  · intro t r ret
    have came : (start.calm (H.back models base start E s)).comes h v t r := by
      rw [none] at ret
      exact ret.2.1
    exact only t (came k a x pick sys owed.pc from_ how owed owes)
  · intro t r _
    rw [none]
    refine ⟨⟨fun _ => .rfl, fun _ _ => .rfl⟩, ?_⟩
    exact fits_none (sound a mem) none x

/-- `described_can_hold` for the call of an `Example`: `named`, `behind` and `distinct` are parts of it, and `own` is the memory that its author chose. -/
theorem example_can_hold (H : Header) (models : Models H.assumed) (base : BitVec 64) (own : Own) (E : Env) (s : State) (fars : List Far) (touch : History → BitVec 64 → Prop)
    (sound : ∀ a ∈ H.assumed, Assumption.sound H a = true) (fair : Each (fun a m => a.says.Fair m) H.assumed models) (safe : E.Safe)
    (plain : ∀ a ∈ H.assumed, a.outside ≠ .quiet → a.outside = .system .none ∧ a.says.described? = true)
    (behind : EachFrom (fun k a value => a.entry.pointer = true → a.Holds value H.caller base own E s (H.code base :: H.reaches base) fars touch k) 0 H.assumed models)
    (named : ∀ a ∈ H.assumed, a.entry.pointer = false → ∃ i, E.code (a.entry.start base s) i) (distinct : H.Distinct base s) :
    ∃ own' : Own, own'.errno = own.errno ∧ (∀ q, own'.whole q ↔ own.whole q) ∧ (∀ q, own'.bytes [] q ↔ own.bytes [] q) ∧
      (∀ p m, own'.given [] p m ↔ own.given [] p m) ∧ own'.Steady ∧ (∀ h c, own'.GoesOn h c .quiet) ∧
      ∀ touch, EachFrom (fun k a value => a.outside ≠ .quiet → a.Holds value H.caller base own' E s (H.code base :: H.reaches base)
        (H.fars base own' s) touch k) 0 H.assumed models := by
  refine described_can_hold H models base own E s sound fair safe plain ?_ distinct
  intro a mem _ there
  cases pointer : a.entry.pointer with
  | false => exact ⟨named a mem pointer, nofun⟩
  | true =>
    obtain ⟨k, x, p⟩ := Picks.of_mem models mem
    have holds := EachFrom.pick p 0 behind pointer there
    exact ⟨holds.1, fun _ => holds.2.1 pointer⟩
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
