/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimRules
import CertiFFI.Card.Entry.CallSafety.LibraryCRules
/-! Library calls in a proof with the joint claim: `Rest.call`, filled in for a function of the C library. A proof made with these rules is CONDITIONAL on the assumption in the header. `L` is the library's own memory: nothing is known about it behind a call. -/
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety.Claim.Library (Behind Lent Stack Order untagged_at)
open CertiFFI.Card.Entry.CallSafety.Claim.Library.C (NoZero firstAt)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop} {fars : List Far} {lands : List (BitVec 64)} {Done : History → State → Prop} {s : State} {h : History} {pc : BitVec 64} {out : StateSnap}

/-- `c` is the contract `b` of the library, perhaps with more in what it gives. -/
structure Says.Is (c b : Library.Contract) (v : State) : Prop where
  owes : ∀ room E, b.Owes room E v → c.Owes room E v
  gives : ∀ d, c.Gives v d → b.Gives v d
  changes : ∀ q, c.Changes v q → b.Changes v q

theorem Says.Is.quiet {a : Assumption} (quiet : a.outside = .quiet)
    (model : a.says.Model) (us : Caller) (base : BitVec 64) (own : Own) (h : History) (v : State) :
    Says.Is (a.contract model us base own h) (a.says.contract us.library base own h model) v := by
  constructor
  · exact fun _ _ due => ⟨due, by rw [quiet]; trivial⟩
  · exact fun _ gave => gave.1
  · rintro q (hit | taken)
    · exact hit
    · rw [quiet] at taken
      exact False.elim taken

/-- The library's memory is the same at every moment (`quiet`). -/
theorem Own.steady {own : Own} (lasts : own.Steady) (starts : own.Starts []) (h : History) (q : BitVec 64) : own.bytes h q ↔ own.whole q :=
  ((lasts [] h).1 q).trans (starts q).symm

theorem Own.steady_eq {own : Own} (lasts : own.Steady) (starts : own.Starts []) (h : History) : own.bytes h = own.whole := funext fun q => propext (own.steady lasts starts h q)

/-- An area of the claim is a source at a BL, also AFTER an earlier library call: only the stack and the library's memory may have changed since the entry. -/
theorem source_later {F room : Nat} {L : BitVec 64 → Prop} {p : BitVec 64} {xs : List (BitVec 8)} (t : Library.C.Lent L (F + room) s p xs) (sp : out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 F)
    (far : ∀ q, ¬ L q → ¬ Stack (F + room) s q → out.V q = memory s q) : Library.C.Source L s room out p xs := by
  refine ⟨t.some, ⟨t.area.low, fun i hi => ⟨fun j hj => ?_, (t.area.read i hi).normal, (t.area.read i hi).low⟩, fun i hi bad => t.area.clear i hi (Library.lent_in sp bad)⟩, t.away⟩
  have old := (t.area.read i hi).bytes j hj
  obtain rfl : j = 0 := by omega
  rw [BitVec.add_zero] at old ⊢
  exact (far _ (t.away i hi) (t.area.clear i hi)).trans old

/-- A text of the header, ended by a zero byte and without a limit, is what the C library wants of a string. -/
theorem text_lent {r : Nat} {L : BitVec 64 → Prop} {room : Nat} {xs : List (BitVec (1 * 8))} (given : ArrayGiven ⟨1, .reg r, .upTo [(0, 0)] none, .read⟩ E s xs)
    (some : arg 64 s r ≠ 0#64) (clear : ∀ i < xs.length, ¬ Stack room s (arg 64 s r + BitVec.ofNat 64 i)) (away : ∀ i < xs.length, ¬ L (arg 64 s r + BitVec.ofNat 64 i)) :
    ∃ ys : List (BitVec 8), xs = ys ++ [0#8] ∧ Library.C.NoZero ys ∧ Library.C.Lent L room s (arg 64 s r) (ys ++ [0#8]) := by
  obtain ⟨before, last, cut, plain, ends⟩ := given.count
  have low : (arg 64 s r).toNat + 1 * xs.length ≤ 2^55 := given.low
  obtain ⟨grant, words⟩ := given.read (.inl rfl)
  cases last with
  | none => exact ends.elim
  | some z =>
    have stop : z = 0#8 := by
      rcases ends with e | ⟨r, m, a, b⟩
      · cases e
      · cases List.mem_singleton.mp m
        exact BitVec.eq_of_toNat_eq (Nat.le_antisymm b a)
    subst stop
    have whole : xs = before ++ [0#8] := cut
    subst whole
    refine ⟨before, rfl, fun b m e => plain b m ?_, some, ⟨by omega, fun i hi => ?_, clear⟩, away⟩
    · subst e; exact .inr ⟨(0, 0), List.mem_singleton.mpr rfl, Nat.le_refl _, Nat.le_refl _⟩
    · have view := words i hi
      have small : i < 1 * (before ++ [0#8]).length := by omega
      refine ⟨fun j hj => ?_, fun j hj => ?_, ?_⟩
      · have w := view j hj
        rw [Nat.one_mul, List.getElem?_eq_getElem hi, Option.getD_some] at w
        exact w
      · obtain rfl : j = 0 := by omega
        rw [BitVec.add_zero]
        exact grant.normal i small
      · have n := BitVec.toNat_add (arg 64 s r) (BitVec.ofNat 64 i)
        rw [n, BitVec.toNat_ofNat]
        have := Nat.mod_le ((arg 64 s r).toNat + i % 2^64) (2^64)
        have := Nat.mod_le i (2^64)
        omega

/-- For any function of the library: `Rest.call`, with the library's memory `own.whole` in the place of its bytes at the moment of the call. -/
theorem Rest.library {b : Library.C.Bytes → Library.Contract} {k : Nat} {target : BitVec 64} {room : Nat} {c : Library.Contract} {signs : Bool} {distance : Nat} {own : Own} (good : E.Safe) (det : CodeDet E.code)
    (lasts : own.Steady) (starts : own.Starts []) (is : ∀ v, Says.Is c (b (own.bytes h)) v)
    (assume : ∀ v, Comes .quiet fars own E s (.at_ distance) .call pc target h v → Owed E s (.at_ distance) .call target room v → c.Owes room E v → Behaves .quiet signs .call c E room v own h)
    (site : CallSite plan E fars s k pc target room out) (owes : ∀ v, PathCall.Entry E target pc s out v → (b own.whole).Owes room E v)
    (rest : ∀ v d w, PathCall.Entry E target pc s out v → (b own.whole).Gives v d → w.g = d.regs.gpr → (∀ q, Untagged q → w.V q = memory d q) → Behind room out ((b own.whole).Changes v) w →
      Rest plan E scope fars Done s (⟨k, v, d, .none⟩ :: h) (pc + 4#64) w lands) : Rest plan E scope fars Done s h pc out lands := by
  have is' : ∀ v, Says.Is c (b own.whole) v := fun v => own.steady_eq lasts starts h ▸ is v
  refine Rest.call good det assume site (fun v ent => (is' v).owes room E (owes v ent)) ?_
  intro v d w ent gives regs mem behind
  exact rest v d w ent ((is' v).gives d gives) regs mem ⟨behind.sp, behind.saved, fun q no far => behind.same q (fun a => no ((is' v).changes q a)) far⟩

/-! ## The eight functions
For quiet calls `is` follows from `Says.Is.quiet`: the contract of the assumption is the library's, and it says a little more. -/
section
variable {k : Nat} {target : BitVec 64} {room : Nat} {c : Library.Contract} {signs : Bool} {distance : Nat} {own : Own} (good : E.Safe) (det : CodeDet E.code)
  (lasts : own.Steady) (starts : own.Starts [])
  (assume : ∀ v, Comes .quiet fars own E s (.at_ distance) .call pc target h v → Owed E s (.at_ distance) .call target room v → c.Owes room E v → Behaves .quiet signs .call c E room v own h)
  (site : CallSite plan E fars s k pc target room out)
include good det lasts starts assume site

/-- `strlen(x0)`: returns `xs.length` in `x0`. No byte outside `own.whole` and the callee's stack changes. -/
theorem Rest.strlen {xs : List (BitVec 8)}
    (nz : NoZero xs) (src : Library.C.Source own.whole s room out out.g[0] (xs ++ [0#8]))
    (is : ∀ v, Says.Is c (Library.C.strlen (own.bytes h)) v)
    (rest : ∀ v d w, w.g[0] = BitVec.ofNat 64 xs.length → Behind room out own.whole w →
      Rest plan E scope fars Done s (⟨k, v, d, .none⟩ :: h) (pc + 4#64) w lands) :
    Rest plan E scope fars Done s h pc out lands := by
  have a0 := fun {v} (ent : PathCall.Entry E target pc s out v) => ent.regs.regs 0 (by decide) (by decide)
  have one := fun {v} (ent : PathCall.Entry E target pc s out v) =>
    (show Library.C.Lent own.whole room v v.regs.gpr[0] (xs ++ [0#8]) by rw [a0 ent]; exact src.lent ent)
  refine Rest.library (b := Library.C.strlen) good det lasts starts is assume site (fun v ent => ⟨xs, nz, one ent⟩) ?_
  intro v d w enter gives regs _ behind
  have g : d.regs.gpr[0] = BitVec.ofNat 64 xs.length := gives xs nz (one enter).area.none
  exact rest v d w (by rw [regs]; exact g) (behind)

/-- `strcmp(x0, x1)`: only the sign of `w0` is known behind it; of the upper half of `x0` nothing.
No byte outside `own.whole` and the callee's stack changes. -/
theorem Rest.strcmp {xs ys : List (BitVec 8)}
    (nx : NoZero xs) (ny : NoZero ys)
    (first : Library.C.Source own.whole s room out out.g[0] (xs ++ [0#8]))
    (second : Library.C.Source own.whole s room out out.g[1] (ys ++ [0#8]))
    (is : ∀ v, Says.Is c (Library.C.strcmp (own.bytes h)) v)
    (rest : ∀ v d w, ((w.g[0].setWidth 32).toInt = 0 ↔ xs = ys) → ((w.g[0].setWidth 32).toInt < 0 ↔ List.Lex (fun a b => a.toNat < b.toNat) xs ys) → Behind room out own.whole w →
      Rest plan E scope fars Done s (⟨k, v, d, .none⟩ :: h) (pc + 4#64) w lands) :
    Rest plan E scope fars Done s h pc out lands := by
  have a0 := fun {v} (ent : PathCall.Entry E target pc s out v) => ent.regs.regs 0 (by decide) (by decide)
  have a1 := fun {v} (ent : PathCall.Entry E target pc s out v) => ent.regs.regs 1 (by decide) (by decide)
  have one := fun {v} (ent : PathCall.Entry E target pc s out v) =>
    (show Library.C.Lent own.whole room v v.regs.gpr[0] (xs ++ [0#8]) by rw [a0 ent]; exact first.lent ent)
  have two := fun {v} (ent : PathCall.Entry E target pc s out v) =>
    (show Library.C.Lent own.whole room v v.regs.gpr[1] (ys ++ [0#8]) by rw [a1 ent]; exact second.lent ent)
  refine Rest.library (b := Library.C.strcmp) good det lasts starts is assume site (fun v ent => ⟨xs, ys, nx, ny, one ent, two ent⟩) ?_
  intro v d w enter gives regs _ behind
  have g : Order d xs ys := gives xs ys nx ny (one enter).area.none (two enter).area.none
  exact rest v d w (by rw [regs]; exact g.equal) (by rw [regs]; exact g.less) (behind)

/-- `strchr(x0, x1)`: returns the first address of the lowest byte of `x1` in `xs ++ [0#8]`, or `0`.
No byte outside `own.whole` and the callee's stack changes. -/
theorem Rest.strchr {xs : List (BitVec 8)}
    (nz : NoZero xs) (src : Library.C.Source own.whole s room out out.g[0] (xs ++ [0#8]))
    (is : ∀ v, Says.Is c (Library.C.strchr (own.bytes h)) v)
    (rest : ∀ v d w, w.g[0] = firstAt out.g[0] (out.g[1].setWidth 8) (xs ++ [0#8]) → Behind room out own.whole w →
      Rest plan E scope fars Done s (⟨k, v, d, .none⟩ :: h) (pc + 4#64) w lands) :
    Rest plan E scope fars Done s h pc out lands := by
  have a0 := fun {v} (ent : PathCall.Entry E target pc s out v) => ent.regs.regs 0 (by decide) (by decide)
  have a1 := fun {v} (ent : PathCall.Entry E target pc s out v) => ent.regs.regs 1 (by decide) (by decide)
  have one := fun {v} (ent : PathCall.Entry E target pc s out v) =>
    (show Library.C.Lent own.whole room v v.regs.gpr[0] (xs ++ [0#8]) by rw [a0 ent]; exact src.lent ent)
  refine Rest.library (b := Library.C.strchr) good det lasts starts is assume site (fun v ent => ⟨xs, nz, one ent⟩) ?_
  intro v d w enter gives regs _ behind
  have g : d.regs.gpr[0] = firstAt v.regs.gpr[0] (v.regs.gpr[1].setWidth 8) (xs ++ [0#8]) :=
    gives xs nz (one enter).area.none
  rw [a0 enter, a1 enter] at g
  exact rest v d w (by rw [regs]; exact g) (behind)

/-- `memcmp(x0, x1, x2)`: only the sign of `w0` is known behind it; of the upper half of `x0` nothing.
No byte outside `own.whole` and the callee's stack changes. -/
theorem Rest.memcmp {xs ys : List (BitVec 8)}
    (count : out.g[2].toNat = xs.length) (long : ys.length = xs.length)
    (first : Library.C.Source own.whole s room out out.g[0] xs) (second : Library.C.Source own.whole s room out out.g[1] ys)
    (is : ∀ v, Says.Is c (Library.C.memcmp (own.bytes h)) v)
    (rest : ∀ v d w, ((w.g[0].setWidth 32).toInt = 0 ↔ xs = ys) → ((w.g[0].setWidth 32).toInt < 0 ↔ List.Lex (fun a b => a.toNat < b.toNat) xs ys) → Behind room out own.whole w →
      Rest plan E scope fars Done s (⟨k, v, d, .none⟩ :: h) (pc + 4#64) w lands) :
    Rest plan E scope fars Done s h pc out lands := by
  have a0 := fun {v} (ent : PathCall.Entry E target pc s out v) => ent.regs.regs 0 (by decide) (by decide)
  have a1 := fun {v} (ent : PathCall.Entry E target pc s out v) => ent.regs.regs 1 (by decide) (by decide)
  have a2 := fun {v} (ent : PathCall.Entry E target pc s out v) => ent.regs.regs 2 (by decide) (by decide)
  have one := fun {v} (ent : PathCall.Entry E target pc s out v) =>
    (show Library.C.Lent own.whole room v v.regs.gpr[0] xs by rw [a0 ent]; exact first.lent ent)
  have two := fun {v} (ent : PathCall.Entry E target pc s out v) =>
    (show Library.C.Lent own.whole room v v.regs.gpr[1] ys by rw [a1 ent]; exact second.lent ent)
  have len := fun {v} (ent : PathCall.Entry E target pc s out v) =>
    (show xs.length = v.regs.gpr[2].toNat by rw [a2 ent]; exact count.symm)
  refine Rest.library (b := Library.C.memcmp) good det lasts starts is assume site (fun v ent => ⟨xs, ys, len ent, long.trans (len ent), one ent, two ent⟩) ?_
  intro v d w enter gives regs _ behind
  have g : Order d xs ys := gives xs ys (one enter).area.none (two enter).area.none (len enter) (long.trans (len enter))
  exact rest v d w (by rw [regs]; exact g.equal) (by rw [regs]; exact g.less) (behind)

/-- `memmove(x0, x1, x2)`: source and target may overlap. Behind it the target holds `xs` (the bytes
that stood at `x1` before the call), `x0` is as before, and no byte outside target, `own.whole`, and the
callee's stack changes. -/
theorem Rest.memmove {xs : List (BitVec 8)}
    (count : out.g[2].toNat = xs.length)
    (source : Library.C.Source own.whole s room out out.g[1] xs)
    (dest : Library.C.Dest own.whole E s room out out.g[0] xs.length)
    (is : ∀ v, Says.Is c (Library.C.memmove (own.bytes h)) v)
    (rest : ∀ v d w, w.g[0] = out.g[0] → (∀ i (h : i < xs.length), w.V (out.g[0] + BitVec.ofNat 64 i) = some xs[i]) → Behind room out (Library.C.Writes own.whole out.g[0] xs.length) w →
      Rest plan E scope fars Done s (⟨k, v, d, .none⟩ :: h) (pc + 4#64) w lands) :
    Rest plan E scope fars Done s h pc out lands := by
  have a0 := fun {v} (ent : PathCall.Entry E target pc s out v) => ent.regs.regs 0 (by decide) (by decide)
  have a1 := fun {v} (ent : PathCall.Entry E target pc s out v) => ent.regs.regs 1 (by decide) (by decide)
  have a2 := fun {v} (ent : PathCall.Entry E target pc s out v) => ent.regs.regs 2 (by decide) (by decide)
  refine Rest.library (b := Library.C.memmove) good det lasts starts is assume site (fun v ent => by
    have len : v.regs.gpr[2].toNat = xs.length := by rw [a2 ent]; exact count
    have src : Library.C.Lent own.whole room v v.regs.gpr[1] xs := by rw [a1 ent]; exact source.lent ent
    have dst : Library.C.Target own.whole room E v v.regs.gpr[0] v.regs.gpr[2].toNat := by rw [a0 ent, len]; exact dest.targetOf ent
    exact ⟨⟨xs, len.symm, src⟩, dst⟩) ?_
  intro v d w enter gives regs mem behind
  have g : d.regs.gpr[0] = v.regs.gpr[0] ∧
      ∀ i < v.regs.gpr[2].toNat, memory d (v.regs.gpr[0] + BitVec.ofNat 64 i) = memory v (v.regs.gpr[1] + BitVec.ofNat 64 i) := gives
  rw [a0 enter, a1 enter, a2 enter, count] at g
  have changes : (Library.C.memmove own.whole).Changes v = Library.C.Writes own.whole out.g[0] xs.length := by
    show Library.C.Writes own.whole v.regs.gpr[0] v.regs.gpr[2].toNat = _
    rw [a0 enter, a2 enter, count]
  refine rest v d w (by rw [regs]; exact g.1) (fun i hi => ?_) (changes ▸ behind)
  exact (mem _ (untagged_at dest.target.low hi)).trans ((g.2 i hi).trans ((source.source.area enter).byte hi))

/-- `memcpy(x0, x1, x2)`: as `memmove`, with `apart` guaranteeing source and target share no byte. -/
theorem Rest.memcpy {xs : List (BitVec 8)}
    (count : out.g[2].toNat = xs.length)
    (source : Library.C.Source own.whole s room out out.g[1] xs)
    (dest : Library.C.Dest own.whole E s room out out.g[0] xs.length)
    (apart : ∀ i < xs.length, ∀ j < xs.length, out.g[0] + BitVec.ofNat 64 i ≠ out.g[1] + BitVec.ofNat 64 j)
    (is : ∀ v, Says.Is c (Library.C.memcpy (own.bytes h)) v)
    (rest : ∀ v d w, w.g[0] = out.g[0] → (∀ i (h : i < xs.length), w.V (out.g[0] + BitVec.ofNat 64 i) = some xs[i]) → Behind room out (Library.C.Writes own.whole out.g[0] xs.length) w →
      Rest plan E scope fars Done s (⟨k, v, d, .none⟩ :: h) (pc + 4#64) w lands) :
    Rest plan E scope fars Done s h pc out lands := by
  have a0 := fun {v} (ent : PathCall.Entry E target pc s out v) => ent.regs.regs 0 (by decide) (by decide)
  have a1 := fun {v} (ent : PathCall.Entry E target pc s out v) => ent.regs.regs 1 (by decide) (by decide)
  have a2 := fun {v} (ent : PathCall.Entry E target pc s out v) => ent.regs.regs 2 (by decide) (by decide)
  refine Rest.library (b := Library.C.memcpy) good det lasts starts is assume site (fun v ent => by
    have len : v.regs.gpr[2].toNat = xs.length := by rw [a2 ent]; exact count
    have src : Library.C.Lent own.whole room v v.regs.gpr[1] xs := by rw [a1 ent]; exact source.lent ent
    have dst : Library.C.Target own.whole room E v v.regs.gpr[0] v.regs.gpr[2].toNat := by rw [a0 ent, len]; exact dest.targetOf ent
    have far : ∀ i < v.regs.gpr[2].toNat, ∀ j < v.regs.gpr[2].toNat,
        v.regs.gpr[0] + BitVec.ofNat 64 i ≠ v.regs.gpr[1] + BitVec.ofNat 64 j := by
      rw [a0 ent, a1 ent, len]; exact apart
    exact ⟨⟨⟨xs, len.symm, src⟩, dst⟩, far⟩) ?_
  intro v d w enter gives regs mem behind
  have g : d.regs.gpr[0] = v.regs.gpr[0] ∧
      ∀ i < v.regs.gpr[2].toNat, memory d (v.regs.gpr[0] + BitVec.ofNat 64 i) = memory v (v.regs.gpr[1] + BitVec.ofNat 64 i) := gives
  rw [a0 enter, a1 enter, a2 enter, count] at g
  have changes : (Library.C.memcpy own.whole).Changes v = Library.C.Writes own.whole out.g[0] xs.length := by
    show Library.C.Writes own.whole v.regs.gpr[0] v.regs.gpr[2].toNat = _
    rw [a0 enter, a2 enter, count]
  refine rest v d w (by rw [regs]; exact g.1) (fun i hi => ?_) (changes ▸ behind)
  exact (mem _ (untagged_at dest.target.low hi)).trans ((g.2 i hi).trans ((source.source.area enter).byte hi))

/-- `memset(x0, x1, x2)`: behind it each byte of the target is the lowest byte of `x1`, `x0` is as
before, and no byte outside target, `own.whole`, and the callee's stack changes. -/
theorem Rest.memset {n : Nat}
    (count : out.g[2].toNat = n)
    (dest : Library.C.Dest own.whole E s room out out.g[0] n)
    (is : ∀ v, Says.Is c (Library.C.memset (own.bytes h)) v)
    (rest : ∀ v d w, w.g[0] = out.g[0] → (∀ i < n, w.V (out.g[0] + BitVec.ofNat 64 i) = some (out.g[1].setWidth 8)) → Behind room out (Library.C.Writes own.whole out.g[0] n) w →
      Rest plan E scope fars Done s (⟨k, v, d, .none⟩ :: h) (pc + 4#64) w lands) :
    Rest plan E scope fars Done s h pc out lands := by
  have a0 := fun {v} (ent : PathCall.Entry E target pc s out v) => ent.regs.regs 0 (by decide) (by decide)
  have a1 := fun {v} (ent : PathCall.Entry E target pc s out v) => ent.regs.regs 1 (by decide) (by decide)
  have a2 := fun {v} (ent : PathCall.Entry E target pc s out v) => ent.regs.regs 2 (by decide) (by decide)
  refine Rest.library (b := Library.C.memset) good det lasts starts is assume site (fun v ent => by
    show Library.C.Target own.whole room E v v.regs.gpr[0] v.regs.gpr[2].toNat
    rw [a0 ent, a2 ent, count]; exact dest.targetOf ent) ?_
  intro v d w enter gives regs mem behind
  have g : d.regs.gpr[0] = v.regs.gpr[0] ∧
      ∀ i < v.regs.gpr[2].toNat, memory d (v.regs.gpr[0] + BitVec.ofNat 64 i) = some (v.regs.gpr[1].setWidth 8) := gives
  rw [a0 enter, a1 enter, a2 enter, count] at g
  have changes : (Library.C.memset own.whole).Changes v = Library.C.Writes own.whole out.g[0] n := by
    show Library.C.Writes own.whole v.regs.gpr[0] v.regs.gpr[2].toNat = _
    rw [a0 enter, a2 enter, count]
  exact rest v d w (by rw [regs]; exact g.1) (fun i hi => (mem _ (untagged_at dest.target.low hi)).trans (g.2 i hi)) (changes ▸ behind)

/-- `__errno_location()`: returns the address of `errno` in x0. The four bytes there lie in the library's memory and stay as they are. No byte outside the rest of that memory and the callee's stack changes. -/
theorem Rest.errnoLocation (is : ∀ v, Says.Is c (Library.C.errnoLocation (own.bytes h) own.errno) v)
    (rest : ∀ v d w, w.g[0] = own.errno → (∀ q, InFootX own.errno 4 q → own.whole q) → Behind room out (fun q => own.whole q ∧ ¬ InFootX own.errno 4 q) w →
      Rest plan E scope fars Done s (⟨k, v, d, .none⟩ :: h) (pc + 4#64) w lands) : Rest plan E scope fars Done s h pc out lands := by
  refine Rest.library (b := fun L => Library.C.errnoLocation L own.errno) good det lasts starts is assume site (fun _ _ => trivial) ?_
  intro v d w _ gives regs _ behind
  exact rest v d w (by rw [regs]; exact gives.1) gives.2 behind
end
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
