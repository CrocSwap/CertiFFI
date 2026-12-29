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

variable {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop} {fars : List Far} {Done : History → State → Prop} {s : State} {h : History} {pc : BitVec 64} {out : StateSnap}

/-- `c` is the contract `b` of the library, perhaps with more in what it gives. -/
structure Says.Is (c b : Library.Contract) (v : State) : Prop where
  owes : ∀ room E, b.Owes room E v → c.Owes room E v
  gives : ∀ d, c.Gives v d → b.Gives v d
  changes : ∀ q, c.Changes v q → b.Changes v q

/-- The library's memory is the same at every moment (`quiet`). -/
theorem Own.steady {own : Own} (lasts : own.Lasting .quiet) (starts : own.Starts s .quiet) (v : State) (q : BitVec 64) : own.bytes v q ↔ own.whole q :=
  ((lasts v s).1 q).trans (starts q).symm

theorem Own.steady_eq {own : Own} (lasts : own.Lasting .quiet) (starts : own.Starts s .quiet) (v : State) : own.bytes v = own.whole := funext fun q => propext (own.steady lasts starts v q)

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
    (lasts : own.Lasting .quiet) (starts : own.Starts s .quiet) (is : ∀ v, Says.Is c (b (own.bytes v)) v)
    (assume : ∀ v, Comes .quiet own E s (.at_ distance) .call pc target v → Owed E s (.at_ distance) .call target room v → c.Owes room E v → Behaves .quiet signs .call c E room v)
    (site : CallSite plan E fars s k pc target room out) (owes : ∀ v, PathCall.Entry E target pc s out v → (b own.whole).Owes room E v)
    (rest : ∀ v d w, PathCall.Entry E target pc s out v → (b own.whole).Gives v d → w.g = d.regs.gpr → (∀ q, Untagged q → w.V q = memory d q) → Behind room out ((b own.whole).Changes v) w →
      Rest plan E scope fars Done s (⟨k, v, d⟩ :: h) (pc + 4#64) w) : Rest plan E scope fars Done s h pc out := by
  have is' : ∀ v, Says.Is c (b own.whole) v := fun v => own.steady_eq lasts starts v ▸ is v
  refine Rest.call good det assume site (fun v ent => (is' v).owes room E (owes v ent)) ?_
  intro v d w ent gives regs mem behind
  exact rest v d w ent ((is' v).gives d gives) regs mem ⟨behind.sp, behind.saved, fun q no far => behind.same q (fun a => no ((is' v).changes q a)) far⟩

/-! ## strlen
`is` is always `fun _ => ⟨fun _ _ h => h, fun _ h => h.1, fun _ h => h⟩`: the contract of the assumption is the library's, and it says a little more. -/
section
variable {k : Nat} {target : BitVec 64} {room : Nat} {c : Library.Contract} {signs : Bool} {distance : Nat} {own : Own} (good : E.Safe) (det : CodeDet E.code)
  (lasts : own.Lasting .quiet) (starts : own.Starts s .quiet)
  (assume : ∀ v, Comes .quiet own E s (.at_ distance) .call pc target v → Owed E s (.at_ distance) .call target room v → c.Owes room E v → Behaves .quiet signs .call c E room v)
  (site : CallSite plan E fars s k pc target room out)
include good det lasts starts assume site

/-- `strlen(x0)`: returns `xs.length` in `x0`. No byte outside `own.whole` and the callee's stack changes. -/
theorem Rest.strlen {xs : List (BitVec 8)}
    (nz : NoZero xs) (src : Library.C.Source own.whole s room out out.g[0] (xs ++ [0#8]))
    (is : ∀ v, Says.Is c (Library.C.strlen (own.bytes v)) v)
    (rest : ∀ v d w, w.g[0] = BitVec.ofNat 64 xs.length → Behind room out own.whole w →
      Rest plan E scope fars Done s (⟨k, v, d⟩ :: h) (pc + 4#64) w) :
    Rest plan E scope fars Done s h pc out := by
  have a0 := fun {v} (ent : PathCall.Entry E target pc s out v) => ent.regs.regs 0 (by decide) (by decide)
  have one := fun {v} (ent : PathCall.Entry E target pc s out v) =>
    (show Library.C.Lent own.whole room v v.regs.gpr[0] (xs ++ [0#8]) by rw [a0 ent]; exact src.lent ent)
  refine Rest.library (b := Library.C.strlen) good det lasts starts is assume site (fun v ent => ⟨xs, nz, one ent⟩) ?_
  intro v d w enter gives regs _ behind
  have g : d.regs.gpr[0] = BitVec.ofNat 64 xs.length := gives xs nz (one enter).area.none
  exact rest v d w (by rw [regs]; exact g) (behind)

end
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
