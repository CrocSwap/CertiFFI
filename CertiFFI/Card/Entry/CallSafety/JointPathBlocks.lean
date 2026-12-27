/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.PathCalls
public import CertiFFI.Card.Entry.CallSafety.WorksRules

/-! A call on one path of a certified caller, to a function whose certificate is `Works`: it gets structs, arrays and
numbers. The callee is known by this certificate only. -/
open IsaWitness.Release.Export.KitMem (Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.PathCall
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open Versions (Effect Apart SameOn)
open IsaWitness.Release.Export.KitMem (Untagged)
open Claim (Code Loaded only)
open Claim.Memory
set_option autoImplicit false

variable {plan : AccessPlan} {E E' : Env} {scope : VA → Prop} {base target pc : BitVec 64}
  {t : Listing.Text} {width : Nat → Nat} {i k : Nat} {f : Code} {reaches : List Code}
  {s u v : State} {out : StateSnap}

/-- `size` bytes from `p` on that the callee may read: allowed at the caller's entry, and there in the snapshot before the
BL. The snapshot can differ from the entry, for example in the caller's own frame or in a struct that it has written. -/
theorem grantAt {p : BitVec 64} {size : Nat} (enter : Entry E target pc s out v)
    (normal : Access.Normal s p size) (there : ∀ j < size, (out.V (p + BitVec.ofNat 64 j)).isSome) :
    Access.ReadGrant v p size := by
  refine ⟨⟨normal.low, fun j hj => enter.regs.walks.normal (normal.normal j hj)⟩, fun j hj => ?_⟩
  have low := normal.low
  have plain : Untagged (p + BitVec.ofNat 64 j) := by
    refine CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt ?_
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have same : Claim.memory v (p + BitVec.ofNat 64 j) = out.V (p + BitVec.ofNat 64 j) := enter.memoryAt plain
  have h := there j hj
  rw [← same] at h
  exact h

/-- The fields that the callee declares hold in its own memory what they hold in the snapshot before the BL. -/
theorem holdsAt {p : BitVec 64} {size : Nat} (enter : Entry E target pc s out v) (low : p.toNat + size ≤ 2^55) :
    (ps : List Part) → (x : Contents ps) → (∀ q ∈ ps, q.offset + q.size * q.count ≤ size) →
    Claim.Memory.Holds out.V p ps x → Claim.Memory.Holds (Claim.memory v) p ps x := by
  intro ps x fit h
  refine Claim.Memory.Holds.carry (size := size) ?_ ps x fit h
  intro j hj
  refine enter.memoryAt (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt ?_)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A struct for a callee that only reads it. The callee has its own layout `b`: `x` is what THESE fields hold in the
caller's snapshot. So a callee with another layout than the caller needs a proof about its own fields. The struct can lie
anywhere, also inside a struct of the caller. -/
theorem blockAt {b : Block} {r : Nat} {x : Contents b.parts} (enter : Entry E target pc s out v)
    (use : b.use = .read) (place : b.place = .reg r) (ne : r ≠ 30)
    (some : Claim.reg 64 out.g r ≠ 0) (aligned : (Claim.reg 64 out.g r).toNat % b.align = 0)
    (normal : Access.Normal s (Claim.reg 64 out.g r) b.size)
    (there : ∀ j < b.size, (out.V (Claim.reg 64 out.g r + BitVec.ofNat 64 j)).isSome)
    (fit : ∀ q ∈ b.parts, q.offset + q.size * q.count ≤ b.size)
    (holds : Claim.Memory.Holds out.V (Claim.reg 64 out.g r) b.parts x) (valid : Valid b.parts x) : BlockGiven b E' v x := by
  have start : b.base v = Claim.reg 64 out.g r := by
    rw [Block.base, place]
    exact enter.argAt ne 64
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, ?_, valid⟩, fun w => absurd use w⟩
  · rw [start]; exact some
  · rw [start]; exact normal.low
  · rw [start]; exact aligned
  · rw [start]; exact grantAt enter normal there
  · rw [start]; exact holdsAt enter normal.low b.parts x fit holds

/-- The areas of a callee: its stack bytes, its structs, its arrays. -/
abbrev calleeAreas (blocks : List Block) (arrays : List ArrayArg) (n : Nat) (v : State) (xs : Ins blocks)
    (ys : Rows arrays) : List Area :=
  ⟨true, below v n, n⟩ :: (areas v blocks xs ++ arrayAreas v arrays ys)

/-- What the caller shows at the entry of a callee with the certificate `Works`: the premises of `Works`, in its order. -/
structure Supplied (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits) (meet : List (Nat × Nat × Meet))
    (allowed : State → Ins blocks → Rows arrays → Prop) (stack : State → Ins blocks → Rows arrays → Nat)
    (E : Env) (v : State) (xs : Ins blocks) (ys : Rows arrays) : Prop where
  numbers : ∀ w ∈ inputs, w.ok v.regs.gpr
  structs : All E v blocks xs
  rows : Supply E v arrays ys
  permitted : allowed v xs ys
  lent : stack v xs ys ≠ 0 → StackGiven (stack v xs ys) E v
  apart : ApartAll meet (calleeAreas blocks arrays (stack v xs ys) v xs ys)

/-- What a callee with the certificate `Works` leaves, seen by the caller: `w` is the caller's next snapshot. A snapshot
says nothing about bytes at tagged addresses, so the contents speak of `V`, which is `w.V` at all others. -/
structure Left (blocks : List Block) (arrays : List ArrayArg) (answer : Answer) (results : List RegBits) (free18 : Bool)
    (kept n : Nat) (next : BitVec 64) (v : State) (out w : StateSnap) (xs : Ins blocks) (ys : Rows arrays)
    (value : answer.Value × Outs blocks × Results arrays) : Prop where
  sp : w.sp = out.sp
  flags : w.fl = none
  result : answer.Holds v w.g value.1 (lengths arrays ys)
  ranges : ∀ b ∈ results, b.ok w.g
  saved : ∀ j (hj : j < 31), kept ≤ j → j ≠ 30 → (free18 = true → j ≠ 18) → w.g[j] = out.g[j]
  link : w.g[30] = next
  others : ∀ q, (∀ a ∈ calleeAreas blocks arrays n v xs ys, a.written = true → ¬ Claim.bytes a.start a.size q) →
    w.V q = out.V q
  written : ∃ V : Bytes, (∀ q, Untagged q → w.V q = V q) ∧ BlocksAfter v V blocks xs value.2.1 ∧
    ArraysAfter v V arrays ys value.2.2

/-- BL, callee, RET, for a callee with the certificate `Works` and a named number of instructions. -/
theorem callWorks {blocks : List Block} {arrays : List ArrayArg} {inputs : List RegBits} {meet : List (Nat × Nat × Meet)}
    {free18 : Bool} {kept : Nat} {answer : Answer} {results : List RegBits}
    {allowed : State → Ins blocks → Rows arrays → Prop} {stack steps : State → Ins blocks → Rows arrays → Nat}
    {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (loaded : Loaded plan E (f :: reaches)) (live : 0 < f.text.count)
    (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (back : ∀ c ∈ f :: reaches, c.returnsTo (Layout.pc base t i + 4#64) = true)
    (cursor : At E (Layout.pc base t i) u) (path : Run E k s u) (snap : atSnap s out u)
    (cert : Works f reaches blocks arrays inputs meet free18 kept answer results allowed stack (some steps) value)
    (saves : kept ≤ 30) (xs : Ins blocks) (ys : Rows arrays)
    (given : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      Supplied blocks arrays inputs meet allowed stack (only E (f :: reaches) (Layout.pc base t i + 4#64)) v xs ys)
    (inside : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      ∀ q, InAreas (calleeAreas blocks arrays (stack v xs ys) v xs ys) q → scope q) :
    ∃ v d w, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧
      Run E (steps v xs ys + 1) u d ∧ Recorded plan E scope (steps v xs ys + 1) u d ∧
      At E (Layout.pc base t i + 4#64) d ∧ atSnap s w d ∧
      Left blocks arrays answer results free18 kept (stack v xs ys) (Layout.pc base t i + 4#64) v out w xs ys
        (value v xs ys) := by
  have claim : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      Claim.Returns plan (only E (f :: reaches) (Layout.pc base t i + 4#64)) v scope (steps v xs ys) fun z =>
        ∃ g V, atState v g v.regs.SP_EL0 none V z ∧ KeptAbi free18 kept v g ∧
          answer.Holds v g (value v xs ys).1 (lengths arrays ys) ∧ (∀ w ∈ results, w.ok g) ∧
          OthersUnchanged v (calleeAreas blocks arrays (stack v xs ys) v xs ys) V ∧
          BlocksAfter v V blocks xs (value v xs ys).2.1 ∧ ArraysAfter v V arrays ys (value v xs ys).2.2 := by
    intro v enter low link
    have h := given v enter
    obtain ⟨d, run, log, rest⟩ := cert plan (only E (f :: reaches) (Layout.pc base t i + 4#64)) v (Claim.only_loaded loaded)
      (Claim.only_safe good back) (Claim.only_det det) (Claim.only_at live enter.regs.cursor) h.numbers xs h.structs ys
      h.rows h.permitted h.lent h.apart low link
    exact ⟨d, run, log.widen (inside v enter), rest⟩
  obtain ⟨v, d, enter, ⟨g, V, last, saved, res, ranges, others, blocksAfter, arraysAfter⟩, body, log, atNext⟩ :=
    call (n := fun v => steps v xs ys) caller good det loaded live ok back cursor path snap claim
  obtain ⟨w, after, regs, sp, flags, low, high⟩ := seen enter last
  subst regs
  refine ⟨v, d, w, enter, body, log, atNext, after, sp, flags, res, ranges, ?_, ?_, ?_, V, low, blocksAfter, arraysAfter⟩
  · intro j hj le ne free
    refine Eq.trans ?_ (enter.regs.regs j hj ne)
    cases free18
    · exact saved j hj le
    · exact saved j hj le (free rfl)
  · refine Eq.trans ?_ enter.regs.link
    cases free18
    · exact saved 30 (by decide) saves
    · exact saved 30 (by decide) saves (by decide)
  · intro q far
    by_cases plain : Untagged q
    · exact (low q plain).trans ((others q far).trans (enter.memoryAt plain))
    · exact high q plain

/-- A callee that writes nothing and uses no stack leaves every byte as it was. -/
theorem Left.same {blocks : List Block} {arrays : List ArrayArg} {answer : Answer} {results : List RegBits} {free18 : Bool}
    {kept : Nat} {next : BitVec 64} {w : StateSnap} {xs : Ins blocks} {ys : Rows arrays}
    {value : answer.Value × Outs blocks × Results arrays}
    (h : Left blocks arrays answer results free18 kept 0 next v out w xs ys value)
    (reads : ∀ a ∈ areas v blocks xs ++ arrayAreas v arrays ys, a.written = false) : w.V = out.V := by
  funext q
  refine h.others q ?_
  intro a mem written
  rcases List.mem_cons.mp mem with rfl | mem
  · rintro ⟨j, hj, _⟩
    exact Nat.not_lt_zero j hj
  · rw [reads a mem] at written
    exact absurd written (by decide)

end CertiFFI.Card.Entry.CallSafety.PathCall
end
