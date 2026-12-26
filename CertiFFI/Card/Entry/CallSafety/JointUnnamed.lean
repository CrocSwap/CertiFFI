/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.WorksRules
public import CertiFFI.Card.Entry.CallSafety.StructClaim
public import CertiFFI.Card.Entry.RecordedScope

/-! Two bridges to the form in which the joint uses a callee, `Works` without a number of steps: from `Works` with one, and from
`ReadsBlocks`, the certificate that main makes for functions that only read structs. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
open Claim (Code)
open Claim.Memory
set_option autoImplicit false

theorem unnamed {f : Code} {reaches : List Code} {blocks : List Block} {arrays : List ArrayArg} {inputs : List RegBits}
    {meet : List (Nat × Nat × Meet)} {free18 : Bool} {kept : Nat} {answer : Answer} {results : List RegBits}
    {allowed : State → Ins blocks → Rows arrays → Prop} {stack steps : State → Ins blocks → Rows arrays → Nat}
    {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}
    (h : Works f reaches blocks arrays inputs meet free18 kept answer results allowed stack (some steps) value) :
    Works f reaches blocks arrays inputs meet free18 kept answer results allowed stack none value := by
  intro plan E s loaded good det start numbers xs given ys supply allow n all lent sep low link
  obtain ⟨t, rest⟩ := h plan E s loaded good det start numbers xs given ys supply allow lent sep low link
  exact ⟨_, t, rest⟩

/-- A struct of a `ReadsBlocks` certificate as a block of `Works`: only read, every value permitted. -/
abbrev part (p : Claim.Part) : Part := ⟨p.offset, p.size, p.count, []⟩
abbrev reader (b : Claim.Block) : Block := ⟨.reg b.reg, b.size, b.align, b.parts.map part, .read, b.null, false⟩

/-- The same contents in the type of the older certificate. -/
def old : (ps : List Claim.Part) → Contents (ps.map part) → Claim.Contents ps
  | [], _ => ()
  | _ :: ps, x => (x.1, old ps x.2)
def oldOrNull (ps : List Claim.Part) : (null : Bool) → OrNull null (Contents (ps.map part)) → Claim.OrNull null (Claim.Contents ps)
  | true, x => Option.map (old ps) x
  | false, x => old ps x
def oldIns : (bs : List Claim.Block) → Ins (bs.map reader) → Claim.Ins bs
  | [], _ => ()
  | b :: bs, x => (oldOrNull b.parts b.null x.1, oldIns bs x.2)
/-- Nothing comes back for structs that are only read. -/
def noOuts : (bs : List Claim.Block) → Outs (bs.map reader)
  | [] => ()
  | _ :: bs => ((), noOuts bs)

theorem old_holds {V : Bytes} {p : BitVec 64} : (ps : List Claim.Part) → (x : Contents (ps.map part)) →
    Claim.Memory.Holds V p (ps.map part) x → Claim.Holds V p ps (old ps x)
  | [], _, _ => trivial
  | _ :: ps, x, h => ⟨h.1, old_holds ps x.2 h.2⟩

theorem old_given {E : Env} {s : State} (b : Claim.Block) (x : Contents (b.parts.map part)) (h : BlockGiven (reader b) E s x) :
    Claim.BlockGiven b s (old b.parts x) :=
  ⟨h.some, h.aligned, (h.read (Or.inl rfl)).1, old_holds b.parts x (h.read (Or.inl rfl)).2.1⟩

theorem old_all {E : Env} {s : State} : (bs : List Claim.Block) → (xs : Ins (bs.map reader)) → All E s (bs.map reader) xs →
    Claim.All s bs (oldIns bs xs)
  | [], _, _ => trivial
  | ⟨r, size, align, ps, true⟩ :: bs, (none, xs), h => ⟨h.1, old_all bs xs h.2⟩
  | ⟨r, size, align, ps, true⟩ :: bs, (some x, xs), h => ⟨old_given ⟨r, size, align, ps, true⟩ x ⟨h.1.some, h.1.low, h.1.aligned, h.1.read, h.1.write⟩, old_all bs xs h.2⟩
  | ⟨r, size, align, ps, false⟩ :: bs, (x, xs), h => ⟨old_given ⟨r, size, align, ps, false⟩ x h.1, old_all bs xs h.2⟩

/-- The older certificate touches the same bytes. -/
theorem old_areas {s : State} {q : BitVec 64} : (bs : List Claim.Block) → (xs : Ins (bs.map reader)) →
    Claim.InAreas (Claim.areas s bs (oldIns bs xs)) q → InAreas (areas s (bs.map reader) xs) q
  | [], _, ⟨_, mem, _⟩ => absurd mem List.not_mem_nil
  | ⟨r, size, align, ps, null⟩ :: bs, (x, xs), ⟨a, mem, h⟩ => by
    rcases List.mem_cons.mp mem with rfl | mem
    · refine ⟨_, List.mem_cons_self, ?_⟩
      cases null
      · exact h
      · cases x <;> exact h
    · obtain ⟨c, hc, h'⟩ := old_areas bs xs ⟨a, mem, h⟩
      exact ⟨c, List.mem_cons_of_mem _ hc, h'⟩

theorem old_after {s : State} : (bs : List Claim.Block) → (xs : Ins (bs.map reader)) →
    BlocksAfter s (Claim.memory s) (bs.map reader) xs (noOuts bs)
  | [], _ => trivial
  | ⟨r, size, align, ps, false⟩ :: bs, (x, xs) => ⟨Or.inl rfl, old_after bs xs⟩
  | ⟨r, size, align, ps, true⟩ :: bs, (none, xs) => ⟨rfl, old_after bs xs⟩
  | ⟨r, size, align, ps, true⟩ :: bs, (some x, xs) => ⟨Or.inl rfl, old_after bs xs⟩

/-- A function that only reads structs, as a callee of the joint. Its structs may overlap, so nothing is lost: `Works` asks no more
of two structs that are only read. -/
theorem readsWorks {bits kept result : Nat} {f : Code} {bs : List Claim.Block} {steps : State → Claim.Ins bs → Nat}
    {value : State → Claim.Ins bs → BitVec bits} (h : Claim.ReadsBlocks bits f bs kept result steps value) :
    Works f [] (bs.map reader) [] [] [] false kept (.bits result 0 bits) [] (fun _ _ _ => True) (fun _ _ _ => 0) none
      fun s xs _ => (value s (oldIns bs xs), noOuts bs, ()) := by
  intro plan E s loaded good det start _ xs given ys _ _ n all _ _ low link
  obtain ⟨t, run, log, stop, g, last, kept', res⟩ := h plan E s loaded good det start (oldIns bs xs) (old_all bs xs given) low link
  refine ⟨_, t, run, log.widen (fun q hq => ?_), stop, g, _, last, kept', res, (fun _ h => nomatch h), OthersUnchanged.start s _,
    old_after bs xs, trivial⟩
  obtain ⟨a, mem, h⟩ := old_areas bs xs hq
  exact ⟨a, List.mem_cons_of_mem _ (List.mem_append_left _ mem), h⟩

end CertiFFI.Card.Entry.CallSafety.Joint
end
