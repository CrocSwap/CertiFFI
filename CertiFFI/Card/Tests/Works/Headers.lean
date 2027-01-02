/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.StructClaim
public import CertiFFI.Card.Entry.CallSafety.Works

/-! Headers with the expected answer, and small theorems about the claim `Works`. `works_iff`: for structs that are only read, `Works` says the same
as `Claim` of StructClaim.lean. Here `Block`, `Part`, `BlockGiven` ... are those of Works.lean; `Claim.Block`, `Claim.Part` ... those of StructClaim.lean. -/
@[expose] public noncomputable section
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory.Tests

theorem inAreas_cons {a : Area} {more : List Area} {p : BitVec 64} :
    InAreas (a :: more) p ↔ bytes a.start a.size p ∨ InAreas more p := by
  simp [InAreas]
theorem old_cons {a : Claim.Area} {more : List Claim.Area} {p : BitVec 64} :
    Claim.InAreas (a :: more) p ↔ bytes a.start a.size p ∨ Claim.InAreas more p := by
  simp [Claim.InAreas]

/-! ## 1. First step's claim is a case of `Works`
`works_iff` at the end: for every header of the first step, both claims say the same. -/

def newPart (p : Claim.Part) : Part := ⟨p.offset, p.size, p.count, []⟩
def newBlock (b : Claim.Block) : Block := ⟨.reg b.reg, b.size, b.align, b.parts.map newPart, .read, b.null, false⟩
/-- The same contents, read as those of the first step, and back. -/
def oldContents : (ps : List Claim.Part) → Contents (ps.map newPart) → Claim.Contents ps
  | [], _ => ()
  | _ :: ps, x => (x.1, oldContents ps x.2)
def newContents : (ps : List Claim.Part) → Claim.Contents ps → Contents (ps.map newPart)
  | [], _ => ()
  | _ :: ps, x => (x.1, newContents ps x.2)
theorem old_new : (ps : List Claim.Part) → (x : Claim.Contents ps) → oldContents ps (newContents ps x) = x
  | [], _ => rfl
  | _ :: ps, x => Prod.ext rfl (old_new ps x.2)
def oldOrNull {α β : Type} (f : α → β) : (n : Bool) → OrNull n α → Claim.OrNull n β
  | true, x => Option.map f x
  | false, x => f x
def newOrNull {α β : Type} (f : α → β) : (n : Bool) → Claim.OrNull n α → OrNull n β
  | true, x => Option.map f x
  | false, x => f x
theorem option_old {α β : Type} (f : α → β) : (n : Bool) → (x : OrNull n α) →
    Claim.OrNull.option n (oldOrNull f n x) = (OrNull.option n x).map f
  | true, _ => rfl
  | false, _ => rfl
theorem orNull_old_new {α β : Type} {f : α → β} {g : β → α} (h : ∀ x, g (f x) = x) : (n : Bool) → (x : Claim.OrNull n α) →
    oldOrNull g n (newOrNull f n x) = x
  | true, x => by
    show Option.map g (Option.map f x) = x
    cases x with
    | none => rfl
    | some x => exact congrArg some (h x)
  | false, x => h x
def oldIns : (bs : List Claim.Block) → Ins (bs.map newBlock) → Claim.Ins bs
  | [], _ => ()
  | b :: bs, x => (oldOrNull (oldContents b.parts) b.null x.1, oldIns bs x.2)
def newIns : (bs : List Claim.Block) → Claim.Ins bs → Ins (bs.map newBlock)
  | [], _ => ()
  | b :: bs, x => (newOrNull (newContents b.parts) b.null x.1, newIns bs x.2)
theorem ins_old_new : (bs : List Claim.Block) → (x : Claim.Ins bs) → oldIns bs (newIns bs x) = x
  | [], _ => rfl
  | b :: bs, x => Prod.ext (orNull_old_new (old_new b.parts) b.null x.1) (ins_old_new bs x.2)
/-- Nothing comes back for a block that is only read. -/
def noOuts : (bs : List Claim.Block) → Outs (bs.map newBlock)
  | [] => ()
  | _ :: bs => ((), noOuts bs)

theorem holds_old {V : Bytes} {base : BitVec 64} : (ps : List Claim.Part) → (y : Contents (ps.map newPart)) →
    (Holds V base (ps.map newPart) y ↔ Claim.Holds V base ps (oldContents ps y))
  | [], _ => Iff.rfl
  | _ :: ps, y => and_congr Iff.rfl (holds_old ps y.2)
/-- The first step has no permitted values: `[]` permits all. -/
theorem valid_old : (ps : List Claim.Part) → (y : Contents (ps.map newPart)) → Valid (ps.map newPart) y
  | [], _ => trivial
  | _ :: ps, y => ⟨fun _ _ => Or.inl rfl, valid_old ps y.2⟩
theorem lent_old {b : Claim.Block} {E : Env} {s : State} {y : Contents (b.parts.map newPart)} :
    BlockGiven (newBlock b) E s y ↔ Claim.BlockGiven b s (oldContents b.parts y) :=
  ⟨fun h => ⟨h.some, h.aligned, (h.read (Or.inl rfl)).1, (holds_old b.parts y).1 (h.read (Or.inl rfl)).2.1⟩,
    fun h => ⟨h.some, h.read.low, h.aligned, fun _ => ⟨h.read, (holds_old b.parts y).2 h.holds, valid_old b.parts y⟩,
      fun no => absurd rfl no⟩⟩
theorem all_old {E : Env} {s : State} : (bs : List Claim.Block) → (x : Ins (bs.map newBlock)) →
    (All E s (bs.map newBlock) x ↔ Claim.All s bs (oldIns bs x))
  | [], _ => Iff.rfl
  | ⟨_, _, _, _, false⟩ :: bs, x => and_congr lent_old (all_old bs x.2)
  | ⟨_, _, _, _, true⟩ :: bs, x => by
    obtain ⟨o, x⟩ := x
    cases o with
    | none => exact and_congr Iff.rfl (all_old bs x)
    | some y => exact and_congr lent_old (all_old bs x)
theorem scope_old {s : State} : (bs : List Claim.Block) → (x : Ins (bs.map newBlock)) → (p : BitVec 64) →
    (InAreas (areas s (bs.map newBlock) x) p ↔ Claim.InAreas (Claim.areas s bs (oldIns bs x)) p)
  | [], _, _ => ⟨fun ⟨_, h, _⟩ => absurd h List.not_mem_nil, fun ⟨_, h, _⟩ => absurd h List.not_mem_nil⟩
  | ⟨_, _, _, _, false⟩ :: bs, x, p => by
      show InAreas (⟨false, _, _⟩ :: _) p ↔ Claim.InAreas (⟨false, _, _⟩ :: _) p
      rw [inAreas_cons, old_cons]
      exact or_congr Iff.rfl (scope_old bs x.2 p)
  | ⟨_, _, _, _, true⟩ :: bs, x, p => by
    obtain ⟨o, x⟩ := x
    cases o <;>
    · show InAreas (⟨false, _, _⟩ :: _) p ↔ Claim.InAreas (⟨false, _, _⟩ :: _) p
      rw [inAreas_cons, old_cons]
      exact or_congr Iff.rfl (scope_old bs x p)
/-- The empty stack area adds no byte. -/
theorem scope_all {s : State} (bs : List Claim.Block) (x : Ins (bs.map newBlock)) (a : BitVec 64) :
    InAreas (⟨true, a, 0⟩ :: (areas s (bs.map newBlock) x ++ [])) = Claim.InAreas (Claim.areas s bs (oldIns bs x)) := by
  funext p
  rw [List.append_nil]
  refine propext (inAreas_cons.trans ⟨fun h => ?_, fun h => Or.inr ((scope_old bs x p).2 h)⟩)
  rcases h with ⟨i, hi, _⟩ | h
  · exact absurd hi (Nat.not_lt_zero i)
  · exact (scope_old bs x p).1 h
theorem areas_read {s : State} : (bs : List Claim.Block) → (x : Ins (bs.map newBlock)) →
    ∀ a ∈ areas s (bs.map newBlock) x, a.written = false
  | [], _, _, h => absurd h List.not_mem_nil
  | _ :: bs, x, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · rfl
    · exact areas_read bs x.2 a h
theorem after_read {s : State} {V : Bytes} : (bs : List Claim.Block) → (x : Ins (bs.map newBlock)) →
    BlocksAfter s V (bs.map newBlock) x (noOuts bs)
  | [], _ => trivial
  | ⟨_, _, _, _, false⟩ :: bs, x => ⟨Or.inl rfl, after_read bs x.2⟩
  | ⟨_, _, _, _, true⟩ :: bs, x => by
    obtain ⟨o, x⟩ := x
    cases o with
    | none => exact ⟨rfl, after_read bs x⟩
    | some y => exact ⟨Or.inl rfl, after_read bs x⟩
theorem apart_read {s : State} (bs : List Claim.Block) (x : Ins (bs.map newBlock)) (a : BitVec 64) :
    ApartAll [] (⟨true, a, 0⟩ :: (areas s (bs.map newBlock) x ++ [])) := by
  rw [List.append_nil]
  intro i j hi hj lt
  match i, j, hi, hj, lt with
  | 0, _, _, _, _ => exact Or.inr (Or.inl fun _ _ => Nat.zero_le _)
  | _ + 1, 0, _, _, lt => exact absurd lt (Nat.not_lt_zero _)
  | i + 1, j + 1, hi, hj, _ =>
    exact Or.inl ⟨areas_read bs x _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hi)),
      areas_read bs x _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hj))⟩

/-- The claim of the first step, written with `Works`. -/
def FirstStep (bits : Nat) (f : Code) (blocks : List Claim.Block) (kept result : Nat)
    (steps : State → Claim.Ins blocks → Nat) (value : State → Claim.Ins blocks → BitVec bits) : Prop :=
  Works f [] (blocks.map newBlock) [] [] [] false kept (.bits result 0 bits) [] (fun _ _ _ => True) (fun _ _ _ => 0)
    (some fun s xs _ => steps s (oldIns blocks xs)) (fun s xs _ => (value s (oldIns blocks xs), noOuts blocks, ()))

section
variable {bits : Nat} {f : Code} {blocks : List Claim.Block} {kept result : Nat} {steps : State → Claim.Ins blocks → Nat}
  {value : State → Claim.Ins blocks → BitVec bits}

theorem works_of_reads (h : ReadsBlocks bits f blocks kept result steps value) : FirstStep bits f blocks kept result steps value := by
  intro plan E s loaded safe det start _ xs hx _ _ _ n all _ _
  show Returns plan E s (InAreas (⟨true, below s 0, 0⟩ :: (areas s (blocks.map newBlock) xs ++ []))) (steps s (oldIns blocks xs)) _
  rw [scope_all]
  intro low ret
  obtain ⟨t, ran, rec, pc, g, st, kept', val⟩ := h plan E s loaded safe det start (oldIns blocks xs) ((all_old blocks xs).1 hx) low ret
  exact ⟨t, ran, rec, pc, g, memory s, st, kept', val, fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl, after_read blocks xs, trivial⟩

theorem reads_of_works (h : FirstStep bits f blocks kept result steps value) : ReadsBlocks bits f blocks kept result steps value := by
  intro plan E s loaded safe det start xs hx
  have same := ins_old_new blocks xs
  have r : Returns plan E s (InAreas (⟨true, below s 0, 0⟩ :: (areas s (blocks.map newBlock) (newIns blocks xs) ++ [])))
      (steps s (oldIns blocks (newIns blocks xs))) _ :=
    h plan E s loaded safe det start (fun _ h => absurd h List.not_mem_nil) (newIns blocks xs)
      ((all_old blocks _).2 (by rw [same]; exact hx)) () trivial trivial (fun no => absurd rfl no) (apart_read blocks _ _)
  intro low ret
  obtain ⟨t, ran, rec, pc, g, V, st, kept', val, _, rest, _, _⟩ := r low ret
  have old : V = memory s := by
    funext q
    refine rest q fun a mem written => ?_
    rcases List.mem_cons.1 mem with rfl | mem
    · rintro ⟨i, hi, _⟩; exact absurd hi (Nat.not_lt_zero i)
    · have mem : a ∈ areas s (blocks.map newBlock) (newIns blocks xs) ++ [] := mem
      rw [List.append_nil] at mem
      exact absurd ((areas_read blocks _ a mem).symm.trans written) (by decide)
  subst old
  rw [scope_all, same] at rec
  rw [same] at ran
  have val : reg bits g result = value s (oldIns blocks (newIns blocks xs)) := val
  rw [same] at val
  exact ⟨t, ran, rec, pc, g, st, kept', val⟩

/-- D is a case of E. If a field of `Works` promised less than the first step does, `reads_of_works` would fail. If it asked for more, `works_of_reads`. -/
theorem works_iff : FirstStep bits f blocks kept result steps value ↔ ReadsBlocks bits f blocks kept result steps value :=
  ⟨reads_of_works, works_of_reads⟩
end

/-! ## 2. A byte outside all written areas is unchanged -/

/-- `V` in the claim is only a description. This is about the memory of the final state `t`, for addresses below 2^55. -/
theorem outside_unchanged {s t : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64} {V : Bytes} {all : List Area}
    (st : atState s g sp none V t) (rest : OthersUnchanged s all V) {q : BitVec 64} (low : q.toNat < 2^55)
    (out : ∀ a ∈ all, a.written = true → ¬ bytes a.start a.size q) : memory t q = memory s q :=
  (st.2.2.2.2 q low).trans (rest q out)
/-- So a changed byte outside contradicts the conclusion: no `V` fits. -/
theorem changed_refused {s t : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64} {all : List Area} {q : BitVec 64}
    (low : q.toNat < 2^55) (out : ∀ a ∈ all, a.written = true → ¬ bytes a.start a.size q) (changed : memory t q ≠ memory s q) :
    ¬ ∃ V, atState s g sp none V t ∧ OthersUnchanged s all V :=
  fun ⟨_, st, rest⟩ => changed (outside_unchanged st rest low out)

/-- The same from the claim itself: a function with this claim, called properly, returns with every such byte unchanged. -/
theorem works_outside {f : Code} {reaches : List Code} {blocks : List Block} {arrays : List ArrayArg} {inputs : List RegBits}
    {meet : List (Nat × Nat × Meet)} {free18 : Bool} {kept : Nat} {answer : Answer} {results : List RegBits}
    {allowed : State → Ins blocks → Rows arrays → Prop} {stack : State → Ins blocks → Rows arrays → Nat}
    {steps : State → Ins blocks → Rows arrays → Nat}
    {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}
    (h : Works f reaches blocks arrays inputs meet free18 kept answer results allowed stack (some steps) value)
    {plan : AccessPlan} {E : Env} {s : State} (loaded : Loaded plan E (f :: reaches)) (safe : E.Safe) (det : CodeDet E.code)
    (start : At E (Layout.pc f.pc f.text 0) s) (hw : ∀ w ∈ inputs, w.ok s.regs.gpr) {xs : Ins blocks} (hx : All E s blocks xs)
    {ys : Rows arrays} (hy : Supply E s arrays ys) (ok : allowed s xs ys)
    (given : stack s xs ys ≠ 0 → StackGiven (stack s xs ys) E s)
    (apart : ApartAll meet (⟨true, below s (stack s xs ys), stack s xs ys⟩ :: (areas s blocks xs ++ arrayAreas s arrays ys)))
    (low : E.ret.toNat < 2 ^ 55) (ret : s.regs.gpr[30] = E.ret) :
    ∃ t, Run E (steps s xs ys) s t ∧ t.regs._PC = E.ret ∧ ∀ q, q.toNat < 2^55 → ¬ bytes (below s (stack s xs ys)) (stack s xs ys) q →
      (∀ a ∈ areas s blocks xs ++ arrayAreas s arrays ys, a.written = true → ¬ bytes a.start a.size q) → memory t q = memory s q := by
  have r : Returns plan E s _ (steps s xs ys) _ := h plan E s loaded safe det start hw xs hx ys hy ok given apart
  obtain ⟨t, ran, _, pc, g, V, st, _, _, _, rest, _, _⟩ := r low ret
  refine ⟨t, ran, pc, fun q lowq outStack out => outside_unchanged st rest lowq fun a mem written => ?_⟩
  rcases List.mem_cons.1 mem with rfl | mem
  · exact outStack
  · exact out a mem written

/-- Bytes between the fields of a written block stay as they are, unless the header says `loose`. -/
theorem padding_unchanged {s t : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64} {V : Bytes} {b : Block} {y : Contents b.parts}
    (st : atState s g sp none V t) (after : WrittenBlock s b V y) (tight : b.loose = false) {j : Nat} (hj : j < b.size)
    (gap : ¬ inPart b.parts j) (low : (b.base s + BitVec.ofNat 64 j).toNat < 2^55) :
    memory t (b.base s + BitVec.ofNat 64 j) = memory s (b.base s + BitVec.ofNat 64 j) :=
  (st.2.2.2.2 _ low).trans (after.2.2 tight j hj gap)

/-! ## 3. A returned position outside the array -/

theorem elementAt_outside {s : State} {g : Vector (BitVec 64) 31} {size ptr r i : Nat} {n : Nat → Nat} (out : n ptr < i) :
    ¬ (Answer.elementAt size ptr r).Holds s g i n := fun h => absurd h.1 (Nat.not_le_of_lt out)
theorem found_outside {s : State} {g : Vector (BitVec 64) 31} {size ptr r i : Nat} {n : Nat → Nat} (out : n ptr ≤ i) :
    ¬ (Answer.found size ptr r).Holds s g (some i) n := fun h => absurd (h.1 i rfl) (Nat.not_lt_of_le out)
/-- Why the bound is in the claim: position 2^61 of an array of 8-byte elements has the address of position 0. -/
theorem address_wraps (s : State) (ptr : Nat) : element 8 ptr s (2 ^ 61) = element 8 ptr s 0 := by
  unfold element
  rw [show BitVec.ofNat 64 (8 * 2 ^ 61) = BitVec.ofNat 64 (8 * 0) by decide]
/-- `lengths` gives the length of the right array, also if it is the second one; for a register without an array 0. -/
example (xs : List (BitVec (8 * 8))) (ys : List (BitVec (4 * 8))) :
    let more : List ArrayArg := [⟨8, .reg 0, .reg 1, .read⟩, ⟨4, .reg 2, .reg 1, .read⟩]
    lengths more (xs, ys, ()) 0 = xs.length ∧ lengths more (xs, ys, ()) 2 = ys.length ∧ lengths more (xs, ys, ()) 1 = 0 :=
  ⟨rfl, rfl, rfl⟩
/-- With no array at x`ptr`, only position 0 is left, and `found` can only say `none`. -/
example {s : State} {g : Vector (BitVec 64) 31} {size ptr r i : Nat} : ¬ (Answer.found size ptr r).Holds s g (some i) (lengths [] ()) :=
  found_outside (Nat.zero_le i)

/-! ## 4. Written blocks at one place: the claim is empty there, so the header check must refuse them -/

theorem same_start_not_apart {p : BitVec 64} {n m : Nat} (hn : 0 < n) (hm : 0 < m) : ¬ Versions.Apart p n p m := by
  intro h
  have h := h 0 hm
  simp at h
  omega
abbrev cell (r : Nat) (use : Use) : Block := ⟨.reg r, 8, 8, [⟨0, 8, 1, []⟩], use, false, false⟩
/-- Two updated blocks in x0, and nothing declared: the claim holds for EVERY code, model and number of steps. -/
theorem empty_claim (f : Code) (steps : State → Ins [cell 0 .update, cell 0 .update] → Rows [] → Nat)
    (value : State → Ins [cell 0 .update, cell 0 .update] → Rows [] → BitVec 64 × Outs [cell 0 .update, cell 0 .update] × Results []) :
    Works f [] [cell 0 .update, cell 0 .update] [] [] [] false 18 (.bits 0 0 64) [] (fun _ _ _ => True) (fun _ _ _ => 0) (some steps) value := by
  intro plan E s _ _ _ _ _ xs _ _ _ _ n all _ apart
  exfalso
  have h := apart 1 2 (show 1 < 3 by decide) (show 2 < 3 by decide) (by decide)
  rcases h with ⟨h, _⟩ | h | ⟨h, _⟩ | h
  · exact absurd (show true = false from h) (by decide)
  · exact same_start_not_apart (p := arg 64 s 0) (n := 8) (m := 8) (by decide) (by decide) h
  · cases h
  · cases h
/-- The same for a written and a READ block. So the check must refuse this, too, not only two written blocks. -/
theorem empty_claim_read (f : Code) (steps : State → Ins [cell 0 .update, cell 0 .read] → Rows [] → Nat)
    (value : State → Ins [cell 0 .update, cell 0 .read] → Rows [] → BitVec 64 × Outs [cell 0 .update, cell 0 .read] × Results []) :
    Works f [] [cell 0 .update, cell 0 .read] [] [] [] false 18 (.bits 0 0 64) [] (fun _ _ _ => True) (fun _ _ _ => 0) (some steps) value := by
  intro plan E s _ _ _ _ _ xs _ _ _ _ n all _ apart
  exfalso
  have h := apart 1 2 (show 1 < 3 by decide) (show 2 < 3 by decide) (by decide)
  rcases h with ⟨h, _⟩ | h | ⟨h, _⟩ | h
  · exact absurd (show true = false from h) (by decide)
  · exact same_start_not_apart (p := arg 64 s 0) (n := 8) (m := 8) (by decide) (by decide) h
  · cases h
  · cases h

/-- The check with the usual rest: kept 18, result in x0, no stack. -/
abbrev check (blocks : List Block) (arrays : List ArrayArg := []) (meet : List (Nat × Nat × Meet) := [])
    (answer : Answer := .bits 0 0 64) (inputs : List RegBits := []) (kept : Nat := 18) (maxStack : Nat := 0) : Bool :=
  Works.headerSound blocks arrays inputs meet kept answer [] maxStack

/-! True: the controls. -/
example : check [cell 0 .update, cell 1 .update] = true := by decide +kernel
example : check [cell 0 .update, cell 1 .read] [] [(1, 2, .same)] = true := by decide +kernel
example : check [cell 0 .read, cell 1 .fill, cell 8 .fill] [⟨4, .reg 2, .reg 3, .read⟩, ⟨4, .reg 4, .reg 3, .fill⟩] = true := by decide +kernel
/-- A pointer in memory: the block in x0 holds at byte 0 the address of the second block. -/
example : check [cell 0 .read, ⟨.stored (.reg 0) 0, 16, 8, [⟨8, 8, 1, []⟩], .update, false, false⟩] = true := by decide +kernel
/-- Arguments on the stack above lent stack bytes. -/
example : check [⟨.belowSP 0, 16, 16, [⟨0, 8, 2, []⟩], .read, false, false⟩] (maxStack := 32) = true := by decide +kernel
/-! False: places. -/
abbrev behind (use : Use) : Block := ⟨.stored (.reg 0) 0, 16, 8, [⟨8, 8, 1, []⟩], use, false, false⟩
example : check [cell 0 .update, cell 0 .update] = false := by decide +kernel                                -- two written blocks at one place
example : check [cell 0 .update, cell 0 .read] = false := by decide +kernel                                  -- a written and a read one
example : check [cell 0 .read, behind .update, behind .read] = false := by decide +kernel                    -- the same behind a pointer: only `apartSound` sees it
example : check [cell 0 .update, cell 1 .update] [] [(1, 2, .same)] = false := by decide +kernel             -- both written, declared
example : check [cell 0 .read, cell 1 .read] [] [(1, 2, .same)] = false := by decide +kernel                 -- none written: nothing to declare
example : check [cell 0 .update, cell 1 .read] [] [(2, 1, .same)] = false := by decide +kernel               -- wrong order of the positions
example : check [cell 0 .update, cell 1 .read] [] [(0, 1, .any)] = false := by decide +kernel                -- the stack
example : check [cell 0 .update, cell 1 .read] [] [(1, 3, .any)] = false := by decide +kernel                -- no such area
example : check [cell 0 .update, ⟨.reg 1, 16, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩] [] [(1, 2, .same)] = false := by decide +kernel  -- two sizes
-- Two blocks through the same stored pointer have no register of their own. Only the comparison of places finds them.
example : check [cell 0 .read, behind .update, behind .update] = false := by decide +kernel
example : check [cell 0 .read, behind .read, behind .read] = true := by decide +kernel                       -- control: both only read
example : check [⟨.belowSP 32, 16, 16, [], .fill, false, true⟩] (maxStack := 32) = false := by decide +kernel      -- a block inside the lent stack
example : check [⟨.belowSP 48, 16, 16, [⟨0, 8, 2, []⟩], .fill, false, false⟩] (maxStack := 32) = false := by decide +kernel    -- below it: bytes of nobody
example : check [behind .read] = false := by decide +kernel                                                  -- the pointer lies in no block
example : check [cell 0 .fill, behind .read] = false := by decide +kernel                                    -- the pointer lies in a block that is not read
example : check [⟨.reg 0, 8, 8, [⟨0, 8, 1, []⟩], .read, true, false⟩, behind .read] = false := by decide +kernel  -- `or null` is missing in the second
/-! False: parts, registers, answers. -/
abbrev parts (size align : Nat) (ps : List Part) : List Block := [⟨.reg 0, size, align, ps, .update, false, false⟩]
example : check (parts 16 8 [⟨0, 4, 1, []⟩, ⟨4, 4, 1, [(0, 1)]⟩]) = true := by decide +kernel                -- control
example : check (parts 16 8 [⟨0, 8, 1, []⟩, ⟨4, 4, 1, []⟩]) = false := by decide +kernel                     -- overlap
example : check (parts 16 8 [⟨16, 4, 1, []⟩]) = false := by decide +kernel                                   -- behind the end
example : check (parts 16 8 [⟨6, 4, 1, []⟩]) = false := by decide +kernel                                    -- offset
example : check (parts 0 8 []) = false := by decide +kernel                                                  -- size 0
example : check (parts 16 3 []) = false := by decide +kernel                                                 -- alignment 3
example : check (parts 16 8 [⟨0, 1, 1, [(2, 1)]⟩]) = false := by decide +kernel                              -- an empty range
example : check (parts 16 8 [⟨0, 1, 1, [(0, 256)]⟩]) = false := by decide +kernel                            -- 256 in a byte
example : check [cell 0 .read] [⟨4, .reg 0, .reg 1, .read⟩] = false := by decide +kernel                     -- block and array in x0
example : check [] [⟨4, .reg 0, .reg 0, .read⟩] = false := by decide +kernel                                 -- pointer and count in x0
example : check [cell 8 .read] = false := by decide +kernel                                                  -- x8 is only for `fill`
example : check [cell 0 .read] [] [] (kept := 19) = false := by decide +kernel                               -- would not promise x18
example : check [cell 0 .read] [] [] (inputs := [⟨0, 0, 8, []⟩]) = false := by decide +kernel                 -- a limited input in a pointer register
example : check [] [] [] (inputs := [⟨1, 0, 8, []⟩, ⟨1, 8, 8, []⟩]) = true := by decide +kernel               -- control: two bytes of x1
example : check [] [] [] (inputs := [⟨1, 0, 8, []⟩, ⟨1, 4, 8, []⟩]) = false := by decide +kernel              -- they share bits
example : check [] [] [] (.both (.bits 0 0 32) (.bits 0 32 32)) = true := by decide +kernel                  -- control: two halves of x0
example : check [] [] [] (.both (.bits 0 0 64) (.bits 0 32 32)) = false := by decide +kernel                 -- they share bits
example : check [] [] [] (.bits 18 0 64) = false := by decide +kernel                                        -- a result in x18
example : check [] [] [] (.wide 0 0) = false := by decide +kernel                                            -- one register twice
example : check [] [] [] (.either 0 0 8 [(0, 1)] [(1, 2)] .void .void) = false := by decide +kernel          -- tag 1 in both cases
example : check [] [⟨8, .reg 0, .reg 1, .read⟩] [] (.elementAt 8 0 0) = true := by decide +kernel            -- control
example : check [] [⟨8, .reg 0, .reg 1, .read⟩] [] (.elementAt 4 0 0) = false := by decide +kernel           -- another element size
example : check [] [⟨8, .reg 0, .reg 1, .read⟩] [] (.elementAt 8 2 0) = false := by decide +kernel           -- no array in x2
example : check [] [⟨1, .reg 0, .upTo [(0, 0)] (some (.minus 1 0)), .read⟩] = true := by decide +kernel      -- control: a text up to an end address
example : check [] [⟨2, .reg 0, .upTo [(0, 0)] (some (.minus 1 0)), .read⟩] = false := by decide +kernel     -- bytes taken for elements
example : check [] [⟨1, .reg 0, .upTo [(0, 0)] none, .fill⟩] = false := by decide +kernel                    -- nothing fixes the length
example : check [] [⟨1, .reg 0, .given, .read⟩] = false := by decide +kernel                                 -- nor here

/-! ## 4b. Headers that an earlier check accepted by mistake. Each stands beside a control that differs in one thing. -/
abbrev node (use : Use) (loose : Bool) (next : Ranges) : Block := ⟨.reg 0, 16, 8, [⟨0, 8, 1, next⟩, ⟨8, 4, 1, []⟩], use, false, loose⟩
abbrev view : Block := ⟨.reg 1, 16, 8, [⟨8, 8, 1, []⟩], .read, false, false⟩
abbrev target (use : Use) (null : Bool) : Block := ⟨.stored (.reg 0) 0, 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 4, 1, []⟩], use, null, false⟩
example : check [node .read false [], target .read false] = true := by decide +kernel                        -- control
example : check [node .read false [(0, 0)], target .read false] = false := by decide +kernel                 -- 1: 0 and not 0: empty
example : check [node .read false [(1, 7)], target .read true] = false := by decide +kernel                  -- 1: neither aligned nor NULL: empty
example : check [⟨.reg 0, 16, 8, [⟨8, 4, 1, []⟩], .update, false, true⟩, target .read false] = false := by decide +kernel  -- 3: the pointer is in no part
example : check [node .update true [], target .read false] = true := by decide +kernel                       -- control: now it is in one
example : check [node .read false [], target .update true] [] [(1, 2, .same)] = true := by decide +kernel    -- control: p->next may be p
example : check [node .update true [], view] [] [(1, 2, .same)] = false := by decide +kernel                -- 8: `loose` in a pair
example : check [node .update false [], view] [] [(1, 2, .same)] = true := by decide +kernel                -- control
/-- `struct { u32 len; u8 data[]; }`: an array behind an address, with its length in the same block. -/
abbrev text (null : Bool) : Block := ⟨.reg 0, 4, 4, [⟨0, 4, 1, []⟩], .read, null, false⟩
example : check [text false] [⟨1, .after (.reg 0) 4, .stored (.reg 0) 0 4, .read⟩] = true := by decide +kernel
example : check [text true] [⟨1, .after (.reg 0) 4, .stored (.reg 0) 0 4, .read⟩] = true := by decide +kernel
example : check [text true] [⟨1, .after (.reg 0) 4, .fixed 8, .read⟩] = false := by decide +kernel           -- 8 elements for NULL: silent
example : check [⟨.reg 0, 4, 4, [⟨0, 4, 1, []⟩], .update, false, false⟩] [⟨1, .after (.reg 0) 2, .fixed 8, .fill⟩] = false := by decide +kernel  -- inside
example : check [] [] [] (.bits 0 0 1) = false := by decide +kernel                                          -- 11: a `bool`, upper 7 bits not checked
example : check [] [] [] (.bits 0 0 8) = true := by decide +kernel                                           -- control: a `bool` is 8 bits, model 0 or 1
/-! One pointer, one `or null`. Else `return p->a + p->b` without a NULL test passes. -/
abbrev first (null : Bool) : Block := ⟨.reg 0, 8, 8, [⟨0, 8, 1, []⟩], .read, null, false⟩
abbrev second (null : Bool) : Block := ⟨.after (.reg 0) 8, 8, 8, [⟨0, 8, 1, []⟩], .read, null, false⟩
example : check [first true, second false] = false := by decide +kernel
example : check [first true, second true] = true := by decide +kernel                                        -- control
example : check [first false, second false] = true := by decide +kernel                                      -- control
example : check [text true] [⟨1, .after (.after (.reg 0) 4) 4, .fixed 8, .read⟩] = false := by decide +kernel
example : check [text false] [⟨1, .after (.after (.reg 0) 4) 4, .fixed 8, .read⟩] = true := by decide +kernel  -- control
/-- One pointer in memory, written in two ways: once `or null`, once not. -/
abbrev alias (null : Bool) : List Block := [⟨.reg 0, 16, 8, [⟨8, 8, 1, []⟩], .read, false, false⟩, ⟨.after (.reg 0) 8, 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩,
  ⟨.stored (.reg 0) 8, 8, 8, [⟨0, 8, 1, []⟩], .read, true, false⟩, ⟨.stored (.after (.reg 0) 8) 0, 8, 8, [⟨0, 8, 1, []⟩], .read, null, false⟩]
example : check (alias false) = false := by decide +kernel
example : check (alias true) = true := by decide +kernel                                                     -- control
/-- The same alias, to limit a pointer behind the back of `pointerIn`. -/
abbrev limited (next : Ranges) : List Block := [⟨.reg 0, 16, 8, [⟨8, 8, 1, []⟩], .read, false, false⟩, ⟨.after (.reg 0) 8, 8, 8, [⟨0, 8, 1, next⟩], .read, false, false⟩,
  ⟨.stored (.reg 0) 8, 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩]
example : check (limited [(0, 0)]) = false := by decide +kernel
example : check (limited []) = true := by decide +kernel                                                     -- control
/-- An `or null` struct with a trailing array of (n + 0) / 1 * 2 elements: NULL gives none. With `plus` 1 it would give 2. -/
abbrev pairs (plus : Nat) : ArrayArg := ⟨4, .after (.reg 0) 4, .computed (.stored (.reg 0) 0 4 false) plus 1 2, .read⟩
example : check [text true] [pairs 0] = true := by decide +kernel
example : check [text true] [pairs 1] = false := by decide +kernel
/-- `container_of`: the struct begins 8 bytes before the address in x0. -/
example : check [⟨.before (.reg 0) 8, 16, 8, [⟨0, 4, 1, []⟩, ⟨8, 8, 1, []⟩], .read, false, false⟩] = true := by decide +kernel
/-- In the example of `Satisfiable`, dst and src must lie apart, whatever `meet` says. -/
example : oneRoot [] [⟨4, .reg 0, .endAt 2, .fill⟩, ⟨4, .reg 1, .endAt 2, .read⟩] = [] := by decide
/-- Control: a number and the bytes behind it start from one pointer. -/
example : oneRoot [⟨.reg 0, 4, 4, [⟨0, 4, 1, []⟩], .read, false, false⟩] [⟨1, .after (.reg 0) 4, .stored (.reg 0) 0 4, .fill⟩] = [(1, 2, .any)] := by decide
/-- Why rule 1 refuses one end for two arrays: two arrays with one end address, both with an element, are never apart. -/
example (p q e : BitVec 64) (m n : Nat) (hm : 0 < m) (hn : 0 < n) (h : e = p + BitVec.ofNat 64 (4 * m)) (k : e = q + BitVec.ofNat 64 (4 * n)) :
    ∃ x, bytes p (4 * m) x ∧ bytes q (4 * n) x := by
  refine ⟨e - 1, ⟨4 * m - 1, by omega, ?_⟩, ⟨4 * n - 1, by omega, ?_⟩⟩
  · rw [h]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl]; omega
  · rw [k]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl]; omega

/-! ### Empty or silent claims. Each test is a header that was accepted before. -/
/-- `a[1] := a[0] + ... + a[n-1]`: the array grows over the written element. Before: silent for every n above 1. -/
abbrev nextCell : Block := ⟨.after (.reg 0) 4, 4, 4, [⟨0, 4, 1, []⟩], .update, false, false⟩
example : check [nextCell] [⟨4, .reg 0, .reg 1, .read⟩] = false := by decide +kernel
example : check [nextCell] [⟨4, .reg 0, .reg 1, .read⟩] [(1, 2, .any)] = true := by decide +kernel                -- control: declared, so every n is covered
example : check [nextCell] [⟨4, .reg 0, .fixed 1, .read⟩] = true := by decide +kernel                             -- control: one element ends before it
example : check [nextCell] [⟨4, .reg 0, .fixed 2, .read⟩] = false := by decide +kernel
/-- `memmove(a + 1, a, n)`. -/
example : check [] [⟨4, .after (.reg 0) 4, .reg 1, .fill⟩, ⟨4, .reg 0, .reg 1, .read⟩] = false := by decide +kernel
/-- Control: `struct { u32 len; u8 data[]; }`, the array stands behind the number. -/
example : check [⟨.reg 0, 4, 4, [⟨0, 4, 1, []⟩], .update, false, false⟩] [⟨1, .after (.reg 0) 4, .stored (.reg 0) 0 4, .fill⟩] = true := by decide +kernel
/-- `struct { u32 data[64]; u32 len; }` and `push`. A growing array in front of `len` is not the right header: the range binds `len` after the
call, too, so the call with the largest `len` could not be proved. Right: the array has all 64 elements. -/
abbrev full (valid : Ranges) : List Block := [⟨.after (.reg 0) 256, 4, 4, [⟨0, 4, 1, valid⟩], .update, false, false⟩]
abbrev grown : List ArrayArg := [⟨4, .reg 0, .computed (.stored (.after (.reg 0) 256) 0 4 false) 1 1 1, .update⟩]
example : check (full [(0, 64)]) [⟨4, .reg 0, .fixed 64, .update⟩] = true := by decide +kernel
example : check (full [(0, 64)]) grown = false := by decide +kernel
example : check (full []) grown = false := by decide +kernel
/-- `or null` block and array at ONE stored pointer: silent for NULL with a length above 0. -/
example : check [cell 0 .read, ⟨.stored (.reg 0) 0, 8, 8, [⟨0, 8, 1, []⟩], .read, true, false⟩]
    [⟨8, .stored (.reg 0) 0, .stored (.reg 0) 0 8, .read⟩] = false := by decide +kernel
/-- Another form: a vector whose first element is also a block `or null`. -/
example : check [⟨.reg 0, 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩], .read, false, false⟩, ⟨.stored (.reg 0) 8, 8, 8, [⟨0, 8, 1, []⟩], .read, true, false⟩]
    [⟨8, .stored (.reg 0) 8, .stored (.reg 0) 0 8, .read⟩] = false := by decide +kernel
/-- Below the stack pointer: a block that is read or updated, and an array. -/
example : check [⟨.belowSP 16, 16, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩] = false := by decide +kernel
example : check [⟨.belowSP 16, 16, 8, [⟨0, 8, 1, []⟩], .update, false, false⟩] = false := by decide +kernel
example : check [] [⟨1, .belowSP 64, .reg 1, .read⟩] = false := by decide +kernel
example : check [⟨.after (.belowSP 16) 16, 16, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩] = true := by decide +kernel     -- control: this is SP itself
/-- `loose` with a gap as large as a field. Control: real padding, `struct { u32 a; struct { u8 b; u64 c; } s; }`. -/
example : check [⟨.reg 0, 24, 8, [⟨0, 8, 1, []⟩, ⟨16, 8, 1, []⟩], .fill, false, true⟩] = false := by decide +kernel
example : check [⟨.reg 0, 24, 8, [⟨0, 8, 1, []⟩], .fill, false, true⟩] = false := by decide +kernel             -- the same at the end
example : check [⟨.reg 0, 24, 8, [⟨0, 4, 1, []⟩, ⟨8, 1, 1, []⟩, ⟨16, 8, 1, []⟩], .fill, false, true⟩] = true := by decide +kernel
/-- A tag with several numbers: accepted, but listed, so that the header must say `any of`. -/
example : (Answer.either 0 0 32 [(0, 0)] [(1, 255)] .void .void).untold = [((0, 0, 32), [(1, 255)])] := by decide
example : (Answer.either 0 0 32 [(0, 0), (2, 2)] [(1, 1)] .void .void).untold = [((0, 0, 32), [(0, 0), (2, 2)])] := by decide
example : (Answer.either 0 0 32 [(0, 0)] [(1, 255)] .void (.bits 0 0 32)).untold = [] := by decide        -- the case gives the code
example : (Answer.either 0 0 32 [(0, 0)] [(1, 1)] .void .void).untold = [] := by decide                  -- one value each
example : (Answer.either 0 0 32 [(0, 0)] [(1, 255)] .void (.bits 0 0 8)).untold = [((0, 0, 32), [(1, 255)])] := by decide  -- only a part of it
example : check [⟨.reg 0, 16, 16, [⟨0, 8, 1, []⟩], .update, false, true⟩] = false := by decide +kernel            -- align 16 does not make 8 bytes padding
/-! ### `.same` with a length that varies, and more headers that an earlier check accepted -/
/-- `*v->data = v->data[0] + ... + v->data[n-1]`. `.same` with a length that varies was silent for every n above 1. -/
abbrev headCell : Block := ⟨.stored (.reg 0) 0, 4, 4, [⟨0, 4, 1, []⟩], .update, false, false⟩
abbrev row (r n : Nat) (use : Use) : ArrayArg := ⟨4, .reg r, .reg n, use⟩
example : check [cell 0 .read, headCell] [⟨4, .stored (.reg 0) 0, .reg 1, .read⟩] [(2, 3, .same)] = false := by decide +kernel
example : check [cell 0 .read, headCell] [⟨4, .stored (.reg 0) 0, .reg 1, .read⟩] [(2, 3, .any)] = true := by decide +kernel       -- control
example : check [⟨.after (.before (.reg 0) 4) 4, 4, 4, [⟨0, 4, 1, []⟩], .update, false, false⟩] [row 0 1 .read] [(1, 2, .same)] = false := by decide +kernel
example : check [cell 0 .read] [⟨4, .stored (.reg 0) 0, .reg 1, .read⟩, ⟨4, .stored (.reg 0) 0, .reg 2, .update⟩] [(2, 3, .same)] = false := by decide +kernel
example : check [⟨.reg 0, 4, 4, [⟨0, 4, 1, []⟩], .update, false, false⟩] [row 1 2 .read] [(1, 2, .same)] = false := by decide +kernel
example : check [] [row 0 2 .fill, ⟨1, .reg 1, .reg 2, .read⟩] [(1, 2, .same)] = false := by decide +kernel      -- two element sizes
example : check [] [row 0 2 .fill, row 1 2 .read] [(1, 2, .same)] = true := by decide +kernel                    -- control: copy(dst, src, n)
/-- `copy(dst, src)` for `struct { u64 len; u32 *data; }`: if dst may be src, then dst->data may be src->data. -/
abbrev vec (r : Nat) (use : Use) : Block := ⟨.reg r, 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩], use, false, false⟩
abbrev rows : List ArrayArg := [⟨4, .stored (.reg 0) 8, .stored (.reg 1) 0 8, .fill⟩, ⟨4, .stored (.reg 1) 8, .stored (.reg 1) 0 8, .read⟩]
example : check [vec 0 .update, vec 1 .read] rows [(1, 2, .same)] = false := by decide +kernel
example : check [vec 0 .update, vec 1 .read] rows [(1, 2, .same), (3, 4, .same)] = true := by decide +kernel
example : check [vec 0 .update, vec 1 .read] rows [(1, 2, .same), (3, 4, .any)] = true := by decide +kernel
example : check [vec 0 .update, vec 1 .read] rows = true := by decide +kernel                                    -- control: dst and src lie apart
/-- One struct written as two blocks: the second half needs its entry, too. -/
abbrev halves (use : Use) (r : Nat) : List Block := [cell r use, ⟨.after (.reg r) 8, 8, 8, [⟨0, 8, 1, []⟩], use, false, false⟩]
example : check (halves .update 0 ++ halves .read 1) [] [(1, 3, .same)] = false := by decide +kernel
example : check (halves .update 0 ++ halves .read 1) [] [(1, 3, .same), (2, 4, .same)] = true := by decide +kernel
/-- One root behind the other: if p->next is p, then p->next->next is p, too. -/
abbrev ring (a b : Use) : List Block := [⟨.reg 0, 16, 8, [⟨0, 8, 2, []⟩], a, false, false⟩, ⟨.stored (.reg 0) 0, 16, 8, [⟨0, 8, 2, []⟩], b, false, false⟩,
  ⟨.stored (.stored (.reg 0) 0) 0, 16, 8, [⟨0, 8, 2, []⟩], .read, false, false⟩]
example : check (ring .update .read) [] [(1, 2, .same)] = false := by decide +kernel
example : check (ring .update .read) [] [(1, 2, .same), (1, 3, .same)] = true := by decide +kernel
/-- `dst->data[i + 1] = src->data[i]`: for dst = src the arrays overlap, but are not one. -/
abbrev shifted : List ArrayArg := [⟨4, .after (.stored (.reg 0) 8) 4, .stored (.reg 1) 0 8, .fill⟩, ⟨4, .stored (.reg 1) 8, .stored (.reg 1) 0 8, .read⟩]
example : check [vec 0 .update, vec 1 .read] shifted [(1, 2, .same), (3, 4, .same)] = false := by decide +kernel
example : check [vec 0 .update, vec 1 .read] shifted [(1, 2, .same), (3, 4, .any)] = true := by decide +kernel
/-- `.any` for the structs includes dst = src. -/
example : check [vec 0 .update, vec 1 .read] rows [(1, 2, .any)] = false := by decide +kernel
example : check [vec 0 .update, vec 1 .read] rows [(1, 2, .any), (3, 4, .any)] = true := by decide +kernel
/-- Unequal distances: x0 = x1 + 8. -/
abbrev apart8 : List Block := [cell 0 .update, ⟨.after (.reg 0) 8, 8, 8, [⟨0, 8, 1, []⟩], .update, false, false⟩,
  ⟨.after (.reg 1) 8, 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩, ⟨.after (.reg 1) 16, 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩]
example : check apart8 [] [(1, 3, .same)] = false := by decide +kernel
example : check apart8 [] [(1, 3, .same), (2, 4, .same)] = true := by decide +kernel
/-- An error code that only ONE inner case gives is listed. -/
abbrev inner (a b : Answer) : Answer := .either 0 0 32 [(0, 0)] [(1, 255)] .void (.either 1 0 32 [(0, 0)] [(1, 1)] a b)
example : check [] [] [] (inner (.bits 0 0 32) .void) = true := by decide +kernel
example : (inner (.bits 0 0 32) .void).untold = [((0, 0, 32), [(1, 255)])] := by decide
example : (inner (.bits 0 0 32) (.bits 0 0 64)).untold = [] := by decide
/-- A condition on x9 is not `named`: two states that differ only there. -/
example (s t : State) (g : ∀ r (h : r < 8), s.regs.gpr[r] = t.regs.gpr[r]) (nine : s.regs.gpr[9] = 0) (other : t.regs.gpr[9] = 1) :
    ¬ ∀ s t : State, (∀ r (h : r < 8), s.regs.gpr[r] = t.regs.gpr[r]) →
      (fun u : State => u.regs.gpr[9] = 0) s = (fun u : State => u.regs.gpr[9] = 0) t := fun all => by
  have e : (s.regs.gpr[9] = 0) = (t.regs.gpr[9] = 0) := all s t g
  rw [other] at e
  exact absurd (e ▸ nine) (by decide)

/-! ### Headers that the usual calls do not meet. Before the three rules, the function `ret` had a `Certified` as "a if both arrays are
equal, else NULL", as `copy`, and as "returns 5". -/
abbrev whole (r : Nat) (use : Use) : Block := ⟨.reg r, 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩], use, false, false⟩
/-- The three rules alone. -/
abbrev roles (blocks : List Block) (arrays : List ArrayArg) : Bool := rolesSound blocks arrays [] [] []
/-! Refused: hidden conditions. Each was accepted before. -/
example : roles [] [⟨4, .reg 0, .endAt 2, .read⟩, ⟨4, .reg 1, .endAt 2, .read⟩] = false := by decide +kernel
example : roles [] [⟨4, .reg 0, .endAt 2, .fill⟩, ⟨4, .reg 1, .endAt 2, .read⟩] = false := by decide +kernel
example : roles [whole 0 .read] [⟨1, .stored (.reg 0) 0, .stored (.reg 0) 0 8, .read⟩] = false := by decide +kernel
example : roles [whole 0 .read] [⟨1, .stored (.reg 0) 0, .computed (.stored (.reg 0) 4 4 false) 0 1 1, .read⟩] = false := by decide +kernel
example : roles [] [⟨1, .reg 0, .endAt 2, .read⟩, ⟨1, .reg 1, .reg 2, .read⟩] = false := by decide +kernel
example : roles [] [⟨1, .reg 0, .reg 2, .read⟩, ⟨1, .reg 1, .endAt 2, .read⟩] = false := by decide +kernel
/-! Honest headers stay accepted. -/
example : roles [] [⟨4, .reg 0, .reg 2, .fill⟩, ⟨4, .reg 1, .reg 2, .read⟩] = true := by decide +kernel                   -- copy(dst, src, n)
example : roles [] [⟨4, .reg 0, .reg 2, .fill⟩, ⟨4, .reg 1, .endAt 3, .read⟩] = true := by decide +kernel
example : roles [] [⟨4, .reg 0, .endAt 1, .read⟩, ⟨4, .reg 2, .endAt 3, .read⟩] = true := by decide +kernel                 -- two pairs begin, end
example : roles [] [⟨4, .reg 0, .endAt 2, .fill⟩, ⟨4, .after (.reg 0) 4, .endAt 2, .read⟩] = true := by decide +kernel     -- one array, two views
example : roles [] [⟨1, .reg 0, .upTo [(0, 0)] (some (.minus 2 0)), .read⟩, ⟨1, .reg 1, .upTo [(0, 0)] (some (.minus 2 1)), .read⟩] = true := by decide +kernel
example : roles [whole 0 .read, whole 1 .read] [⟨4, .stored (.reg 0) 8, .stored (.reg 0) 0 8, .read⟩, ⟨4, .stored (.reg 1) 8, .stored (.reg 1) 0 8, .read⟩] = true := by decide +kernel
example : roles [whole 0 .read] [⟨4, .stored (.reg 0) 8, .computed (.stored (.reg 0) 8 4 false) 1 1 1, .read⟩] = false := by decide +kernel
example : roles [] [⟨4, .reg 0, .computed (.stored (.reg 0) 0 4 false) 1 1 1, .read⟩] = true := by decide +kernel         -- the length is element 0

/-! The same through the whole check: one end for `equal` and for `copy`, and the pointer as length. Control: one length for both. -/
example : check [] [⟨4, .reg 0, .endAt 2, .read⟩, ⟨4, .reg 1, .endAt 2, .read⟩] = false := by decide +kernel
example : check [] [⟨4, .reg 0, .endAt 2, .fill⟩, ⟨4, .reg 1, .endAt 2, .read⟩] [(1, 2, .any)] = false := by decide +kernel
example : check [whole 0 .read] [⟨1, .stored (.reg 0) 0, .stored (.reg 0) 0 8, .read⟩] = false := by decide +kernel
example : check [] [⟨4, .reg 0, .reg 2, .fill⟩, ⟨4, .reg 1, .reg 2, .read⟩] [(1, 2, .any)] = true := by decide +kernel
/-! ### One address with two meanings. Before, `ret` had a `Certified` as "returns the address of the end mark of the text". -/
namespace Views
abbrev arr (size r : Nat) (l : Length) (u : Use := .read) : ArrayArg := ⟨size, .reg r, l, u⟩
abbrev cell0 (r : Nat) (u : Use) (null : Bool := false) : Block := ⟨.reg r, 8, 8, [⟨0, 8, 1, []⟩], u, null, false⟩
abbrev words (p : Place) (n : Nat) (u : Use := .read) (null : Bool := false) : Block := ⟨p, 8 * n, 8, [⟨0, 8, n, []⟩], u, null, false⟩
/-! Honest headers, 19 accepted. 04, 11 and 14 are refused: 04 without need (open wish), for 11 and 14 a form of `Length` is missing. -/
/-- 01 dot(ptr,len, ptr,len): two spans -/
example : check [] [arr 8 0 (.reg 1), arr 8 2 (.reg 3)] = true := by decide +kernel
/-- 02 sum(begin,end) -/
example : check [] [arr 4 0 (.endAt 1)] = true := by decide +kernel
/-- 03 find(begin,end,v) -> pointer -/
example : check [] [arr 4 0 (.endAt 1)] [] (.elementAt 4 0 0) = true := by decide +kernel
/-- 04 merge(begin,mid,end) -/
example : check [] [arr 4 0 (.endAt 1), arr 4 1 (.endAt 2)] = false := by decide +kernel
/-- 05 string_view == string_view -/
example : check [] [arr 1 0 (.reg 1), arr 1 2 (.reg 3)] [] (.bits 0 0 8) = true := by decide +kernel
/-- 06 two slices of one length, out-parameter -/
example : check [cell0 3 .fill] [arr 4 0 (.reg 2), arr 4 1 (.reg 2)] [] (.bits 0 0 32) = true := by decide +kernel
/-- 07 optional output -/
example : check [cell0 2 .fill true] [arr 4 0 (.reg 1)] = true := by decide +kernel
/-- 08 ring buffer {buf,cap,head,tail} push -/
example : check [words (.reg 0) 4 .update] [⟨8, .stored (.reg 0) 0, .stored (.reg 0) 8 8, .update⟩] = true := by decide +kernel
/-- 09 linked node, next or null -/
example : check [words (.reg 0) 2, words (.stored (.reg 0) 8) 2 .read true] = true := by decide +kernel
/-- 10 matrix, rows x1, 16 columns -/
example : check [] [arr 4 0 (.sum 0 [(16, 1)])] = true := by decide +kernel
/-- 11 matrix, rows x1 times stride x3 -/
example : check [] [arr 4 0 .given] = false := by decide +kernel
/-- 12 strlen -/
example : check [] [arr 1 0 (.upTo [(0, 0)] none)] = true := by decide +kernel
/-- 13 strnlen -/
example : check [] [arr 1 0 (.upTo [(0, 0)] (some (.reg 1)))] = true := by decide +kernel
/-- 14 strcpy(dst,src) -/
example : check [] [arr 1 0 .given .fill, arr 1 1 (.upTo [(0, 0)] none)] = false := by decide +kernel
/-- 15 memmove(dst,src,n) -/
example : check [] [arr 1 0 (.reg 2) .fill, arr 1 1 (.reg 2)] [(1, 2, .any)] = true := by decide +kernel
/-- 16 swap(&mut a,&mut b) -/
example : check [cell0 0 .update, cell0 1 .update] [] [] .void = true := by decide +kernel
/-- 17 int n, 32 bits with sign -/
example : check [] [arr 4 0 (.computed (.reg 1 32 true) 0 1 1)] = true := by decide +kernel
/-- 18 struct{len; u8 data[]} -/
example : check [⟨.reg 0, 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩] [⟨1, .after (.reg 0) 8, .stored (.reg 0) 0 8, .read⟩] = true := by decide +kernel
/-- 19 {len} in front of the text, SDS, offset 8 -/
example : check [⟨.before (.reg 0) 8, 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩] [arr 1 0 (.upTo [(0, 0)] none)] = true := by decide +kernel
/-- 20 length is element 0 -/
example : check [] [⟨4, .reg 0, .computed (.stored (.reg 0) 0 4 false) 1 1 1, .read⟩] = true := by decide +kernel
/-- 21 {flag 0..1, len, ptr} and its array -/
example : check [⟨.reg 0, 24, 8, [⟨0, 1, 1, [(0, 1)]⟩, ⟨8, 8, 1, []⟩, ⟨16, 8, 1, []⟩], .read, false, false⟩]  [⟨4, .stored (.reg 0) 16, .stored (.reg 0) 8 8, .read⟩] = true := by decide +kernel
/-- 22 Vec push {cap,ptr,len} -/
example : check [words (.reg 0) 3 .update] [⟨8, .stored (.reg 0) 8, .stored (.reg 0) 0 8, .update⟩] = true := by decide +kernel
/-! Refused: a text over a length, a range, a pointer; two views that disagree; numbers without a limit. All were accepted before.
D stays accepted: nothing is hidden there, but the message must print it. -/
abbrev n7 (v : Ranges) : Block := ⟨.before (.reg 0) 7, 8, 8, [⟨0, 8, 1, v⟩], .read, false, false⟩
abbrev txt : ArrayArg := arr 1 0 (.upTo [(0, 0)] none)
abbrev at4 (v : Ranges := []) : Block := ⟨.after (.reg 0) 4, 8, 4, [⟨0, 8, 1, v⟩], .read, false, false⟩
/-- A1 text over a length -/
example : check [n7 []] [txt, ⟨8, .reg 1, .stored (.before (.reg 0) 7) 0 8, .read⟩] = false := by decide +kernel
/-- A2 text over a range -/
example : check [n7 [(0, 1000)]] [txt] = false := by decide +kernel
/-- A3 text over a pointer -/
example : check [n7 [], words (.stored (.before (.reg 0) 7) 0) 1] [txt] = false := by decide +kernel
/-- B1 two ranges, 0..5 and 5..9 -/
example : check [⟨.reg 0, 16, 8, [⟨8, 8, 1, [(0, 5)]⟩], .read, false, false⟩, ⟨.after (.reg 0) 8, 8, 8, [⟨0, 8, 1, [(5, 9)]⟩], .read, false, false⟩] = false := by decide +kernel
/-- B2 lengths at p and p+4 -/
example : check [words (.reg 0) 1, at4] [⟨1, .reg 1, .stored (.reg 0) 0 8, .read⟩, ⟨1, .reg 2, .stored (.after (.reg 0) 4) 0 8, .read⟩] = false := by decide +kernel
/-- B3 pointers at p and p+4 -/
example : check [words (.reg 0) 1, at4, words (.stored (.reg 0) 0) 1, words (.stored (.after (.reg 0) 4) 0) 1] = false := by decide +kernel
/-- B4 a length is an element of a read array -/
example : check [words (.reg 0) 1] [⟨8, .before (.reg 0) 8, .stored (.reg 0) 0 8, .read⟩] = false := by decide +kernel
/-- C1 sum with 2^48 -/
example : check [] [arr 1 1 (.sum (2 ^ 48) [(1, 0)])] = false := by decide +kernel
/-- C2 computed times 2^47 -/
example : check [] [arr 1 1 (.computed (.reg 0 64 false) 0 1 (2 ^ 47))] = false := by decide +kernel
/-- C3 stack 2^54 -/
example : check [] [] [] (.bits 0 0 64) [] (2 ^ 54) = false := by decide +kernel
/-- D1 input x0 only 5 -/
example : check [] [] [] (.bits 0 0 64) [⟨0, 0, 64, [(5, 5)]⟩] = true := by decide +kernel
/-- D2 the end pointer taken for a length -/
example : check [words (.reg 0) 3] [⟨8, .stored (.reg 0) 0, .stored (.reg 0) 8 8, .read⟩] = true := by decide +kernel
/-- Refused although it is honest, rule 2: a struct with a length, shown a second time as 16 plain bytes. -/
example : check [⟨.after (.reg 0) 8, 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩]
    [⟨1, .reg 0, .fixed 16, .read⟩, ⟨8, .reg 1, .stored (.after (.reg 0) 8) 0 8, .read⟩] = false := by decide +kernel
/-- Control: the bytes in front of the length only. -/
example : check [⟨.after (.reg 0) 8, 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩]
    [⟨1, .reg 0, .fixed 8, .read⟩, ⟨8, .reg 1, .stored (.after (.reg 0) 8) 0 8, .read⟩] = true := by decide +kernel
/-- The limits themselves are still accepted. -/
example : check [] [arr 1 1 (.sum 65536 [(1, 0)])] = true := by decide +kernel
example : check [] (maxStack := 2 ^ 23) = true := by decide +kernel
/-- A number of steps that depends on x9 is not `named`. -/
example (s t : State) (g : ∀ r (h : r < 8), s.regs.gpr[r] = t.regs.gpr[r]) (nine : s.regs.gpr[9] = 0) (other : t.regs.gpr[9] = 1) :
    ¬ ∀ s t : State, (∀ r (h : r < 8), s.regs.gpr[r] = t.regs.gpr[r]) →
      (some fun u : State => u.regs.gpr[9].toNat).map (fun k => k s) = (some fun u : State => u.regs.gpr[9].toNat).map (fun k => k t) := fun all => by
  have e : s.regs.gpr[9].toNat = t.regs.gpr[9].toNat := Option.some.inj (all s t g)
  rw [nine, other] at e
  exact absurd e (by decide)
end Views

/-! ### Ends and alignments that no usual call has. Before, `ret` had a `Certified` for each of the first two headers. -/
namespace Fifth
/-- `t`: bytes from x0 up to a 0, at most up to the address x1. May be changed. -/
abbrev t : ArrayArg := ⟨1, .reg 0, .upTo [(0, 0)] (some (.minus 1 0)), .update⟩
/-- `a`: x1 bytes at x2, only read. The slip: x1 is the end of `t`. -/
abbrev a : ArrayArg := ⟨1, .reg 2, .reg 1, .read⟩
/-- One byte at x0, alignment 1, and 8 bytes at x0 + 1, alignment 8: one address in eight. -/
abbrev tag : Block := ⟨.reg 0, 1, 1, [⟨0, 1, 1, []⟩], .read, false, false⟩
abbrev word : Block := ⟨.after (.reg 0) 1, 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩
example : check [] [t, a] = false ∧ check [tag, word] = false := by decide +kernel
/-- Which rule refuses them: rule 1 the first, rule 3 the second. -/
example : oneRole (registerRows [] [t, a] []) = false ∧ oneRest (alignments [] [t, a]) = true ∧
    oneRest (alignments [tag, word] []) = false ∧ oneMeaning (memoryRows [tag, word] []) = true := by decide +kernel
/-- y of `minus x y` is the end of another array. -/
example : check [] [⟨1, .reg 0, .endAt 1, .read⟩, ⟨1, .reg 2, .upTo [(0, 0)] (some (.minus 3 1)), .read⟩, ⟨1, .reg 4, .reg 3, .read⟩] = false := by decide +kernel
/-! Honest: a text and its limit; two texts with one limit; x1 - x3 for two numbers; bytes 5 behind a struct; 8 bytes in front of 16-aligned data;
the same two fields with the byte offset 8. -/
example : check [] [t] = true := by decide +kernel
example : check [] [t, ⟨1, .reg 2, .upTo [(0, 0)] (some (.minus 1 2)), .read⟩] = true := by decide +kernel
example : check [] [⟨1, .reg 0, .reg 1, .read⟩, ⟨1, .reg 2, .upTo [(0, 0)] (some (.minus 1 3)), .read⟩] = true := by decide +kernel
example : check [⟨.reg 0, 8, 4, [⟨0, 4, 1, []⟩, ⟨4, 1, 1, []⟩], .read, false, false⟩] [⟨1, .after (.reg 0) 5, .reg 1, .read⟩] = true := by decide +kernel
example : check [⟨.before (.reg 0) 8, 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩, ⟨.reg 0, 16, 16, [⟨0, 8, 2, []⟩], .read, false, false⟩] = true := by decide +kernel
example : check [tag, ⟨.after (.reg 0) 8, 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩] = true := by decide +kernel
/-- If the text is not empty, then `a` has more elements than the ADDRESS of the text. -/
theorem huge {E : Env} {s : State} {xs ys : List (BitVec (1 * 8))} (g : ArrayGiven t E s xs) (h : ArrayGiven a E s ys) (some : xs.length ≠ 0) :
    (arg 64 s 0).toNat < ys.length := by
  have n : (arg 64 s 1).toNat = ys.length := h.count
  have c : ∃ before last, xs = before ++ Option.toList last ∧ EndsAt [(0, 0)] (Option.some ((arg 64 s 1).toNat - (arg 64 s 0).toNat)) before last := g.count
  obtain ⟨before, last, e, _, stop⟩ := c
  cases last with
  | none =>
    have stop : before.length = (arg 64 s 1).toNat - (arg 64 s 0).toNat := stop
    have l : xs.length = before.length := by rw [e]; simp only [Option.toList, List.append_nil]
    omega
  | some z =>
    have stop : before.length < (arg 64 s 1).toNat - (arg 64 s 0).toNat := stop.2
    omega
/-- Without the header check, `Ordinary` refuses the first header, too. -/
theorem end_refused {E : Env} {s : State} {ys : Rows [t, a]} (sup : Supply E s [t, a] ys) (o : Ordinary [] [t, a] s () ys) : False := by
  obtain ⟨g, h, _⟩ := sup
  obtain ⟨high, small, long, _⟩ := o
  have two : 2 ≤ List.length (α := BitVec (1 * 8)) ys.1 := long (by decide)
  have big := huge g h (by omega)
  have x0 : 2^32 ≤ (arg 64 s 0).toNat := high ⟨true, arg 64 s 0, 1 * List.length (α := BitVec (1 * 8)) ys.1⟩ (List.mem_cons_self ..)
  have sum : 1 * List.length (α := BitVec (1 * 8)) ys.1 + (1 * List.length (α := BitVec (1 * 8)) ys.2.1 + 0) < 2^32 := small
  omega

end Fifth

/-! ### One table with three rules -/
namespace Sixth
abbrev u64 (p : Place) (align : Nat := 8) : Block := ⟨p, 8, align, [⟨0, 8, 1, []⟩], .read, false, false⟩
abbrev text (r : Nat) (l : Option Limit) (u : Use := .read) : ArrayArg := ⟨1, .reg r, .upTo [(0, 0)] l, u⟩
abbrev upTo (size : Nat) (p : Place) (r : Nat) (u : Use := .read) : ArrayArg := ⟨size, p, .endAt r, u⟩
/-! Not refused, but the header must say it: x0 is 4 more than a multiple of 8. Before, `ret` had a `Certified` for the first header that did not say so. -/
abbrev tag : Block := ⟨.reg 0, 1, 1, [⟨0, 1, 1, []⟩], .read, false, false⟩
abbrev word : Block := ⟨.before (.reg 0) 12, 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩
example : check [tag, word] = true ∧ Memory.shifted [tag, word] [] = [(.reg 0, 4, 8)] := by decide +kernel
example : check [u64 (.after (.reg 0) 1)] = true ∧ Memory.shifted [u64 (.after (.reg 0) 1)] [] = [(.reg 0, 7, 8)] := by decide +kernel
/-- A member at byte 4 of a struct; a pointer with tag 1; a pointer in memory; two pointers, in the order of the header. -/
example : Memory.shifted [⟨.before (.reg 0) 4, 16, 8, [⟨0, 4, 1, []⟩, ⟨4, 4, 1, []⟩, ⟨8, 8, 1, []⟩], .read, false, false⟩] [] = [(.reg 0, 4, 8)] := by decide +kernel
example : Memory.shifted [u64 (.before (.reg 0) 1)] [] = [(.reg 0, 1, 8)] := by decide +kernel
example : Memory.shifted [u64 (.reg 0), u64 (.after (.stored (.reg 0) 0) 4)] [] = [(.stored (.reg 0) 0, 4, 8)] := by decide +kernel
example : Memory.shifted [u64 (.before (.reg 1) 2) 2, u64 (.before (.reg 1) 2)] [⟨4, .after (.reg 0) 2, .fixed 1, .read⟩] = [(.reg 1, 2, 8), (.reg 0, 2, 4)] := by decide +kernel
/-- Nothing to say: only multiples of the alignment, also at SP. -/
example : Memory.shifted [tag, u64 (.after (.reg 0) 8), u64 (.after (.belowSP 0) 8)] [⟨4, .before (.reg 1) 4, .reg 2, .read⟩] = [] := by decide +kernel
/-! One end, two element sizes: only an odd number of bytes. Two views with one element size stay. -/
example : check [] [upTo 1 (.reg 0) 1, upTo 2 (.before (.reg 0) 1) 1] = false := by decide +kernel
example : check [] [upTo 1 (.reg 0) 1, upTo 2 (.before (.reg 0) 2) 1] = false := by decide +kernel
example : check [] [upTo 2 (.reg 0) 1, upTo 2 (.after (.reg 0) 2) 1] = true := by decide +kernel
/-! `.same`, but no call with x0 = x1: two ranges without a common value; two alignments that exclude each other. Controls: without `.same`; one range. -/
abbrev dst (v : Ranges) : Block := ⟨.reg 0, 4, 4, [⟨0, 4, 1, v⟩], .update, false, false⟩
abbrev src (v : Ranges) : Block := ⟨.reg 1, 4, 4, [⟨0, 4, 1, v⟩], .read, false, false⟩
example : check [dst [(1, 1)], src [(2, 2)]] [] [(1, 2, .same)] = false := by decide +kernel
example : check [dst [(1, 1)], src [(2, 2)]] = true ∧ check [dst [(1, 2)], src [(1, 2)]] [] [(1, 2, .same)] = true := by decide +kernel
abbrev four (p : Place) (u : Use) : Block := ⟨p, 4, 4, [⟨0, 4, 1, []⟩], u, false, false⟩
example : check [u64 (.reg 0), four (.after (.reg 0) 12) .update, four (.reg 1) .read, u64 (.before (.reg 1) 8)] [] [(2, 3, .same)] = false := by decide +kernel
example : check [u64 (.reg 0), four (.after (.reg 0) 16) .update, four (.reg 1) .read, u64 (.before (.reg 1) 8)] [] [(2, 3, .same)] = true := by decide +kernel
/-! A limit that is the end of an array. Refused if one is written: a text that reaches its limit then always overlaps the array. Refused: x1 above x1. -/
example : check [] [upTo 1 (.reg 0) 1, text 2 (some (.minus 1 2))] = true := by decide +kernel
example : check [] [upTo 1 (.reg 0) 1, text 2 (some (.minus 1 2)) .update] = false ∧ check [] [upTo 1 (.reg 0) 1 .update, text 2 (some (.minus 1 2))] = false := by decide +kernel
example : check [] [upTo 1 (.reg 0) 1, text 2 (some (.minus 1 1))] = false := by decide +kernel
/-- Numbers of 2 bytes from x1 - 8 to x0, and a text from x1 up to x0: its limit is always even. -/
example : check [] [upTo 2 (.before (.reg 1) 8) 0, text 1 (some (.minus 0 1))] = false := by decide +kernel
/-! No call at all: a chain of limits, x1 - x1, a circle, all bytes are end marks, U64 at x0 and x0 + 4, SP + 8 and 16. -/
example : check [] [text 0 (some (.minus 1 0)), text 2 (some (.minus 3 1)), ⟨1, .reg 4, .reg 3, .read⟩] = false := by decide +kernel
example : check [] [text 0 (some (.minus 1 1))] = false ∧ check [] [text 0 (some (.minus 2 3)), text 1 (some (.minus 3 2))] = false := by decide +kernel
example : check [] [⟨1, .reg 0, .upTo [(100, 255), (0, 120)] none, .read⟩] = false := by decide +kernel
example : check [u64 (.reg 0), u64 (.after (.reg 0) 4)] = false := by decide +kernel
example : check [⟨.after (.belowSP 0) 8, 16, 16, [⟨0, 8, 2, []⟩], .read, false, false⟩] = false := by decide +kernel
/-- A chain of limits where all calls exist. -/
example : check [] [text 0 (some (.minus 3 0)), text 1 (some (.minus 3 4)), text 2 (some (.minus 4 0))] = true := by decide +kernel

/-! 32 honest headers. Four are refused, with the reason. -/
/-- 01 memcmp(a,b,n) -/
example : check [] [⟨1, (.reg 0), (.reg 2), .read⟩, ⟨1, (.reg 1), (.reg 2), .read⟩] [] = true := by decide +kernel
/-- 02 sum(&[u64]) -/
example : check [] [⟨8, (.reg 0), (.reg 1), .read⟩] [] = true := by decide +kernel
/-- 03 strnlen(s,max) -/
example : check [] [⟨1, (.reg 0), (.upTo [(0, 0)] (some (.reg 1))), .read⟩] [] = true := by decide +kernel
/-- 04 range(first,last) u32 -/
example : check [] [⟨4, (.reg 0), (.endAt 1), .read⟩] [] = true := by decide +kernel
/-- 05 &{ptr,len} -/
example : check [⟨(.reg 0), 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩], .read, false, false⟩] [⟨4, (.stored (.reg 0) 0), (.stored (.reg 0) 8 8), .read⟩] [] = true := by decide +kernel
/-- 06 ring{buf,cap,head,len} -/
example : check [⟨(.reg 0), 32, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩, ⟨16, 8, 1, []⟩, ⟨24, 8, 1, []⟩], .read, false, false⟩] [⟨1, (.stored (.reg 0) 0), (.stored (.reg 0) 8 8), .read⟩] [] = true := by decide +kernel
/-- 07 merge(first,mid,last). REFUSED: x1 is an end and a start (open wish) -/
example : check [] [⟨8, (.reg 0), (.endAt 1), .read⟩, ⟨8, (.reg 1), (.endAt 2), .read⟩] [] = false := by decide +kernel
/-- 07b merge as one array + mid is a number -/
example : check [] [⟨8, (.reg 0), (.endAt 2), .read⟩] [] = true := by decide +kernel
/-- 08 matrix rows*4 -/
example : check [] [⟨4, (.reg 0), (.sum 0 [(4, 1)]), .read⟩] [] = true := by decide +kernel
/-- 09 optional struct -/
example : check [⟨(.reg 0), 8, 4, [⟨0, 4, 1, []⟩, ⟨4, 4, 1, []⟩], .read, true, false⟩] [] [] = true := by decide +kernel
/-- 10 two views: bytes n, words n/4. REFUSED: one place twice; 10b is the same header and passes -/
example : check [] [⟨1, (.reg 0), (.reg 1), .read⟩, ⟨4, (.reg 0), (.computed (.reg 1 64 false) 0 4 1), .read⟩] [] = false := by decide +kernel
/-- 10b two views, second written x0-4+4 -/
example : check [] [⟨1, (.reg 0), (.reg 1), .read⟩, ⟨4, (.after (.before (.reg 0) 4) 4), (.computed (.reg 1 64 false) 0 4 1), .read⟩] [] = true := by decide +kernel
/-- 11 pascal text u8 len -/
example : check [] [⟨1, (.reg 0), (.computed (.stored (.reg 0) 0 1 false) 1 1 1), .read⟩] [] = true := by decide +kernel
/-- 12 linked pair, next or null -/
example : check [⟨(.reg 0), 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩], .read, false, false⟩, ⟨(.stored (.reg 0) 8), 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩], .read, true, false⟩] [] [] = true := by decide +kernel
/-- 13 strcmp -/
example : check [] [⟨1, (.reg 0), (.upTo [(0, 0)] none), .read⟩, ⟨1, (.reg 1), (.upTo [(0, 0)] none), .read⟩] [] = true := by decide +kernel
/-- 14 text up to end pointer -/
example : check [] [⟨1, (.reg 0), (.upTo [(10, 10)] (some (.minus 1 0))), .read⟩] [] = true := by decide +kernel
/-- 15 memmem(h,hn,n,nn) -/
example : check [] [⟨1, (.reg 0), (.reg 1), .read⟩, ⟨1, (.reg 2), (.reg 3), .read⟩] [] = true := by decide +kernel
/-- 16 dot(int n,x,y) -/
example : check [] [⟨8, (.reg 1), (.computed (.reg 0 32 true) 0 1 1), .read⟩, ⟨8, (.reg 2), (.computed (.reg 0 32 true) 0 1 1), .read⟩] [] = true := by decide +kernel
/-- 17 {u32 n; u32 data[]} -/
example : check [⟨(.reg 0), 4, 4, [⟨0, 4, 1, []⟩], .read, false, false⟩] [⟨4, (.after (.reg 0) 4), (.stored (.reg 0) 0 4), .read⟩] [] = true := by decide +kernel
/-- 18 {u32 len<=60; u8 buf[60]} -/
example : check [⟨(.reg 0), 64, 4, [⟨0, 4, 1, [(0, 60)]⟩, ⟨4, 1, 60, []⟩], .read, false, false⟩] [⟨1, (.after (.reg 0) 4), (.stored (.reg 0) 0 4), .read⟩] [] = true := by decide +kernel
/-- 19 memcpy(d,s,n) -/
example : check [] [⟨1, (.reg 0), (.reg 2), .fill⟩, ⟨1, (.reg 1), (.reg 2), .read⟩] [] = true := by decide +kernel
/-- 20 block cipher out=in allowed -/
example : check [⟨(.reg 0), 16, 1, [⟨0, 1, 16, []⟩], .fill, false, false⟩, ⟨(.reg 1), 16, 1, [⟨0, 1, 16, []⟩], .read, false, false⟩] [] [(1, 2, .same)] = true := by decide +kernel
/-- 21 slice, 1<=n<=100 as range of x1. REFUSED: x1 is a number of elements and has a range: write it into `allowed` -/
example : check [] [⟨8, (.reg 0), (.reg 1), .read⟩] [] (inputs := [⟨1, 0, 64, [(1, 100)]⟩]) = false := by decide +kernel
/-- 22 struct with bool, also as bytes. REFUSED: the byte with a range, seen a second time as a plain byte: leave out one view -/
example : check [⟨(.reg 0), 8, 4, [⟨0, 4, 1, []⟩, ⟨4, 1, 1, [(0, 1)]⟩], .read, false, false⟩] [⟨1, (.after (.before (.reg 0) 8) 8), (.fixed 8), .read⟩] [] = false := by decide +kernel
/-- 23 malloc header size @ x0-8 -/
example : check [⟨(.before (.reg 0) 8), 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩] [⟨1, (.reg 0), (.stored (.before (.reg 0) 8) 0 8), .read⟩] [] = true := by decide +kernel
/-- 24 container_of, member at 4 of 8-aligned -/
example : check [⟨(.before (.reg 0) 4), 16, 8, [⟨0, 4, 1, []⟩, ⟨4, 4, 1, []⟩, ⟨8, 8, 1, []⟩], .read, false, false⟩] [] [] = true := by decide +kernel
/-- 25 key=value: 2 texts, one end -/
example : check [] [⟨1, (.reg 0), (.upTo [(61, 61)] (some (.minus 2 0))), .read⟩, ⟨1, (.reg 1), (.upTo [(0, 0)] (some (.minus 2 1))), .read⟩] [] = true := by decide +kernel
/-- 26 text inside slice (first,last) -/
example : check [] [⟨1, (.reg 0), (.endAt 1), .read⟩, ⟨1, (.reg 2), (.upTo [(0, 0)] (some (.minus 1 2))), .read⟩] [] = true := by decide +kernel
/-- 27 int (*)(char*buf,n) n as limit and count -/
example : check [] [⟨1, (.reg 0), (.upTo [(0, 0)] (some (.reg 2))), .read⟩, ⟨1, (.reg 1), (.reg 2), .fill⟩] [] = true := by decide +kernel
/-- 28 9th argument on the stack -/
example : check [⟨(.belowSP 0), 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩] [⟨8, (.reg 0), (.stored (.belowSP 0) 0 8), .read⟩] [] = true := by decide +kernel
/-- 29 tagged pointer, tag 1: field x0-1 -/
example : check [⟨(.before (.reg 0) 1), 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩] [] [] = true := by decide +kernel
/-- 30 {n; rows*cols} two counts from one struct -/
example : check [⟨(.reg 0), 24, 8, [⟨0, 8, 1, []⟩, ⟨8, 4, 1, []⟩, ⟨12, 4, 1, []⟩, ⟨16, 8, 1, []⟩], .read, false, false⟩] [⟨4, (.stored (.reg 0) 0), (.stored (.reg 0) 8 4), .read⟩, ⟨4, (.stored (.reg 0) 16), (.stored (.reg 0) 12 4), .read⟩] [] = true := by decide +kernel
end Sixth

section
open IsaWitness.Std.UserView IsaWitness.Std.Translate KitMem
/-- No state lends 2^55 bytes: the code would lie in them. -/
theorem no_room {E : Env} {s : State} {p : BitVec 64} (safe : E.Safe) (start : At E p s) (lent : StackGiven (2^55) E s) : False := by
  obtain ⟨_, w, mem, _⟩ := start
  have top : s.regs.SP_EL0.toNat = 2^55 := Nat.le_antisymm lent.low lent.room
  have zero : below s (2^55) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    unfold below
    rw [BitVec.toNat_sub, top]; decide
  have fit := safe.low p w mem
  have all := lent.bytes.inW p
  rw [zero] at all
  refine safe.clear p w mem 0 (by decide) ?_
  rw [show p + BitVec.ofNat 64 0 = p from BitVec.add_zero p]
  refine all ⟨p.toNat, by omega, ?_⟩
  refine (tagEq_iff_of_lt ?_ ?_).mpr ?_
  all_goals first | (simp; done) | (simp; omega)
/-- Two arrays with one end are refused, whatever the uses, `meet` and `allowed` are. -/
theorem same_end_refused (f : Code) (reaches : List Code) (u v : Use) (meet : List (Nat × Nat × Meet)) (allowed : State → Ins [] → Rows [⟨4, .reg 0, .endAt 2, u⟩, ⟨4, .reg 1, .endAt 2, v⟩] → Prop) :
    ¬ Satisfiable f reaches [] [⟨4, .reg 0, .endAt 2, u⟩, ⟨4, .reg 1, .endAt 2, v⟩] [] meet allowed (fun _ _ _ => 0) 0 := by
  rintro ⟨plan, E, s, xs, ys, _, _, _, _, _, _, _, _, ⟨g1, g2, _⟩, _, _, _, _, size, _, apart, _⟩
  have c1 : arg 64 s 2 = arg 64 s 0 + BitVec.ofNat 64 (4 * List.length (α := BitVec (4 * 8)) ys.1) := g1.count
  have c2 : arg 64 s 2 = arg 64 s 1 + BitVec.ofNat 64 (4 * List.length (α := BitVec (4 * 8)) ys.2.1) := g2.count
  have l1 : (arg 64 s 0).toNat + 4 * List.length (α := BitVec (4 * 8)) ys.1 ≤ 2^55 := g1.low
  have l2 : (arg 64 s 1).toNat + 4 * List.length (α := BitVec (4 * 8)) ys.2.1 ≤ 2^55 := g2.low
  have z1 : 0 < 4 * List.length (α := BitVec (4 * 8)) ys.1 := size ⟨u.writes, arg 64 s 0, 4 * List.length (α := BitVec (4 * 8)) ys.1⟩ (List.Mem.head _)
  have z2 : 0 < 4 * List.length (α := BitVec (4 * 8)) ys.2.1 :=
    size ⟨v.writes, arg 64 s 1, 4 * List.length (α := BitVec (4 * 8)) ys.2.1⟩ (List.Mem.tail _ (List.Mem.head _))
  have h := apart 1 2 (show 1 < 3 by decide) (show 2 < 3 by decide) (by decide)
  have none : oneRoot [] [⟨4, .reg 0, .endAt 2, u⟩, ⟨4, .reg 1, .endAt 2, v⟩] = [] := by cases u <;> cases v <;> decide
  rw [none] at h
  rcases h with ⟨h, _⟩ | h | ⟨h, _⟩ | h
  · exact absurd (show true = false from h) (by decide)
  · have h : Versions.Apart (arg 64 s 0) (4 * List.length (α := BitVec (4 * 8)) ys.1) (arg 64 s 1) (4 * List.length (α := BitVec (4 * 8)) ys.2.1) := h
    generalize 4 * List.length (α := BitVec (4 * 8)) ys.1 = m at *
    generalize 4 * List.length (α := BitVec (4 * 8)) ys.2.1 = k at *
    have last := h (k - 1) (by omega)
    have e := congrArg BitVec.toNat (c1.symm.trans c2)
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at last e
    omega
  · exact absurd h (List.not_mem_nil)
  · exact absurd h (List.not_mem_nil)
/-- The stack that no caller can lend is refused for every function and header. -/
theorem no_stack_refused {f : Code} {reaches : List Code} {blocks : List Block} {arrays : List ArrayArg} {inputs : List RegBits}
    {meet : List (Nat × Nat × Meet)} {allowed : State → Ins blocks → Rows arrays → Prop} {stack : State → Ins blocks → Rows arrays → Nat} :
    ¬ Satisfiable f reaches blocks arrays inputs meet allowed stack (2^55) := by
  rintro ⟨plan, E, s, xs, ys, _, safe, _, start, _, _, _, _, _, _, _, lent, full, _⟩
  have full : stack s xs ys = 2^55 := full
  rw [full] at lent
  exact no_room safe start (lent (by decide))
end

/-! ## 5. One contents only, for blocks and arrays -/

theorem wordView_unique {V : Bytes} {p : BitVec 64} {n : Nat} {d e : BitVec (n * 8)}
    (h : Versions.wordView V p n d) (k : Versions.wordView V p n e) : d = e := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have byte : d.extractLsb' (8 * (j / 8)) 8 = e.extractLsb' (8 * (j / 8)) 8 :=
    Versions.View.agree h k (j / 8) (by omega)
  have bit := congrArg (fun z : BitVec 8 => z.getLsbD (j % 8)) byte
  have low : j % 8 < 8 := Nat.mod_lt j (by decide)
  have back : 8 * (j / 8) + j % 8 = j := Nat.div_add_mod j 8
  simpa [BitVec.getLsbD_extractLsb', low, back] using bit
theorem holds_unique {V : Bytes} {base : BitVec 64} : (ps : List Part) → {x y : Contents ps} →
    Holds V base ps x → Holds V base ps y → x = y
  | [], _, _, _, _ => rfl
  | _ :: ps, _, _, h, k =>
    Prod.ext (Vector.ext fun i hi => wordView_unique (h.1 i hi) (k.1 i hi)) (holds_unique ps h.2 k.2)
/-- For a block that is read or updated. -/
theorem lent_unique {b : Block} {E : Env} {s : State} {x y : Contents b.parts} (known : b.use = .read ∨ b.use = .update)
    (h : BlockGiven b E s x) (k : BlockGiven b E s y) : x = y :=
  holds_unique b.parts (h.read known).2.1 (k.read known).2.1
/-- For `fill` and `scratch` it is wrong, and it must be: every contents fits, so a model that uses them cannot be proved. -/
theorem fill_any {b : Block} {E : Env} {s : State} {x y : Contents b.parts} (unknown : b.use = .fill ∨ b.use = .scratch)
    (h : BlockGiven b E s x) : BlockGiven b E s y :=
  ⟨h.some, h.low, h.aligned, fun r => (by rcases unknown with u | u <;> rw [u] at r <;> rcases r with r | r <;> cases r), h.write⟩
theorem option_inj {α : Type} : (n : Bool) → {x y : OrNull n α} → OrNull.option n x = OrNull.option n y → x = y
  | true, _, _, h => h
  | false, _, _, h => Option.some.inj h
/-- Where the pointer is 0, the computed address is 0. The other direction is false: `before p 8` for p = 8. -/
theorem absent_zero {s : State} : (p : Place) → p.absent s → p.address s = 0
  | .reg _, h | .belowSP _, h | .start _, h | .stored _ _, h | .thread _, h => h
  | .before p _, h | .after p _, h | .plus p _ _ _, h => by simp only [Place.address, ite_eq_left (absent_zero p (show p.absent s from h))]
/-- All blocks together, if none is `fill` or `scratch`. -/
theorem all_unique {E : Env} {s : State} : (bs : List Block) → (∀ b ∈ bs, b.use = .read ∨ b.use = .update) → {x y : Ins bs} →
    All E s bs x → All E s bs y → x = y
  | [], _, _, _, _, _ => rfl
  | b :: bs, known, x, y, h, k => by
    have rest := all_unique bs (fun c hc => known c (List.mem_cons_of_mem b hc)) h.2 k.2
    have hx : (match OrNull.option b.null x.1 with | some z => BlockGiven b E s z | none => b.place.absent s) := h.1
    have hy : (match OrNull.option b.null y.1 with | some z => BlockGiven b E s z | none => b.place.absent s) := k.1
    refine Prod.ext (option_inj b.null ?_) rest
    cases ex : OrNull.option b.null x.1 with
    | none =>
      cases ey : OrNull.option b.null y.1 with
      | none => rfl
      | some v => rw [ex] at hx; rw [ey] at hy; exact absurd (absent_zero _ hx) hy.some
    | some u =>
      cases ey : OrNull.option b.null y.1 with
      | none => rw [ex] at hx; rw [ey] at hy; exact absurd (absent_zero _ hy) hx.some
      | some v => rw [ex] at hx; rw [ey] at hy; exact congrArg some (lent_unique (known b List.mem_cons_self) hx hy)

theorem words_agree {V : Bytes} {p : BitVec 64} {k : Nat} {xs ys : List (BitVec (k * 8))} (h : StoreLoop.Words V p k xs)
    (l : StoreLoop.Words V p k ys) (i : Nat) (hx : i < xs.length) (hy : i < ys.length) : xs[i] = ys[i] :=
  wordView_unique (h.get hx) (l.get hy)
/-- A text cannot end earlier for the same memory. -/
theorem ends_not_earlier {w : Nat} {stop : Ranges} {limit : Option Nat} {b c : List (BitVec w)} {y z : Option (BitVec w)}
    (h : EndsAt stop limit b y) (k : EndsAt stop limit c z)
    (same : ∀ i (hi : i < (b ++ y.toList).length) (hj : i < (c ++ z.toList).length), (b ++ y.toList)[i] = (c ++ z.toList)[i]) :
    ¬ (b ++ y.toList).length < (c ++ z.toList).length := by
  intro less
  have long : (c ++ z.toList).length = c.length + z.toList.length := List.length_append
  have most : z.toList.length ≤ 1 := by cases z <;> simp
  cases y with
  | some y =>
    have at_end : b.length < (b ++ [y]).length := by simp
    have one : (b ++ (some y).toList).length = b.length + 1 := by simp
    have inside : b.length < c.length := by omega
    have eq := same b.length at_end (by omega)
    have eq : y = c[b.length] := by simpa [List.getElem_append_left inside] using eq
    have stops : stop.has y.toNat := by cases limit with | none => exact h.2 | some _ => exact h.2.1
    exact k.1 _ (List.getElem_mem inside) (eq ▸ stops)
  | none =>
    cases limit with
    | none => exact h.2
    | some n =>
      have hb : b.length = n := h.2
      cases z with
      | none => have hc : c.length = n := k.2; simp at less; omega
      | some z => have hc : c.length < n := k.2.2; simp at less; omega

/-- One contents only, for an array that is read or updated. `size` 0 is excluded by the check, `given` has its own theorem below. -/
theorem supplied_unique {a : ArrayArg} {E : Env} {s : State} {xs ys : List (BitVec (a.size * 8))}
    (known : a.use = .read ∨ a.use = .update) (pos : 0 < a.size) (fixed : a.length ≠ .given)
    (h : ArrayGiven a E s xs) (k : ArrayGiven a E s ys) : xs = ys := by
  have agree := words_agree (h.read known).2 (k.read known).2
  have len : xs.length = ys.length := by
    have hc := h.count
    have kc := k.count
    have hl := h.low
    have kl := k.low
    cases e : a.length with
    | fixed n => rw [e] at hc kc; exact hc.trans kc.symm
    | reg r => rw [e] at hc kc; exact hc.symm.trans kc
    | endAt r =>
      rw [e] at hc kc
      have q := congrArg BitVec.toNat (hc.symm.trans kc)
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at q
      have eq : a.size * xs.length = a.size * ys.length := by omega
      exact Nat.eq_of_mul_eq_mul_left pos eq
    | sum n ts => rw [e] at hc kc; exact hc.symm.trans kc
    | stored p o z => rw [e] at hc kc; exact hc.symm.trans kc
    | computed n p o t => rw [e] at hc kc; exact hc.symm.trans kc
    | upTo stop limit =>
      rw [e] at hc kc
      obtain ⟨b, y, rfl, hb⟩ := hc
      obtain ⟨c, z, rfl, hz⟩ := kc
      have one := ends_not_earlier hb hz agree
      have two := ends_not_earlier hz hb fun i hi hj => (agree i hj hi).symm
      omega
    | given => exact absurd e fixed
    | asMany p r z => rw [e] at hc kc; exact hc.symm.trans kc
    | anywhere n => rw [e] at hc kc; exact hc.trans kc.symm
  exact List.ext_getElem len fun i hx hy => agree i hx hy
/-- With `given` it is WRONG by the claim alone: beside every contents, the empty list fits. The equation in `allowed` has to exclude it. -/
theorem given_two {a : ArrayArg} {E : Env} {s : State} {xs : List (BitVec (a.size * 8))} (free : a.length = .given)
    (h : ArrayGiven a E s xs) : ArrayGiven a E s [] := by
  have low := h.low
  refine ⟨by rw [free]; trivial, ?_, h.aligned, fun r => ⟨?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩, fun w => ?_⟩
  · simp only [List.length_nil, Nat.mul_zero]; omega
  · have g := (h.read r).1.sub 0 (a.size * ([] : List (BitVec (a.size * 8))).length) (by simp)
    simpa using g
  · have g := (h.write w).sub 0 (a.size * ([] : List (BitVec (a.size * 8))).length) (by simp)
    simpa using g
/-- All arrays together. -/
theorem supply_unique {E : Env} {s : State} : (more : List ArrayArg) →
    (∀ a ∈ more, (a.use = .read ∨ a.use = .update) ∧ 0 < a.size ∧ a.length ≠ .given) → {x y : Rows more} →
    Supply E s more x → Supply E s more y → x = y
  | [], _, _, _, _, _ => rfl
  | a :: more, ok, _, _, h, k =>
    have first := ok a List.mem_cons_self
    Prod.ext (supplied_unique first.1 first.2.1 first.2.2 h.1 k.1)
      (supply_unique more (fun c hc => ok c (List.mem_cons_of_mem a hc)) h.2 k.2)

/-! ## 6. A limit from two addresses counts bytes, not elements
`Limit.minus` counts bytes. For elements of 2 bytes and x1 - x0 = 8 bytes it gives 8, not 4. The check
above therefore demands one-byte elements. The better repair is a division in `ArrayGiven.count`; `Limit.of` would need the element size. -/
example {s : State} (h : arg 64 s 1 = arg 64 s 0 + 8#64) (low : (arg 64 s 0).toNat ≤ 2 ^ 55) : (Limit.minus 1 0).of s = 8 := by
  show (arg 64 s 1).toNat - (arg 64 s 0).toNat = 8
  rw [h, BitVec.toNat_add]
  have : (8#64).toNat = 8 := rfl
  omega

/-! ## The example in the head of Works.lean, word for word, and the two rules of its comments at `Meet` and `RegBits` -/
namespace Head
def view : Block := ⟨.reg 0, 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩], .read, false, false⟩
def text : ArrayArg := ⟨1, .stored (.reg 0) 0, .stored (.reg 0) 8 8, .read⟩
def SumClaim (f : Code) : Prop :=
  Works f [] [view] [text] [] [] false 18 (.bits 0 0 64) [] (fun _ _ _ => True) (fun _ _ _ => 0) none
    fun _ _ ys => (BitVec.ofNat 64 (ys.1.map (·.toNat)).sum, ((), ()), ((), ()))
example : Works.headerSound [view] [text] [] [] 18 (.bits 0 0 64) [] 0 = true := by decide +kernel
/-- Nothing to tell: no tag, and no pointer that is never aligned. -/
example : (Answer.bits 0 0 64).untold = [] ∧ Memory.shifted [view] [text] = [] := by decide +kernel
abbrev pair (r : Nat) (u : Use) : Block := ⟨.reg r, 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩], u, false, false⟩
/-- swap(a, b), both written. The check accepts it and does not warn: a = b is not covered. -/
example : Works.headerSound [pair 0 .update, pair 1 .update] [] [] [] 18 .void [] 0 = true := by decide +kernel
/-- Both written: `meet` refuses the pair. -/
example : Works.headerSound [pair 0 .update, pair 1 .update] [] [] [(1, 2, .same)] 18 .void [] 0 = false := by decide +kernel
example : Works.headerSound [pair 0 .update, pair 1 .update] [] [] [(1, 2, .any)] 18 .void [] 0 = false := by decide +kernel
/-- The two certificates: a and b apart, and a = b with one block. -/
def SwapApart (f : Code) : Prop :=
  Works f [] [pair 0 .update, pair 1 .update] [] [] [] false 18 .void [] (fun _ _ _ => True) (fun _ _ _ => 0) none
    fun _ xs _ => ((), (xs.2.1, xs.1, ()), ())
def SwapSame (f : Code) : Prop :=
  Works f [] [pair 0 .update] [] [] [] false 18 .void [] (fun s _ _ => arg 64 s 1 = arg 64 s 0) (fun _ _ _ => 0) none
    fun _ xs _ => ((), (xs.1, ()), ())
example : Works.headerSound [pair 0 .update] [] [] [] 18 .void [] 0 = true := by decide +kernel
/-- `.any` does not ask rule 2 again: `a->x` must be 1 and `b->x` must be 2 passes, though a = b is then not covered. `.same` refuses it. -/
abbrev tagged (r n : Nat) (u : Use) : Block := ⟨.reg r, 8, 8, [⟨0, 8, 1, [(n, n)]⟩], u, false, false⟩
example : Works.headerSound [tagged 0 1 .update, tagged 1 2 .read] [] [] [(1, 2, .any)] 18 .void [] 0 = true := by decide +kernel
example : Works.headerSound [tagged 0 1 .update, tagged 1 2 .read] [] [] [(1, 2, .same)] 18 .void [] 0 = false := by decide +kernel
/-- An `int` count in w1: accepted. The same count with a range in `inputs`: refused, the range goes into `allowed`. -/
abbrev ints : ArrayArg := ⟨4, .reg 0, .computed (.reg 1 32 true) 0 1 1, .read⟩
example : Works.headerSound [] [ints] [] [] 18 (.bits 0 0 32) [] 0 = true := by decide +kernel
example : Works.headerSound [] [ints] [⟨1, 0, 32, [(1, 100)]⟩] [] 18 (.bits 0 0 32) [] 0 = false := by decide +kernel
/-- An array at NULL with 0 elements is covered, like strnlen(NULL, 0). -/
theorem null_empty {E : Env} {s : State} (h0 : arg 64 s 0 = 0) (h1 : arg 64 s 1 = 0) : ArrayGiven ⟨1, .reg 0, .reg 1, .read⟩ E s [] where
  count := by show (arg 64 s 1).toNat = 0; rw [h1]; rfl
  low := by show (arg 64 s 0).toNat + 1 * 0 ≤ 2^55; rw [h0]; decide
  aligned := by show (arg 64 s 0).toNat % 1 = 0; exact Nat.mod_one _
  read := fun _ => ⟨⟨⟨by show (arg 64 s 0).toNat + 1 * 0 ≤ 2^55; rw [h0]; decide, fun j hj => absurd hj (Nat.not_lt_zero j)⟩,
    fun j hj => absurd hj (Nat.not_lt_zero j)⟩, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  write := fun h => absurd rfl h
end Head

/-! ## `.same` with a struct in the stack arguments. SP is a multiple of 16 -/
namespace Seventh
/-- SP is never replaced by another root, whatever the order and the depth. -/
theorem join_keeps_sp (u v : Root × Int) (h : ¬(u.1 = .sp ∧ v.1 = .sp)) (k : Int) : join u v (.sp, k) = (.sp, k) := by
  obtain ⟨u, a⟩ := u
  obtain ⟨v, b⟩ := v
  cases u <;> cases v <;> simp_all [join, Root.put, Root.depth]
  all_goals (split <;> simp)
abbrev P (p : Place) (al : Nat) (use : Use) : Block := ⟨p, 16, al, [⟨0, 8, 2, []⟩], use, false, false⟩
abbrev T : Block := P (.after (.belowSP 0) 8) 8 .read
/-- T at SP + 8 is never a multiple of 16, so it is never the struct at x0. Refused in both orders. -/
example : Works.headerSound [T, P (.reg 0) 16 .update] [] [] [(1, 2, .same)] 18 .void [] 0 = false := by decide +kernel
example : Works.headerSound [P (.reg 0) 16 .update, T] [] [] [(1, 2, .same)] 18 .void [] 0 = false := by decide +kernel
/-- With alignment 8 it can be: accepted in both orders. -/
example : Works.headerSound [T, P (.reg 0) 8 .update] [] [] [(1, 2, .same)] 18 .void [] 0 = true := by decide +kernel
example : Works.headerSound [P (.reg 0) 8 .update, T] [] [] [(1, 2, .same)] 18 .void [] 0 = true := by decide +kernel
/-- `small_stack`: U32 at SP + 4, U32 at x0, U64 at x0 + 8. -/
abbrev one (p : Place) (n : Nat) (use : Use) : Block := ⟨p, n, n, [⟨0, n, 1, []⟩], use, false, false⟩
example : Works.headerSound [one (.after (.belowSP 0) 4) 4 .read, one (.reg 0) 4 .update, one (.after (.reg 0) 8) 8 .read] [] [] [(1, 2, .same)] 18 .void [] 0 = false := by decide +kernel
example : Works.headerSound [one (.reg 0) 4 .update, one (.after (.belowSP 0) 4) 4 .read, one (.after (.reg 0) 8) 8 .read] [] [] [(1, 2, .same)] 18 .void [] 0 = false := by decide +kernel
/-- Two entries: each is asked alone. Accepted, and a call where both hold is not covered, so a tool must refuse two `.same` entries (head of Works.lean). With the third entry it is covered. -/
abbrev two : List Block := [one (.reg 0) 8 .update, one (.reg 1) 8 .read, one (.stored (.reg 0) 0) 4 .read, one (.stored (.reg 1) 0) 4 .read, one (.reg 2) 4 .update]
example : Works.headerSound two [] [] [(1, 2, .same), (3, 5, .same)] 18 .void [] 0 = true := by decide +kernel
example : Works.headerSound two [] [] [(1, 2, .same), (3, 5, .same), (4, 5, .same)] 18 .void [] 0 = true := by decide +kernel
end Seventh

/-! ## `asMany` and `anywhere`: each header that misleads is refused, each that is meant is accepted
Tests/Works/Lengths.lean has the proofs: old claims as cases of `Works`, and one certificate for each. -/
namespace Lengths
abbrev ar (size r : Nat) (l : Length) (u : Use := .read) : ArrayArg := ⟨size, .reg r, l, u⟩
/-- `given`, a length that the caller chooses: refused, unless the claim says that it is meant so (the joint header does), and then only for an array that is read or updated. -/
def mayChoose (chosen : Bool) (arrays : List ArrayArg) (meet : List (Nat × Nat × Meet) := []) : Bool := Works.headerSound [] arrays [] meet 18 .void [] 0 chosen
example : mayChoose false [ar 4 0 .given] = false := by decide +kernel
example : mayChoose false [ar 4 0 .given .update] = false := by decide +kernel
example : mayChoose true [ar 4 0 .given] = true := by decide +kernel
example : mayChoose true [ar 4 0 .given .update] = true := by decide +kernel
example : mayChoose true [ar 4 0 .given .fill] = false := by decide +kernel
example : mayChoose true [ar 4 0 .given .scratch] = false := by decide +kernel
/-- Two of them have no common length, so they can't be named as one and the same memory: every call with two different lengths would be left out without a word. -/
example : mayChoose true [ar 4 0 .given .update, ar 4 1 .given] = true := by decide +kernel
example : mayChoose true [ar 4 0 .given .update, ar 4 1 .given] [(1, 2, .same)] = false := by decide +kernel
example : mayChoose true [ar 4 0 (.reg 2) .update, ar 4 1 (.reg 2)] [(1, 2, .same)] = true := by decide +kernel
/-! ### `asMany`: accepted -/
/-- equal(begin, end, other) -/
example : check [] [ar 4 0 (.endAt 1), ar 4 2 (.asMany 0 1 4)] = true := by decide +kernel
/-- In the other order; elements of another size; three arrays. -/
example : check [] [ar 4 2 (.asMany 0 1 4), ar 4 0 (.endAt 1)] = true := by decide +kernel
example : check [] [ar 1 0 (.endAt 1), ar 8 2 (.asMany 0 1 1)] = true := by decide +kernel
example : check [] [ar 4 0 (.endAt 1), ar 4 2 (.asMany 0 1 4), ar 4 3 (.asMany 0 1 4)] = true := by decide +kernel
/-- The result is the address of an element of either array. -/
example : check [] [ar 4 0 (.endAt 1), ar 4 2 (.asMany 0 1 4)] [] (.found 4 0 0) = true ∧
    check [] [ar 4 0 (.endAt 1), ar 4 2 (.asMany 0 1 4)] [] (.elementAt 4 2 0) = true := by decide +kernel
/-- copy(dst, src, end of dst) and copy(dst, src, end of src): the array that is counted, or the one that counts, is written. -/
example : check [] [ar 4 0 (.endAt 2) .fill, ar 4 1 (.asMany 0 2 4)] = true := by decide +kernel
example : check [] [ar 4 0 (.asMany 1 2 4) .fill, ar 4 1 (.endAt 2)] = true := by decide +kernel
/-- The two rules together: `.same`, and one of the two is written. Both ways round, for `fill` and `update`. `same_covered` in Lengths.lean: x0 = x1 is then covered. -/
example : check [] [ar 4 0 (.endAt 2) .fill, ar 4 1 (.asMany 0 2 4)] [(1, 2, .same)] = true := by decide +kernel
example : check [] [ar 4 0 (.endAt 2) .update, ar 4 1 (.asMany 0 2 4)] [(1, 2, .same)] = true := by decide +kernel
example : check [] [ar 4 0 (.asMany 1 2 4) .fill, ar 4 1 (.endAt 2)] [(1, 2, .same)] = true := by decide +kernel
example : check [] [ar 4 0 (.endAt 2), ar 4 1 (.asMany 0 2 4) .update] [(1, 2, .same)] = true := by decide +kernel
/-! ### `asMany`: refused -/
/-- It counts itself; two count each other; a chain. -/
example : check [] [ar 4 0 (.asMany 0 1 4)] = false := by decide +kernel
example : check [] [ar 4 0 (.asMany 2 1 4), ar 4 2 (.asMany 0 1 4)] = false := by decide +kernel
example : check [] [ar 4 0 (.endAt 1), ar 4 2 (.asMany 0 1 4), ar 4 3 (.asMany 2 1 4)] = false := by decide +kernel
/-- No such array: another start, another end, another element size (four times too many elements), a number instead of an end. -/
example : check [] [ar 4 0 (.endAt 1), ar 4 2 (.asMany 3 1 4)] = false := by decide +kernel
example : check [] [ar 4 0 (.endAt 1), ar 4 2 (.asMany 0 3 4)] = false := by decide +kernel
example : check [] [ar 4 0 (.endAt 1), ar 4 2 (.asMany 0 1 1)] = false := by decide +kernel
example : check [] [ar 4 0 (.reg 1), ar 4 2 (.asMany 0 1 4)] = false := by decide +kernel
/-- The second array starts where the first ends; the end is also a number of elements; the end has a range. -/
example : check [] [ar 4 0 (.endAt 1), ar 4 1 (.asMany 0 1 4)] = false := by decide +kernel
example : check [] [ar 4 0 (.endAt 1), ar 4 2 (.asMany 0 1 4), ar 4 3 (.reg 1)] = false := by decide +kernel
example : check [] [ar 4 0 (.endAt 1), ar 4 2 (.asMany 0 1 4)] (inputs := [⟨1, 0, 64, [(1, 100)]⟩]) = false := by decide +kernel
/-- `.same` for two element sizes: one number of elements, not of bytes. Control: `.any`. And both written. -/
example : check [] [ar 4 0 (.endAt 2) .fill, ar 1 1 (.asMany 0 2 4)] [(1, 2, .same)] = false ∧
    check [] [ar 4 0 (.endAt 2) .fill, ar 1 1 (.asMany 0 2 4)] [(1, 2, .any)] = true := by decide +kernel
example : check [] [ar 4 0 (.endAt 2) .fill, ar 4 1 (.asMany 0 2 4) .fill] [(1, 2, .same)] = false := by decide +kernel
/-- `b` counts `a`, is written, and may be `a`. Then x2 is the end of a written array and the limit of a text. Without
rule 1 it would pass, and no call with x0 = x1 would be covered where the text starts inside `a`. Refused by rule 1. -/
abbrev limited (u : Use) : List ArrayArg := [ar 1 0 (.endAt 2), ar 1 1 (.asMany 0 2 1) u, ar 1 3 (.upTo [(0, 0)] (some (.minus 2 3)))]
example : check [] (limited .update) [(1, 2, .same)] = false ∧ oneRole (registerRows [] (limited .update) []) = false := by decide +kernel
/-- The price: refused without `.same`, too, where it would be right. Control: `b` only read. -/
example : check [] (limited .update) = false ∧ check [] (limited .read) = true := by decide +kernel

/-! ### `anywhere`: accepted -/
abbrev table (r : Nat := 0) (n : Nat := 2) (u : Use := .read) : ArrayArg := ar 1 r (.anywhere n) u
example : check [] [table] = true ∧ check [] [table, table 1 4] = true ∧ check [] [table 0 8192] = true := by decide +kernel
/-- Beside it: only read, elements of 1 byte. Their own addresses may be the result. -/
example : check [] [table, ar 1 1 (.fixed 4)] = true ∧ check [] [table, ar 1 1 (.reg 2)] [] (.elementAt 1 1 0) = true := by decide +kernel
/-! ### `anywhere`: refused -/
/-- No numbers; too many; written; elements that are not bytes. Control: `.fixed 0` stays as it was. -/
example : check [] [table 0 0] = false ∧ check [] [ar 1 0 (.fixed 0)] = true := by decide +kernel
example : check [] [table 0 8193] = false := by decide +kernel
example : check [] [table 0 2 .update] = false ∧ check [] [table 0 2 .fill] = false := by decide +kernel
example : check [] [ar 8 0 (.anywhere 2)] = false := by decide +kernel
/-- `anywhere` only to be rid of the alignment of other loads: beside a struct, a struct on the stack, own stack, an array of 8-byte elements, anything written. Controls: the
same with `.fixed`. -/
example : check [cell 1 .read] [table] = false ∧ check [cell 1 .read] [ar 8 0 (.fixed 2)] = true := by decide +kernel
example : check [⟨.belowSP 0, 16, 16, [⟨0, 8, 2, []⟩], .read, false, false⟩] [table] = false := by decide +kernel
example : check [] [table] (maxStack := 16) = false ∧ check [] [ar 8 0 (.fixed 2)] (maxStack := 16) = true := by decide +kernel
example : check [] [table, ar 8 1 (.fixed 2)] = false ∧ check [] [ar 8 0 (.fixed 2), ar 8 1 (.fixed 2)] = true := by decide +kernel
example : check [cell 1 .fill] [table] = false ∧ check [] [table, ar 4 1 (.fixed 4) .fill] = false := by decide +kernel
/-- The address of an element would count bytes. One pointer, two meanings. As the array that `asMany` counts. -/
example : check [] [table] [] (.elementAt 8 0 0) = false ∧ check [] [table] [] (.elementAt 1 0 0) = false ∧ check [] [table] [] (.found 1 0 0) = false := by decide +kernel
example : check [cell 0 .read] [table] = false := by decide +kernel
example : check [] [table, ar 1 1 (.asMany 0 2 1)] = false := by decide +kernel

/-! ### `anywhere`: nothing else in the header may limit the table's address. So every array beside it has elements of 1 byte -/
/-- `n` elements of `size` bytes, `k` bytes behind x0. -/
abbrev behind (size k n : Nat) : ArrayArg := ⟨size, .after (.reg 0) k, .fixed n, .read⟩
/-- A packed struct, two U64 and then four U32: the U32 need x0 at a multiple of 4, so three of four addresses would not be covered, and nobody would say so.
Control: bytes behind the table. -/
example : check [] [table, behind 4 16 4] = false ∧ check [] [behind 4 16 4, table] = false ∧ check [] [table, behind 1 16 16] = true := by decide +kernel
/-- The same with U16, with no element at all, with a number of elements in x1, and in front of x0. -/
example : check [] [table, behind 2 16 4] = false ∧ check [] [behind 2 16 4, table] = false ∧ check [] [table, behind 4 16 0] = false ∧
    check [] [table, ⟨4, .after (.reg 0) 16, .reg 1, .read⟩] = false := by decide +kernel
example : check [] [table, ⟨4, .before (.reg 0) 16, .fixed 4, .read⟩] = false ∧ check [] [⟨4, .before (.reg 0) 16, .fixed 4, .read⟩, table] = false := by decide +kernel
/-- The other way round: U32 at x0, and the table 1 or 8 bytes behind x0. Control: eight bytes at x0. -/
example : check [] [ar 4 0 (.fixed 1), ⟨1, .after (.reg 0) 1, .anywhere 2, .read⟩] = false ∧
    check [] [⟨1, .after (.reg 0) 1, .anywhere 2, .read⟩, ar 4 0 (.fixed 1)] = false := by decide +kernel
example : check [] [ar 4 0 (.fixed 2), ⟨1, .after (.reg 0) 8, .anywhere 2, .read⟩] = false ∧
    check [] [ar 1 0 (.fixed 8), ⟨1, .after (.reg 0) 8, .anywhere 2, .read⟩] = true := by decide +kernel
/-- Two tables from one pointer limit nothing. -/
example : check [] [table, ⟨1, .after (.reg 0) 16, .anywhere 2, .read⟩] = true := by decide +kernel
/-- A table counted from SP, a multiple of 16: "any address" would say nothing. Control: the same bytes with `.fixed`. -/
example : check [] [⟨1, .belowSP 0, .anywhere 2, .read⟩] = false ∧ check [] [⟨1, .after (.belowSP 0) 8, .anywhere 2, .read⟩] = false ∧
    check [] [⟨1, .belowSP 0, .fixed 16, .read⟩] = true := by decide +kernel
/-- The price: U32 at ANOTHER pointer are refused, too. They limit nothing: stricter than needed, and it may come back later. -/
example : check [] [table, ar 4 1 (.fixed 4)] = false ∧ check [] [table, ar 4 1 (.reg 2)] = false ∧ check [] [table, ar 4 1 (.endAt 2)] = false := by decide +kernel
/-- x0 as the end of an array of U32 at x1, and a second array that counts it. Rule 1 (`oneRole`) alone refuses both: x0 is a start and an end. -/
example : check [] [table, ar 4 1 (.endAt 0)] = false ∧ check [] [table, ar 4 1 (.endAt 0), ar 4 2 (.asMany 1 0 4)] = false ∧
    oneRole (registerRows [] [table, ar 4 1 (.endAt 0)] []) = false ∧
    oneRole (registerRows [] [table, ar 4 1 (.endAt 0), ar 4 2 (.asMany 1 0 4)] []) = false := by decide +kernel
/-- `asMany` beside a table, with the end in x2: refused for U32, accepted for bytes. -/
example : check [] [table, ar 4 1 (.endAt 2), ar 4 3 (.asMany 1 2 4)] = false ∧
    check [] [table, ar 1 1 (.endAt 2), ar 1 3 (.asMany 1 2 1)] = true := by decide +kernel
/-! Refused before this rule, by others. -/
/-- A struct behind the table: no struct at all beside `anywhere`. -/
example : check [⟨.after (.reg 0) 16, 4, 4, [⟨0, 4, 1, []⟩], .read, false, false⟩] [table] = false := by decide +kernel
/-- x0 = x1 as an entry of `meet`: that needs a written area, and beside `anywhere` nothing is written. -/
example : check [] [table, ar 1 1 (.fixed 16)] [(1, 2, .same)] = false ∧ check [] [table, ar 1 1 (.fixed 16)] [(1, 2, .any)] = false ∧
    check [] [table, ar 1 1 (.fixed 16) .fill] [(1, 2, .same)] = false := by decide +kernel
/-- x0 as a number of elements, or with a range. -/
example : check [] [table, ar 1 1 (.reg 0)] = false ∧ check [] [table] (inputs := [⟨0, 0, 64, [(4294967296, 4294967300)]⟩]) = false := by decide +kernel

/-! ### The alignment that a listing states -/
/-- One instruction that states alignment 1, and `ret`. -/
def states1 (op : Listing.Op) : Code := ⟨0x600000, ⟨0, 2, fun i => (if i = 0 then op else .ret ⟨30⟩).encode, fun i => if i = 0 then op else .ret ⟨30⟩,
  fun i => (if i = 0 then op else .ret ⟨30⟩).indices i⟩, fun _ => 1⟩
/-- `ldr x1, [x0]`: only with a table at any address, and only in the function itself. -/
example : alignedFor [table] (states1 (.ldrU ⟨1, 0, 0, 1⟩)) = true ∧ alignedFor [ar 8 0 (.fixed 2)] (states1 (.ldrU ⟨1, 0, 0, 1⟩)) = false := by decide +kernel
example : (alignedFor [table] (states1 (.ldrU ⟨1, 0, 0, 1⟩)) && [states1 (.ldrU ⟨1, 0, 0, 1⟩)].all Code.aligned) = false := by decide +kernel
/-- `ldr w1, [x0]`, `ldr x0, [x1, x2, lsl #3]`, `ldp x1, x2, [x0]`, `str x1, [x0]`: never. -/
example : alignedFor [table] (states1 (.ldrU ⟨0, 0, 0, 1⟩)) = false ∧ alignedFor [table] (states1 (.ldrReg ⟨1, 2, 3, 1, 1, 0⟩)) = false ∧
    alignedFor [table] (states1 (.ldp ⟨1, 0, 2, 0, 1⟩)) = false ∧ alignedFor [table] (states1 (.strU ⟨1, 0, 0, 1⟩)) = false := by decide +kernel
/-- Old headers: the field is the old one by unfolding, so old proofs fit as they are. -/
example (f : Code) (reaches : List Code) : (alignedFor [] f && reaches.all Code.aligned) = (f :: reaches).all Code.aligned := rfl
example (f : Code) (reaches : List Code) :
    (alignedFor [ar 4 0 (.endAt 1), ar 1 2 (.fixed 3)] f && reaches.all Code.aligned) = (f :: reaches).all Code.aligned := rfl
example (f : Code) (h : [f].all Code.aligned = true) : (alignedFor [ar 4 0 (.reg 1)] f && ([] : List Code).all Code.aligned) = true := h
end Lengths

end CertiFFI.Card.Entry.CallSafety.Claim.Memory.Tests
end
