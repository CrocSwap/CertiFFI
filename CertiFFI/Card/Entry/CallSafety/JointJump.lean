/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.JointCall
public import CertiFFI.Card.Entry.CallSafety.JointBranch

/-! A jump (`B`) into a certified function as the LAST step of a caller with structs.
The callee returns to OUR caller: x30 already holds our return address `E.ret`. So the callee's entry is that of a call from the address
`E.ret - 4`, and all that is known about a call (`Entry`, `passNow`, `updated`, `Left`) holds here too. -/
open IsaWitness.Release.Export.KitMem (Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.PathCall
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open Versions (Apart SameOn wordView)
open IsaWitness.Release.Export.KitMem (Untagged)
open Claim (Code Loaded only)
open Claim.Memory Joint
set_option autoImplicit false
variable {plan : AccessPlan} {E : Env} {base target pc : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i F N most : Nat}
  {f : Code} {reaches : List Code} {s u v : State} {out : StateSnap} {rest : List Area}

/-! ## 1. What a caller with several areas knows after a callee, however the callee was reached
Text and proof are `callBlocksAt` of fan-structcall (CallBlocks.lean, 97e8e25a), with the run of the callee as the premise `runs`. -/

/-- A frame of 0 bytes has room for slots of 0 bytes only. -/
theorem noSlots {V : Bytes} {p : BitVec 64} : (ps : List Part) → (y : Contents ps) → Inside 0 ps → Claim.Memory.Holds V p ps y
  | [], _, _ => trivial
  | q :: ps, y, fits => by
    have h : q.offset + q.size * q.count ≤ 0 := fits q List.mem_cons_self
    refine ⟨fun j hj => ?_, noSlots ps y.2 fun r m => fits r (List.mem_cons_of_mem _ m)⟩
    have zero : q.size = 0 := by
      rcases Nat.eq_zero_or_pos q.size with z | z
      · exact z
      · have := Nat.mul_pos z (show 0 < q.count by omega)
        omega
    intro k hk
    omega

theorem blocksFrom {more : List Area} {fs : List Code} {next : BitVec 64} {Went : Nat → State → Prop} {blocks : List Block} {arrays : List ArrayArg} {inputs : List RegBits} {free18 : Bool} {kept : Nat}
    {answer : Answer} {results : List RegBits} {allowed : State → Ins blocks → Rows arrays → Prop}
    {stack : State → Ins blocks → Rows arrays → Nat}
    {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}
    (still : ∀ c ∈ more, c.written = false ∧ c ∈ rest)
    (now : OthersUnchanged s (⟨true, below s N, N⟩ :: rest) out.V) (apart : ApartAll [] (⟨true, below s N, N⟩ :: rest))
    (room : N ≠ 0 → StackGiven N E s) (fit : F + most ≤ N) (whole : F % 16 = 0) (lane : N % 16 = 0)
    (sp : out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 F) (xs : Ins blocks) (ys : Rows arrays)
    (numbers : ∀ v, Entry E target pc s out v → (∀ w ∈ inputs, w.ok v.regs.gpr) ∧
      allowed v xs ys ∧ stack v xs ys ≤ most ∧ stack v xs ys % 16 = 0)
    (given : ∀ v, Entry E target pc s out v →
      All (only E fs next) v blocks xs ∧
      Supply (only E fs next) v arrays ys)
    (owner : Nat → Nat)
    (owned : ∀ v, Entry E target pc s out v →
      ∀ j (hj : j < (calleeData blocks arrays v xs ys).length),
        ∃ ho : owner j < rest.length, Within (calleeData blocks arrays v xs ys)[j] rest[owner j])
    (split : ∀ v, Entry E target pc s out v →
      ∀ a b (ha : a < (calleeData blocks arrays v xs ys).length) (hb : b < (calleeData blocks arrays v xs ys).length),
        a < b → owner a = owner b →
        ((calleeData blocks arrays v xs ys)[a].written = false ∧ (calleeData blocks arrays v xs ys)[b].written = false) ∨
        Apart (calleeData blocks arrays v xs ys)[a].start (calleeData blocks arrays v xs ys)[a].size
          (calleeData blocks arrays v xs ys)[b].start (calleeData blocks arrays v xs ys)[b].size)
    (runs : (∀ v, Entry E target pc s out v → Supplied blocks arrays inputs [] allowed stack (only E fs next) v xs ys ∧
        ApartAll [] (calleeAreas blocks arrays (stack v xs ys) v xs ys ++ more)) →
      (∀ v, Entry E target pc s out v → ∀ q, InAreas (calleeAreas blocks arrays (stack v xs ys) v xs ys ++ more) q →
        InAreas (⟨true, below s N, N⟩ :: rest) q) →
      ∃ v d w n, Entry E target pc s out v ∧ Went n d ∧ atSnap s w d ∧
        Left blocks arrays answer results free18 kept (stack v xs ys) (pc + 4#64) v out w xs ys (value v xs ys)) :
    ∃ v d w n, Entry E target pc s out v ∧ Went n d ∧ atSnap s w d ∧
      Left blocks arrays answer results free18 kept (stack v xs ys) (pc + 4#64) v out w xs ys (value v xs ys) ∧
      OthersUnchanged s (⟨true, below s N, N⟩ :: rest) w.V ∧
      (∀ (ps : List Part) (y : Contents ps), Inside F ps → BlockHolds s (frame F ps) out.V y → BlockHolds s (frame F ps) w.V y) ∧
      ∀ m (hm : m < rest.length) q, Claim.bytes rest[m].start rest[m].size q →
        (∀ j (hj : j < (calleeData blocks arrays v xs ys).length), owner j = m → (calleeData blocks arrays v xs ys)[j].written = true →
          ¬ Claim.bytes (calleeData blocks arrays v xs ys)[j].start (calleeData blocks arrays v xs ys)[j].size q) →
        w.V q = out.V q := by
  -- A function without stack bytes of its own gets nothing from its caller about them, and needs nothing.
  have some {p q : BitVec 64} {m : Nat} (h : Claim.bytes p m q) (le : m ≤ N) : N ≠ 0 := by
    obtain ⟨j, hj, _⟩ := h
    omega
  have spv (v : State) (enter : Entry E target pc s out v) :
      v.regs.SP_EL0 = s.regs.SP_EL0 - BitVec.ofNat 64 F := enter.regs.sp.trans sp
  -- The owner of every area of the callee, its stack included.
  have all (v : State) (enter : Entry E target pc s out v) :
      ∀ j (hj : j < (calleeAreas blocks arrays (stack v xs ys) v xs ys).length),
        ∃ ho : ownerAll owner j < ((⟨true, below s N, N⟩ : Area) :: rest).length,
          Within (calleeAreas blocks arrays (stack v xs ys) v xs ys)[j]
            ((⟨true, below s N, N⟩ : Area) :: rest)[ownerAll owner j] := by
    intro j hj
    obtain ⟨_, _, small, _⟩ := numbers v enter
    cases j with
    | zero => exact ⟨Nat.succ_pos _, fun _ => rfl, fun q h => lent_inside (room (some (m := stack v xs ys) h (by omega))) (by omega) (spv v enter) h⟩
    | succ j =>
      obtain ⟨ho, within⟩ := owned v enter j (Nat.lt_of_succ_lt_succ hj)
      exact ⟨Nat.succ_lt_succ ho, within⟩
  have covers (v : State) (enter : Entry E target pc s out v) (a : Area)
      (mem : a ∈ calleeAreas blocks arrays (stack v xs ys) v xs ys) :
      ∃ c ∈ (⟨true, below s N, N⟩ : Area) :: rest, Within a c := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
    obtain ⟨ho, within⟩ := all v enter j hj
    exact ⟨_, List.getElem_mem ho, within⟩
  have supplied (v : State) (enter : Entry E target pc s out v) :
      Supplied blocks arrays inputs [] allowed stack (only E fs next) v xs ys := by
    obtain ⟨regs, may, small, part⟩ := numbers v enter
    obtain ⟨structs, rows⟩ := given v enter
    refine ⟨regs, structs, rows, may, fun nz => lend enter (room (by omega)) (by omega) whole part lane sp, ?_⟩
    refine calleeApart (ownerAll owner) apart (all v enter) fun a b ha hb lt same => ?_
    cases b with
    | zero => exact absurd lt (Nat.not_lt_zero _)
    | succ b =>
      cases a with
      | zero => exact absurd same (Nat.succ_ne_zero _).symm
      | succ a =>
        exact split v enter a b (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb) (Nat.lt_of_succ_lt_succ lt)
          (Nat.succ.inj same)
  obtain ⟨v, d, w, n, enter, went, seen, left⟩ :=
    runs (fun v enter => ⟨supplied v enter, apartMore apart (supplied v enter).apart (covers v enter)
        fun c mem => ⟨(still c mem).1, List.mem_cons_of_mem _ (still c mem).2⟩⟩) (fun v enter q ⟨a, mem, h⟩ => by
        rcases List.mem_append.mp mem with mem | mem
        case inr => exact ⟨a, List.mem_cons_of_mem _ (still a mem).2, h⟩
        obtain ⟨c, hc, within⟩ := covers v enter a mem
        exact ⟨c, hc, within.2 q h⟩)
  have small := (numbers v enter).2.2.1
  refine ⟨v, d, w, n, enter, went, seen, left, ?_, ?_, ?_⟩
  · refine outside now left.others fun a mem written q h => ?_
    obtain ⟨c, hc, within⟩ := covers v enter a mem
    exact ⟨c, hc, within.1 written, within.2 q h⟩
  · intro ps y fits slots
    by_cases none : N = 0
    · have zero : F = 0 := by omega
      subst zero
      exact ⟨noSlots ps y fits, fun h => nomatch h⟩
    refine frame_call slots fits (room none) (by omega) (spv v enter) left.others fun a mem written j hj near => ?_
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem mem
    obtain ⟨ho, within⟩ := owned v enter m hm
    exact apart_bytes apart (i := 0) (j := owner m + 1) (Nat.succ_pos _) (Nat.succ_lt_succ ho) (Nat.succ_ne_zero _).symm (Or.inl rfl)
      (frame_inside (room none) (by omega) hj) (within.2 _ near)
  · intro m hm q here far
    refine left.others q fun a mem written near => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · exact apart_bytes apart (i := 0) (j := m + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hm) (Nat.succ_ne_zero _).symm (Or.inl rfl)
        (lent_inside (room (some (m := stack v xs ys) near (by omega))) (by omega) (spv v enter) near) here
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
      obtain ⟨ho, within⟩ := owned v enter j hj
      by_cases same : owner j = m
      · exact far j hj same written near
      · exact apart_bytes apart (i := owner j + 1) (j := m + 1) (Nat.succ_lt_succ ho) (Nat.succ_lt_succ hm)
          (fun e => same (Nat.succ.inj e)) (Or.inl (within.1 written)) (within.2 q near) here


/-! ## 2. The jump -/
theorem back4 (r : BitVec 64) : r - 4#64 + 4#64 = r := BitVec.sub_add_cancel r 4#64

/-- The snapshot before the jump, without the flags: about these a certificate says nothing at the entry. -/
abbrev noFlags (out : StateSnap) : StateSnap := { out with fl := none }

/-- After the jump the callee stands at its first instruction as after a call from `E.ret - 4`. -/
theorem jumped (cursor : At E target v) (snap : atSnap s (noFlags out) v) (link : out.g[30] = E.ret) :
    Entry E target (E.ret - 4#64) s (noFlags out) v := by
  have regs : v.regs.gpr = out.g := snap.2.1
  have same : (Return.link (E.ret - 4#64) (noFlags out)).g = out.g := by
    show out.g.setIfInBounds 30 (E.ret - 4#64 + 4#64) = out.g
    rw [back4, ← link]
    ext j hj
    rw [Vector.getElem_setIfInBounds hj]
    split
    · subst_vars; rfl
    · rfl
  refine ⟨⟨cursor, snap.1, snap.2.2.1, ?_, fun j hj _ => by rw [regs]⟩, snap.1, regs.trans same.symm, snap.2.2.1, trivial, snap.2.2.2.2⟩
  rw [back4, regs]
  exact link

theorem write_of_only {fs : List Code} {next p : BitVec 64} {n : Nat} (h : Access.WriteGrant (only E fs next) v p n) : Access.WriteGrant E v p n :=
  ⟨h.toNormal, h.byte, h.inW⟩
theorem given_of_only {fs : List Code} {next : BitVec 64} {b : Block} {x : Contents b.parts} (h : BlockGiven b (only E fs next) v x) : BlockGiven b E v x :=
  ⟨h.some, h.low, h.aligned, h.read, fun w => write_of_only (h.write w)⟩
theorem all_of_only {fs : List Code} {next : BitVec 64} : (bs : List Block) → (xs : Ins bs) → All (only E fs next) v bs xs → All E v bs xs
  | [], _, _ => trivial
  | ⟨_, _, _, _, _, true, _⟩ :: bs, (none, xs), h => ⟨h.1, all_of_only bs xs h.2⟩
  | ⟨_, _, _, _, _, true, _⟩ :: bs, (some _, xs), h => ⟨given_of_only h.1, all_of_only bs xs h.2⟩
  | ⟨_, _, _, _, _, false, _⟩ :: bs, (_, xs), h => ⟨given_of_only h.1, all_of_only bs xs h.2⟩
theorem stack_of_only {fs : List Code} {next : BitVec 64} {n : Nat} (h : StackGiven n (only E fs next) v) : StackGiven n E v :=
  ⟨⟨⟨h.bytes.alignBot, h.bytes.alignBits, h.bytes.normal, h.bytes.w16, h.bytes.low, h.bytes.inW⟩, h.bytes.byte⟩, h.room, h.low, h.aligned⟩

/-- B, callee, and its return, which is ours. No arrays yet. -/
theorem jumpWorks {scope : BitVec 64 → Prop} {blocks : List Block} {inputs : List RegBits} {free18 : Bool} {kept : Nat} {answer : Answer}
    {results : List RegBits} {allowed : State → Ins blocks → Rows [] → Prop} {stack : State → Ins blocks → Rows [] → Nat}
    {value : State → Ins blocks → Rows [] → answer.Value × Outs blocks × Results []}
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code) (loaded : Loaded plan E (f :: reaches))
    (live : 0 < f.text.count) (ok : KnownCall.tailOK base t i (Layout.pc f.pc f.text 0) = true)
    (cert : Works f reaches blocks [] inputs [] free18 kept answer results allowed stack none value) (saves : kept ≤ 30)
    (cursor : At E (Layout.pc base t i) u) (snap : atSnap s out u) (link : out.g[30] = E.ret) (low : E.ret.toNat < 2^55) (xs : Ins blocks)
    {fs : List Code} {next : BitVec 64}
    (given : ∀ v, Entry E (Layout.pc f.pc f.text 0) (E.ret - 4#64) s (noFlags out) v → Supplied blocks [] inputs [] allowed stack (only E fs next) v xs ())
    (inside : ∀ v, Entry E (Layout.pc f.pc f.text 0) (E.ret - 4#64) s (noFlags out) v → ∀ q, InAreas (calleeAreas blocks [] (stack v xs ()) v xs ()) q → scope q) :
    ∃ v d w n, Entry E (Layout.pc f.pc f.text 0) (E.ret - 4#64) s (noFlags out) v ∧
      (Run E n u d ∧ Recorded plan E scope n u d ∧ d.regs._PC = E.ret) ∧ atSnap s w d ∧
      Left blocks [] answer results free18 kept (stack v xs ()) (E.ret - 4#64 + 4#64) v (noFlags out) w xs () (value v xs ()) := by
  obtain ⟨v, one, first, entry, after⟩ :=
    KnownCall.tail (scope := scope) caller (Claim.loaded_mem _ loaded f (List.mem_cons_self ..)) live good det ok cursor snap
  have enter := jumped entry after link
  have h := given v enter
  obtain ⟨m, d, run, log, stop, done⟩ := cert plan E v loaded good det entry h.numbers xs (all_of_only blocks xs h.structs) () trivial h.permitted
    (fun n => stack_of_only (h.lent n)) h.apart low (enter.regs.link.trans (back4 _))
  obtain ⟨w, seen, left⟩ := Left.ofEnd enter rfl saves done
  exact ⟨v, d, w, _, enter, ⟨one.append run, first.append (log.widen (inside v enter)), stop⟩, seen, left⟩
end CertiFFI.Card.Entry.CallSafety.PathCall

namespace CertiFFI.Card.Entry.CallSafety.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open Claim (Code)
open Claim.Memory PathCall
set_option autoImplicit false
variable {plan : AccessPlan} {E : Env} {base : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i N most : Nat}
  {f : Code} {reaches : List Code} {s u : State} {b : Block} {r kept : Nat} {inputs : List RegBits} {answer : Answer} {results : List RegBits}
  {allowed : State → Ins [handed b r] → Rows [] → Prop} {stack : State → Ins [handed b r] → Rows [] → Nat}
  {value : State → Ins [handed b r] → Rows [] → answer.Value × Outs [handed b r] × Results []}

/-- The last jump of a caller with one struct into a function that updates the whole of it. The caller's frame is given back. `close` is the
caller's own `Final`: what it has to say about the end state, from what is known there. -/
theorem jumpStruct {α : Type} {R : α → State → Prop} {a : α} {x₀ x : Contents b.parts} {Regs : StateSnap → Prop}
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code) (loaded : Claim.Loaded plan E (f :: reaches))
    (live : 0 < f.text.count) (ok : KnownCall.tailOK base t i (Layout.pc f.pc f.text 0) = true)
    (cert : Works f reaches [handed b r] [] inputs [] false kept answer results allowed stack none value) (saves : kept ≤ 30)
    (low : E.ret.toNat < 2^55) (sep : ApartAll [] [⟨true, below s N, N⟩, ⟨true, b.base s, b.size⟩]) (room : N ≠ 0 → StackGiven N E s)
    (given : BlockGiven b E s x₀) (use : b.use = .update) (tight : b.loose = false) (inside : Inside b.size b.parts)
    (free : ∀ p ∈ b.parts, p.valid = []) (ne : r ≠ 30) (fit : most ≤ N) (lane : N % 16 = 0)
    (regs : ∀ out, Regs out → Claim.reg 64 out.g r = b.base s ∧ out.sp = s.regs.SP_EL0 ∧ out.g[30] = E.ret)
    (permitted : ∀ out v, Regs out → Entry E (Layout.pc f.pc f.text 0) (E.ret - 4#64) s (noFlags out) v →
      (∀ w ∈ inputs, w.ok v.regs.gpr) ∧ allowed v (x, ()) () ∧ stack v (x, ()) () ≤ most ∧ stack v (x, ()) () % 16 = 0)
    (close : ∀ out v w d, Regs out → Entry E (Layout.pc f.pc f.text 0) (E.ret - 4#64) s (noFlags out) v → atSnap s w d →
      BlockHolds s b w.V (value v (x, ()) ()).2.1.1 → OthersUnchanged s [⟨true, below s N, N⟩, ⟨true, b.base s, b.size⟩] w.V →
      Behind s 0 kept answer results v (value v (x, ()) ()).1 out w → w.g[30] = E.ret → w.fl = none → R a d)
    (here : Cut E s b [⟨true, below s N, N⟩, ⟨true, b.base s, b.size⟩] (Layout.pc base t i) x Regs u) :
    GivesBack plan E (InAreas [⟨true, below s N, N⟩, ⟨true, b.base s, b.size⟩]) R u a := by
  obtain ⟨out, k, cursor, _, snap, now, others, known⟩ := here
  obtain ⟨pointer, sp, link⟩ := regs out known
  have start (v : State) (enter : Entry E (Layout.pc f.pc f.text 0) (E.ret - 4#64) s (noFlags out) v) : (handed b r).base v = b.base s :=
    (enter.argAt ne 64).trans pointer
  obtain ⟨v, d, w, n, enter, ⟨run, log, stop⟩, seen, left, others', slots, _⟩ :=
    blocksFrom (E := E) (out := noFlags out) (target := Layout.pc f.pc f.text 0) (pc := E.ret - 4#64) (F := 0) (N := N) (most := most) (more := []) (fs := []) (next := E.ret)
      (rest := [⟨true, b.base s, b.size⟩]) (kept := kept) (free18 := false) (answer := answer) (results := results) (value := value)
      (Went := fun n d => Run E n u d ∧ Recorded plan E (InAreas [⟨true, below s N, N⟩, ⟨true, b.base s, b.size⟩]) n u d ∧ d.regs._PC = E.ret)
      (fun _ h => nomatch h) others sep room (by omega) (by decide) lane (sp.trans (BitVec.sub_zero _).symm) (x, ()) ()
      (fun v enter => permitted out v known enter)
      (fun v enter => ⟨⟨passNow (off := 0) enter given (Or.inr use) now tight (fun _ => by rw [use]; decide) rfl ne
        (pointer.trans (BitVec.add_zero _).symm) (by show 0 + b.size ≤ b.size; omega) (Nat.mod_self _) (Nat.zero_mod _) inside
        (by rw [BitVec.add_zero]; exact now.parts) (valid_free _ free _), trivial⟩, trivial⟩)
      (fun _ => 0)
      (fun v enter j hj => by
        have one : j < 1 := hj
        obtain rfl : j = 0 := by omega
        refine ⟨by show 0 < 1; decide, fun _ => rfl, fun q h => ?_⟩
        have h' : Claim.bytes ((handed b r).base v) b.size q := h
        rw [start v enter] at h'
        exact h')
      (fun v enter a c ha hc lt _ => by
        have one : c < 1 := hc
        omega)
      (fun supplied inside' => by
        simp only [List.append_nil] at supplied inside'
        exact jumpWorks caller good det loaded live ok cert saves cursor snap link low (x, ()) (fun v enter => (supplied v enter).1) inside')
  obtain ⟨V, eq, after, _⟩ := left.written
  have new := Joint.updated enter given.low inside now ne pointer eq after.1
  exact ⟨n, n, d, Nat.le_refl _, run, log, stop, close out v w d known enter seen new others'
    ⟨left.sp, left.result, fun j hj le ne => left.saved j hj le ne (fun h => nomatch h), slots, left.ranges⟩ (left.link.trans (back4 _)) left.flags⟩
end CertiFFI.Card.Entry.CallSafety.Joint
end
