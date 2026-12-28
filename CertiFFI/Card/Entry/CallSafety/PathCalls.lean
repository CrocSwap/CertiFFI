/- SPDX-License-Identifier: Apache-2.0 -/
/- Notes on the statements in this file:
* `callArray` and `callFrame` need `saves : kept' ≤ 30`. Without it `w.g[30] = pc + 4` does not follow from the claim.
* `callArray` says `w.V = out.V`, which is stronger than "equal at untagged addresses", and also `w.fl = none`.
* `seen` also says that `w.V` is `out.V` at tagged addresses. Without it no `Effect` between snapshots follows.
* Also defined here: `Counted`, `Entry.argAt`, `Entry.memoryAt`, `countedOf`, `seenEffect`,
  `callArrayWith`.
-/
module
public import CertiFFI.Card.Entry.CallSafety.ComesBack
public import CertiFFI.Card.Entry.CallSafety.KnownReturn

/-! A call on one path of a certified caller. The callee is known by its public claim only. It can loop and read an
array. The caller goes on after the BL in a new snapshot of its own entry state. -/
open IsaWitness.Release.Export.KitMem (Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.PathCall
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open Versions (Effect Apart SameOn)
open IsaWitness.Release.Export.KitMem (Untagged)
set_option autoImplicit false

/-- What the callee finds at its first instruction: `KnownReturn.Entry`, and also the memory. `pc` is the address
of the BL, `out` the caller's snapshot just before it. -/
structure Entry (E : Env) (target pc : BitVec 64) (s : State) (out : StateSnap) (v : State) : Prop where
  regs : KnownReturn.Entry E target (pc + 4#64) s out v
  snap : atSnap s (Return.link pc out) v

/-- x`bound` of an array of `n` elements from `first` on, as `Claim.Elements.count` has it: the number of elements
or, with `ends`, the address behind the last one. For fixed `ends` this is the plain equation, by `Iff.rfl`. -/
def Counted (size : Nat) (ends : Bool) (first word : BitVec 64) (n : Nat) : Prop :=
  match ends with
  | true => word = first + BitVec.ofNat 64 (size * n)
  | false => word.toNat = n

variable {plan : AccessPlan} {E : Env} {scope : VA → Prop} {base target pc : BitVec 64}
  {t : Listing.Text} {width : Nat → Nat} {i k : Nat} {f : Claim.Code} {reaches : List Claim.Code}
  {s u v d : State} {out : StateSnap} {g : Vector (BitVec 64) 31} {V : Bytes} {b : BitVec 64} {m : Nat}

/-- `Return.enter` gives what `Entry` asks for. -/
theorem Entry.ofEntered (h : Return.Entered plan E scope pc target s out u v) : Entry E target pc s out v := by
  refine ⟨⟨h.cursor, h.snap.1, h.snap.2.2.1, ?_, ?_⟩, h.snap⟩
  · rw [h.snap.2.1]
    exact Return.link_lr _ _
  · intro j hj ne
    rw [h.snap.2.1]
    exact Return.link_arg _ _ ⟨j, hj⟩ ne

/-- An argument of the callee is the caller's register before the BL. -/
theorem Entry.argAt (enter : Entry E target pc s out v) {r : Nat} (ne : r ≠ 30) (bits : Nat) :
    Claim.arg bits v r = Claim.reg bits out.g r := by
  by_cases h : r < 31
  · have same := enter.regs.regs r h ne
    -- GUESS: `simp only` rewrites below the cast `h ▸ word` in `Claim.reg`. The second line is a spare way.
    first
      | (simp only [Claim.arg, Claim.reg, dif_pos h, same]; done)
      | (unfold Claim.arg Claim.reg; rw [dif_pos h, dif_pos h, same])
  · simp only [Claim.arg, Claim.reg, dif_neg h]

/-- The callee reads the bytes of the caller's snapshot. -/
theorem Entry.memoryAt (enter : Entry E target pc s out v) {q : BitVec 64} (plain : Untagged q) :
    Claim.memory v q = out.V q := by
  exact enter.snap.2.2.2.2 q plain

/-- BL, callee, RET. `u` is the state at the BL, reached from the caller's entry `s`. The callee's certificate is
used in the small view `Claim.only`. The BL is counted: `n v + 1`. -/
theorem call (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (loaded : Claim.Loaded plan E (f :: reaches)) (live : 0 < f.text.count)
    (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (back : ∀ c ∈ f :: reaches, c.returnsTo (Layout.pc base t i + 4#64) = true)
    (cursor : At E (Layout.pc base t i) u) (path : Run E k s u) (snap : atSnap s out u)
    {n : State → Nat} {Post : State → State → Prop}
    (claim : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      Claim.Returns plan (Claim.only E (f :: reaches) (Layout.pc base t i + 4#64)) v scope (n v) (Post v)) :
    ∃ v d, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧ Post v d ∧
      Run E (n v + 1) u d ∧ Recorded plan E scope (n v + 1) u d ∧ At E (Layout.pc base t i + 4#64) d := by
  obtain ⟨row, w, resume⟩ :=
    Layout.checkedCall caller (Claim.loaded_mem _ loaded f (List.mem_cons_self ..)) good ok live
  obtain ⟨v, ent⟩ := Return.enter (scope := scope) good det row ⟨path.toSysRun, cursor, snap⟩
  have first : f.pc + f.text.entry = Layout.pc f.pc f.text 0 := by simp [Layout.pc]
  have enter : Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v := by
    rw [← first]
    exact Entry.ofEntered ent
  obtain ⟨d, body, atNext, post, log⟩ :=
    Claim.comesBack good det loaded live back resume enter.regs.cursor enter.regs.link (claim v enter)
  refine ⟨v, d, enter, post, ?_, ?_, atNext⟩
  · rw [Nat.add_comm (n v) 1]
    exact ent.run.append body
  · rw [Nat.add_comm (n v) 1]
    exact ent.log.append log

/-- `call` for a callee whose number of instructions is not named (`Claim.Stops`). `n` does not count the BL. -/
theorem callSome (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (loaded : Claim.Loaded plan E (f :: reaches)) (live : 0 < f.text.count)
    (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (back : ∀ c ∈ f :: reaches, c.returnsTo (Layout.pc base t i + 4#64) = true)
    (cursor : At E (Layout.pc base t i) u) (path : Run E k s u) (snap : atSnap s out u)
    {Post : State → State → Prop}
    (claim : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      Claim.Stops plan (Claim.only E (f :: reaches) (Layout.pc base t i + 4#64)) v scope (Post v)) :
    ∃ v d n, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧ Post v d ∧
      Run E (n + 1) u d ∧ Recorded plan E scope (n + 1) u d ∧ At E (Layout.pc base t i + 4#64) d := by
  obtain ⟨row, w, resume⟩ :=
    Layout.checkedCall caller (Claim.loaded_mem _ loaded f (List.mem_cons_self ..)) good ok live
  obtain ⟨v, ent⟩ := Return.enter (scope := scope) good det row ⟨path.toSysRun, cursor, snap⟩
  have first : f.pc + f.text.entry = Layout.pc f.pc f.text 0 := by simp [Layout.pc]
  have enter : Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v := by
    rw [← first]
    exact Entry.ofEntered ent
  obtain ⟨n, d, body, atNext, post, log⟩ :=
    Claim.comesBackSome good det loaded live back resume enter.regs.cursor enter.regs.link (claim v enter)
  refine ⟨v, d, n, enter, post, ?_, ?_, atNext⟩
  · rw [Nat.add_comm n 1]
    exact ent.run.append body
  · rw [Nat.add_comm n 1]
    exact ent.log.append log

/-- The end of a callee, seen from the caller's entry. `V` are the bytes at the end. A snapshot says nothing about
bytes at tagged addresses, so there `w` takes those of `out`. -/
theorem seen (enter : Entry E target pc s out v) (last : atState v g v.regs.SP_EL0 none V d) :
    ∃ w : StateSnap, atSnap s w d ∧ w.g = g ∧ w.sp = out.sp ∧ w.fl = none ∧
      (∀ q, Untagged q → w.V q = V q) ∧ ∀ q, ¬ Untagged q → w.V q = out.V q := by
  classical
  refine ⟨⟨g, out.sp, none, fun q => if Untagged q then V q else out.V q⟩,
    ⟨enter.snap.1.trans last.1, last.2.1, last.2.2.1.trans enter.regs.sp, trivial, ?_⟩, rfl, rfl, rfl, ?_, ?_⟩
  · intro q plain
    rw [last.2.2.2.2 q plain]
    exact (ite_eq_left plain).symm
  · intro q plain
    exact ite_eq_left plain
  · intro q tagged
    exact ite_eq_right tagged

/-- `seen` for a callee that changes only its stack bytes `[b, b + m)`: the same holds in the caller's snapshots. -/
theorem seenEffect (enter : Entry E target pc s out v) (last : atState v g v.regs.SP_EL0 none V d)
    (effect : Effect (Claim.memory v) V b m) :
    ∃ w : StateSnap, atSnap s w d ∧ w.g = g ∧ w.sp = out.sp ∧ w.fl = none ∧ Effect out.V w.V b m := by
  obtain ⟨w, snap, regs, sp, flags, low, high⟩ := seen enter last
  refine ⟨w, snap, regs, sp, flags, ?_⟩
  intro q far
  by_cases plain : Untagged q
  · exact (low q plain).trans ((effect q far).trans (enter.memoryAt plain))
  · exact high q plain

/-- `Counted` from the caller's own argument: the callee's bound register holds the same word. -/
theorem countedOf {size ptr bound : Nat} {ends : Bool} {xs : List (BitVec (size * 8))}
    (given : Claim.Elements size ptr ends bound s xs) {word : BitVec 64} (same : word = Claim.arg 64 s bound) :
    Counted size ends (Claim.arg 64 s ptr) word xs.length := by
  subst same
  have h := given.count
  cases ends
  · exact h
  · exact h

/-- An array of the caller's entry state is still there for the callee, if only lent stack bytes `[b, b + m)` apart
from it have changed. `pointer` and `count` speak about the caller's registers before the BL. The callee can take the
array in other registers, and the end address in place of the number, or the other way round. -/
theorem elementsAt {size ptr bound ptr' bound' : Nat} {ends ends' : Bool} {xs : List (BitVec (size * 8))}
    (given : Claim.Elements size ptr ends bound s xs)
    (effect : Effect (Claim.memory s) out.V b m) (apart : Apart b m (Claim.arg 64 s ptr) (size * xs.length))
    (ptrReg : ptr' ≠ 30) (boundReg : bound' ≠ 30)
    (pointer : Claim.reg 64 out.g ptr' = Claim.arg 64 s ptr)
    (count : Counted size ends' (Claim.arg 64 s ptr) (Claim.reg 64 out.g bound') xs.length)
    (enter : Entry E target pc s out v) : Claim.Elements size ptr' ends' bound' v xs := by
  have first : Claim.arg 64 v ptr' = Claim.arg 64 s ptr := (enter.argAt ptrReg 64).trans pointer
  have word : Claim.arg 64 v bound' = Claim.reg 64 out.g bound' := enter.argAt boundReg 64
  have same : SameOn (Claim.memory s) out.V (Claim.arg 64 s ptr) (size * xs.length) :=
    Versions.Effect.keep effect apart
  have low := given.low
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [first, word]       -- GUESS: this rewrites inside the `match` of `Elements.count`
    cases ends'
    · exact count
    · exact count
  · rw [first]
    exact low
  · rw [first]
    exact given.aligned
  · intro j hj
    have r := given.read j hj
    have fit : size * j + size ≤ size * xs.length := by
      have h := Nat.mul_le_mul_left size (show j + 1 ≤ xs.length from hj)
      rwa [Nat.mul_add, Nat.mul_one] at h
    rw [first]
    refine ⟨?_, fun a ha => enter.regs.walks.normal (r.normal a ha), r.low⟩
    intro a ha
    have place : Claim.arg 64 s ptr + BitVec.ofNat 64 (size * j) + BitVec.ofNat 64 a =
        Claim.arg 64 s ptr + BitVec.ofNat 64 (size * j + a) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have plain : Untagged (Claim.arg 64 s ptr + BitVec.ofNat 64 (size * j + a)) := by
      refine CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt ?_
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have old := r.bytes a ha
    rw [place] at old ⊢
    exact (enter.memoryAt plain).trans ((same (size * j + a) (by omega)).trans old)

/-- `call` for a callee with the claim `Array`, for any array `xs` that the caller can show at the callee's entry
(for example a part of its own array). `callArray` below is the usual case. -/
theorem callArrayWith {size ptr' bound' bits kept' result' : Nat} {ends' : Bool}
    {steps : State → List (BitVec (size * 8)) → Nat} {value : State → List (BitVec (size * 8)) → BitVec bits}
    {xs : List (BitVec (size * 8))}
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (loaded : Claim.Loaded plan E [f]) (live : 0 < f.text.count)
    (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (back : f.returnsTo (Layout.pc base t i + 4#64) = true)
    (cursor : At E (Layout.pc base t i) u) (path : Run E k s u) (snap : atSnap s out u)
    (cert : Claim.Array size f ptr' ends' bound' bits kept' result' steps value) (saves : kept' ≤ 30)
    (ptrReg : ptr' ≠ 30)
    (args : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      Claim.Elements size ptr' ends' bound' v xs) :
    ∃ v d w, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧
      Run E (steps v xs + 1) u d ∧
      Recorded plan E (Claim.bytes (Claim.reg 64 out.g ptr') (size * xs.length)) (steps v xs + 1) u d ∧
      At E (Layout.pc base t i + 4#64) d ∧ atSnap s w d ∧ w.sp = out.sp ∧ w.fl = none ∧ w.V = out.V ∧
      Claim.reg bits w.g result' = value v xs ∧
      (∀ j (hj : j < 31), kept' ≤ j → j ≠ 30 → w.g[j] = out.g[j]) ∧ w.g[30] = Layout.pc base t i + 4#64 := by
  have backs : ∀ c ∈ [f], c.returnsTo (Layout.pc base t i + 4#64) = true := by
    intro c mem
    cases List.mem_singleton.mp mem
    exact back
  have claim : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      Claim.Returns plan (Claim.only E [f] (Layout.pc base t i + 4#64)) v
        (Claim.bytes (Claim.reg 64 out.g ptr') (size * xs.length)) (steps v xs) fun z =>
          ∃ g, atState v g v.regs.SP_EL0 none (Claim.memory v) z ∧ Claim.Kept kept' v g ∧
            Claim.reg bits g result' = value v xs := by
    intro v enter
    rw [← enter.argAt ptrReg 64]
    -- GUESS: Lean unfolds `Claim.Array` and `Called` by itself here, as FirstStep.lean `fromCert` expects.
    exact cert plan (Claim.only E [f] (Layout.pc base t i + 4#64)) v (Claim.only_loaded loaded)
      (Claim.only_safe good backs) (Claim.only_det det) (Claim.only_at live enter.regs.cursor) xs (args v enter)
  obtain ⟨v, d, enter, ⟨g, last, saved, res⟩, body, log, atNext⟩ :=
    call (n := fun v => steps v xs)
      (Post := fun v z => ∃ g, atState v g v.regs.SP_EL0 none (Claim.memory v) z ∧ Claim.Kept kept' v g ∧
        Claim.reg bits g result' = value v xs)
      caller good det loaded live ok backs cursor path snap claim
  refine ⟨v, d, ⟨g, out.sp, none, out.V⟩, enter, body, log, atNext,
    ⟨enter.snap.1.trans last.1, last.2.1, last.2.2.1.trans enter.regs.sp, trivial, ?_⟩,
    rfl, rfl, rfl, res, ?_, ?_⟩
  · intro q plain
    exact (last.2.2.2.2 q plain).trans (enter.memoryAt plain)
  · intro j hj le ne
    exact (saved j hj le).trans (enter.regs.regs j hj ne)
  · exact (saved 30 (by decide) saves).trans enter.regs.link

/-- `call` for a callee with the claim `Array` on the caller's own array: result, kept registers, unchanged memory,
in the caller's snapshot. `[b, b + m)` are the stack bytes that the caller has written so far. Without a frame use
`m = 0`. The record speaks of the array only: `Recorded.widen` takes it to the caller's scope. -/
theorem callArray {size ptr bound ptr' bound' bits kept' result' : Nat} {ends ends' : Bool}
    {steps : State → List (BitVec (size * 8)) → Nat} {value : State → List (BitVec (size * 8)) → BitVec bits}
    {xs : List (BitVec (size * 8))}
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (loaded : Claim.Loaded plan E [f]) (live : 0 < f.text.count)
    (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (back : f.returnsTo (Layout.pc base t i + 4#64) = true)
    (cursor : At E (Layout.pc base t i) u) (path : Run E k s u) (snap : atSnap s out u)
    (cert : Claim.Array size f ptr' ends' bound' bits kept' result' steps value) (saves : kept' ≤ 30)
    (given : Claim.Elements size ptr ends bound s xs)
    (effect : Effect (Claim.memory s) out.V b m) (apart : Apart b m (Claim.arg 64 s ptr) (size * xs.length))
    (ptrReg : ptr' ≠ 30) (boundReg : bound' ≠ 30)
    (pointer : Claim.reg 64 out.g ptr' = Claim.arg 64 s ptr)
    (count : Counted size ends' (Claim.arg 64 s ptr) (Claim.reg 64 out.g bound') xs.length) :
    ∃ v d w, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧
      Run E (steps v xs + 1) u d ∧
      Recorded plan E (Claim.bytes (Claim.arg 64 s ptr) (size * xs.length)) (steps v xs + 1) u d ∧
      At E (Layout.pc base t i + 4#64) d ∧ atSnap s w d ∧ w.sp = out.sp ∧ w.fl = none ∧ w.V = out.V ∧
      Claim.reg bits w.g result' = value v xs ∧
      (∀ j (hj : j < 31), kept' ≤ j → j ≠ 30 → w.g[j] = out.g[j]) ∧ w.g[30] = Layout.pc base t i + 4#64 := by
  rw [← pointer]
  exact callArrayWith caller good det loaded live ok back cursor path snap cert saves ptrReg
    fun _ enter => elementsAt given effect apart ptrReg boundReg pointer count enter

/-- `call` for a callee with a stack frame that can call others (`Claim.Calls`). `frame` bytes below the caller's
stack pointer at the BL are lent. `KnownReturn.calleeEntry` gives `room`, `ByteBudget.slice` and
`KnownReturn.calleeBottom` give `budget`, `KnownReturn.outside` joins the last effect with the caller's own. -/
theorem callFrame {bits kept' result' frame : Nat} {steps : State → Nat} {value : State → BitVec bits}
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (loaded : Claim.Loaded plan E (f :: reaches)) (live : 0 < f.text.count)
    (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (back : ∀ c ∈ f :: reaches, c.returnsTo (Layout.pc base t i + 4#64) = true)
    (cursor : At E (Layout.pc base t i) u) (path : Run E k s u) (snap : atSnap s out u)
    (cert : Claim.Calls bits f reaches kept' result' frame steps value) (saves : kept' ≤ 30)
    (budget : ByteBudget E s (out.sp - BitVec.ofNat 64 frame) frame)
    (room : frame ≤ out.sp.toNat ∧ out.sp.toNat ≤ 2^55 ∧ out.sp.toNat % 16 = 0) :
    ∃ v d w, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧
      Run E (steps v + 1) u d ∧
      Recorded plan E (IsaWitness.Release.Export.KitMem.InFootX (out.sp - BitVec.ofNat 64 frame) frame) (steps v + 1) u d ∧
      At E (Layout.pc base t i + 4#64) d ∧ atSnap s w d ∧ w.sp = out.sp ∧ w.fl = none ∧
      Effect out.V w.V (out.sp - BitVec.ofNat 64 frame) frame ∧ Claim.reg bits w.g result' = value v ∧
      (∀ j (hj : j < 31), kept' ≤ j → j ≠ 30 → w.g[j] = out.g[j]) ∧ w.g[30] = Layout.pc base t i + 4#64 := by
  have claim : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      Claim.Returns plan (Claim.only E (f :: reaches) (Layout.pc base t i + 4#64)) v
        (IsaWitness.Release.Export.KitMem.InFootX (out.sp - BitVec.ofNat 64 frame) frame) (steps v) fun z =>
          ∃ g V, atState v g v.regs.SP_EL0 none V z ∧ Claim.Kept kept' v g ∧
            Effect (Claim.memory v) V (out.sp - BitVec.ofNat 64 frame) frame ∧
            Claim.reg bits g result' = value v := by
    intro v enter
    have lent := Claim.only_budget (fs := f :: reaches) (next := Layout.pc base t i + 4#64)
      (budget.carry enter.regs.walks)
    have space := room
    rw [← enter.regs.sp] at lent space ⊢
    -- GUESS: as in `callArrayWith`, and the `let bottom` of `Claim.Calls` goes away by itself.
    exact cert plan (Claim.only E (f :: reaches) (Layout.pc base t i + 4#64)) v (Claim.only_loaded loaded)
      (Claim.only_safe good back) (Claim.only_det det) (Claim.only_at live enter.regs.cursor) lent space
  obtain ⟨v, d, enter, ⟨g, V, last, saved, effect, res⟩, body, log, atNext⟩ :=
    call (n := steps)
      (Post := fun v z => ∃ g V, atState v g v.regs.SP_EL0 none V z ∧ Claim.Kept kept' v g ∧
        Effect (Claim.memory v) V (out.sp - BitVec.ofNat 64 frame) frame ∧ Claim.reg bits g result' = value v)
      caller good det loaded live ok back cursor path snap claim
  obtain ⟨w, after, regs, sp, flags, bytes⟩ := seenEffect enter last effect
  subst regs
  refine ⟨v, d, w, enter, body, log, atNext, after, sp, flags, bytes, res, ?_, ?_⟩
  · intro j hj le ne
    exact (saved j hj le).trans (enter.regs.regs j hj ne)
  · exact (saved 30 (by decide) saves).trans enter.regs.link

end CertiFFI.Card.Entry.CallSafety.PathCall
end
