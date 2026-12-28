/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.MemoryValues
public import CertiFFI.Card.Entry.CallSafety.FrameSlots
public import CertiFFI.Card.Entry.CallSafety.JointCallBlocks
public import CertiFFI.Card.Entry.CallSafety.SavePair

/-! A function that calls another one, in the words of MemoryValues.lean. Three things are new beside `Now`: what the function has saved on its own
stack (`Saves`), which registers it still has to give back (`KeptBut`), and the call itself (`Now.call`): the structs that the callee writes hold what its
theorem says, everything else holds what it held. These are rules for proofs of `Works`; the claim is `Works`. -/
@[expose] public noncomputable section
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt (SpanAt)
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Release.Export.KitMem (Untagged)
set_option autoImplicit false
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
open PathCall
variable {E : Env} {s v : State} {V U : Bytes} {T : List Area} {N : Nat} {os : List Obj}

/-! ## 1. The function's own stack -/
/-- The places in the lent stack bytes that the function has written, newest first: the distance from the lowest byte, and the 8 bytes there. -/
abbrev Slots := List (Nat × BitVec 64)
def Saves (s : State) (N : Nat) (fr : Slots) (V : Bytes) : Prop :=
  ∀ p ∈ fr, p.1 + 8 ≤ N ∧ Saved.Spill V (below s N + BitVec.ofNat 64 p.1) 8 p.2
/-- Registers 18 to 30 are as at the call, but for those in `ds`. -/
def KeptBut (ds : List Nat) (s : State) (g : Vector (BitVec 64) 31) : Prop := ∀ j (hj : j < 31), 18 ≤ j → j ∉ ds → g[j] = s.regs.gpr[j]

variable {fr : Slots}
theorem Saves.none (s : State) (N : Nat) (V : Bytes) : Saves s N [] V := fun _ h => nomatch h
theorem Saves.carry (h : Saves s N fr V) (same : Versions.SameOn V U (below s N) N) : Saves s N fr U := fun p hp =>
  ⟨(h p hp).1, (h p hp).2.carry fun i hi => by
    have := (h p hp).1
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same _ (by omega)⟩
/-- Some of the places, in any order: number `is[0]`, `is[1]` and so on of the list. -/
theorem Saves.pick (h : Saves s N fr V) (is : List Nat) {fr' : Slots} (e : is.filterMap (fun i => fr[i]?) = fr') : Saves s N fr' V := by
  subst e
  intro p hp
  obtain ⟨i, _, there⟩ := List.mem_filterMap.mp hp
  exact h p (List.mem_of_getElem? there)
/-- A store into one of the function's structs or arrays leaves its stack alone. -/
theorem Now.apartStack (now : Now s T (stackObj s N :: os) V) (room : StackGiven N E s) (saves : Saves s N fr V) {i : Nat} {o : Obj}
    (there : (stackObj s N :: os)[i + 1]? = some o) (written : o.area.written = true) {off n : Nat} (fit : off + n ≤ o.area.size)
    {p : BitVec 64} (at_ : p = o.area.start + BitVec.ofNat 64 off) (eff : Versions.Effect V U p n) : Saves s N fr U := by
  subst at_
  refine saves.carry ?_
  by_cases z : n = 0
  · subst z; exact eff.keep fun _ _ => Nat.zero_le _
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp (show os[i]? = some o by simpa using there)
  have areas := now.areas
  subst areas
  have low := (now.low _ (List.mem_map_of_mem (List.mem_cons_of_mem _ (e ▸ List.getElem_mem hi)))).resolve_left (by omega)
  have a := room.room
  have b := room.low
  have h := now.apart.store (i := i + 1) (j := 0) (by simpa using hi) (by simp) (Nat.succ_ne_zero i) (by simpa [e] using written)
    (fun _ => ⟨nofun, nofun⟩) (by simpa [e] using low)
    (by show (below s N).toNat + N ≤ 2^55; rw [below, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega) (off := off) (n := n) (by simpa [e] using fit)
  have same : (stackObj s N :: os)[i + 1]'(by simpa using hi) = o := by simpa using e
  simp only [List.getElem_map] at h
  rw [same] at h
  exact eff.keep h

theorem stack_low (room : StackGiven N E s) : (below s N).toNat + N ≤ 2^55 := by
  have a := room.room
  have b := room.low
  rw [below, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
theorem stack_ok (room : StackGiven N E s) {sp : BitVec 64} {k : Nat} (h : sp = below s N + BitVec.ofNat 64 k) (fit : k ≤ N) (lane : k % 16 = 0) :
    stackOK sp 31 :=
  FrameSlots.aligned room.bytes (k / 16) (by omega) (by rw [h]; congr 2; omega)

/-- `stp x, y, [sp, #-k]!` changes the memory and the stack pointer. -/
theorem saved_regs (a : StateSnap) (x : IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.Fields) (b : BitVec 64) : (ByteAccess.savePair a x b).g = a.g := rfl
theorem saved_sp (a : StateSnap) (x : IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.Fields) (b : BitVec 64) : (ByteAccess.savePair a x b).sp = b := rfl

private theorem byte_in {M w o : Nat} (z : BitVec M) (x : BitVec w) (e : z.extractLsb' (8 * o) w = x) (j : Nat) (h : 8 * j + 8 ≤ w) :
    z.extractLsb' (8 * (o + j)) 8 = x.extractLsb' (8 * j) 8 := by
  subst e
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_extractLsb', show 8 * j + k < w by omega, decide_true, Bool.true_and, Nat.mul_add, Nat.add_assoc]

private theorem in_stack (now : Now s T (stackObj s N :: os) V) {p : BitVec 64} {n al : Nat} (h : SpanAt (IsaWitness.Release.Export.KitMem.InFootX (below s N) N) p n al) :
    SpanAt (InAreas T) p n al :=
  ⟨h.low, h.aligned, fun i hi => ⟨_, now.mem List.mem_cons_self, h.covers i hi⟩⟩
private theorem small (room : StackGiven N E s) : N ≤ 2^55 := by have := room.room; have := room.low; omega

/-- `str x, [sp, #k]` into a new place of the stack. -/
theorem Now.push (now : Now s T (stackObj s N :: os) V) (room : StackGiven N E s) (saves : Saves s N fr V) {p : BitVec 64} {k : Nat}
    (at_ : p = below s N + BitVec.ofNat 64 k) (fit : k + 8 ≤ N) (lane : k % 8 = 0)
    (free : (fr.all fun q => decide (q.1 + 8 ≤ k ∨ k + 8 ≤ q.1)) = true) {d x : BitVec (8 * 8)} (data : d = x) :
    SpanAt (InAreas T) p 8 8 ∧ WriteNormalOK E s p 8 ∧ Now s T (stackObj s N :: os) (patch V p 8 fun j => d.extractLsb' (8 * j) 8) ∧
      Saves s N ((k, x) :: fr) (patch V p 8 fun j => d.extractLsb' (8 * j) 8) := by
  subst data
  obtain ⟨span, write⟩ := FrameSlots.grantAt room.bytes k 8 8 fit lane (by decide) at_
  have n := small room
  refine ⟨in_stack now span, write, ?_, ?_⟩
  · subst at_
    exact now.store (i := 0) (o := stackObj s N) (o' := stackObj s N) rfl rfl rfl fit (Versions.Effect.ofWord V _ 8 d) trivial
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨fit, by subst at_; exact Saved.Spill.store V _ 8 d (by decide)⟩
    · have f := of_decide_eq_true (List.all_eq_true.mp free q hq)
      have g := (saves q hq).1
      exact ⟨g, FrameSlots.carry (saves q hq).2 f ⟨by omega, by omega⟩ at_ _⟩
/-- `stp x, y, [sp, #k]` into new places of the stack. -/
theorem Now.pushTwo (now : Now s T (stackObj s N :: os) V) (room : StackGiven N E s) (saves : Saves s N fr V) {p : BitVec 64} {k k' al : Nat}
    (at_ : p = below s N + BitVec.ofNat 64 k) (next : k' = k + 8) (fit : k + 16 ≤ N) (lane : k % al = 0) (unit : 16 % al = 0)
    (free : (fr.all fun q => decide (q.1 + 8 ≤ k ∨ k + 16 ≤ q.1)) = true) {d : BitVec (16 * 8)} {x y : BitVec 64} (data : d = IsaWitness.Release.Export.SvebM1b.pair16 x y) :
    SpanAt (InAreas T) p 16 al ∧ WriteNormalOK E s p 16 ∧ Now s T (stackObj s N :: os) (patch V p 16 fun j => d.extractLsb' (8 * j) 8) ∧
      Saves s N ((k, x) :: (k', y) :: fr) (patch V p 16 fun j => d.extractLsb' (8 * j) 8) := by
  subst data next
  obtain ⟨span, write⟩ := FrameSlots.grantAt room.bytes k 16 al fit lane unit at_
  have n := small room
  have all := Saved.Spill.store V p 16 (IsaWitness.Release.Export.SvebM1b.pair16 x y) (by decide)
  refine ⟨in_stack now span, write, ?_, ?_⟩
  · subst at_
    exact now.store (i := 0) (o := stackObj s N) (o' := stackObj s N) rfl rfl rfl fit (Versions.Effect.ofWord V _ 16 _) trivial
  · subst at_
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · refine ⟨by show k + 8 ≤ N; omega, fun i hi => (all i (by omega)).trans (congrArg some ?_)⟩
      have := byte_in (o := 0) _ x (WriteGen.two_x_lo x y) i (by omega)
      rwa [Nat.zero_add] at this
    rcases List.mem_cons.mp hq with rfl | hq
    · refine ⟨by show k + 8 + 8 ≤ N; omega, fun i hi => ?_⟩
      have h := all (8 + i) (by omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h
      show patch V _ 16 _ (below s N + BitVec.ofNat 64 (k + 8) + BitVec.ofNat 64 i) = _
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      exact h.trans (congrArg some (byte_in (o := 8) _ y (WriteGen.two_x_hi x y) i (by omega)))
    · have f := of_decide_eq_true (List.all_eq_true.mp free q hq)
      have g := (saves q hq).1
      exact ⟨g, FrameSlots.carry (saves q hq).2 f ⟨by omega, by omega⟩ rfl _⟩
/-- `ldr x, [sp, #k]`: place number `i` of those written. -/
theorem Now.pop (now : Now s T (stackObj s N :: os) V) (room : StackGiven N E s) (saves : Saves s N fr V) {p : BitVec 64} {k : Nat}
    (at_ : p = below s N + BitVec.ofNat 64 k) (lane : k % 8 = 0) (i : Nat) {x : BitVec 64} (there : fr[i]? = some (k, x)) :
    SpanAt (InAreas T) p 8 8 ∧ ReadOK s V p 8 x := by
  have h := saves _ (List.mem_of_getElem? there)
  exact ⟨in_stack now (FrameSlots.grantAt room.bytes k 8 8 h.1 lane (by decide) at_).1, FrameSlots.readWord room.bytes h.1 at_ h.2⟩
/-- `ldp x, y, [sp, #k]`: places number `i` and `j`. -/
theorem Now.popTwo (now : Now s T (stackObj s N :: os) V) (room : StackGiven N E s) (saves : Saves s N fr V) {p : BitVec 64} {k k' al : Nat}
    (at_ : p = below s N + BitVec.ofNat 64 k) (next : k' = k + 8) (lane : k % al = 0) (unit : 16 % al = 0) (i j : Nat) {x y : BitVec 64}
    (lo : fr[i]? = some (k, x)) (hi : fr[j]? = some (k', y)) :
    SpanAt (InAreas T) p 16 al ∧ ReadOK s V p 16 (IsaWitness.Release.Export.SvebM1b.pair16 x y) := by
  subst next
  have a := saves _ (List.mem_of_getElem? lo)
  have b := saves _ (List.mem_of_getElem? hi)
  have fit : k + 16 ≤ N := b.1
  exact ⟨in_stack now (FrameSlots.grantAt room.bytes k 16 al fit lane unit at_).1, FrameSlots.readPair room.bytes fit at_ a.2 b.2⟩

/-! ## 2. What the callee gets -/
/-- The callee's struct `b` with the contents `x` is the caller's object `o`: the callee gets what it asks for, and touches nothing beside `o`. -/
structure Hand (E' : Env) (v : State) (b : Block) (x : OrNull b.null (Contents b.parts)) (o : Obj) : Prop where
  given : match OrNull.option b.null x with | some y => BlockGiven b E' v y | none => b.place.absent v
  within : Within ⟨b.use.writes, b.base v, if (OrNull.option b.null x).isSome then b.size else 0⟩ o.area

variable {target pc : BitVec 64} {out w : StateSnap} {fs : List Code} {next : BitVec 64} {b : Block} {inside : Inside b.size b.parts} {use : Use} {r : Nat}
/-- An address that the callee gets in a register. -/
theorem handed_at (enter : Entry E target pc s out v) (small : r < 31) (ne : r ≠ 30) {p : BitVec 64} (reg_ : out.g[r] = p) :
    (Place.reg r).address v = p := by
  refine (enter.argAt ne 64).trans (Eq.trans ?_ reg_)
  simp [Claim.reg, small]
private theorem hand (enter : Entry E target pc s out v) {y0 y : Contents b.parts} (g : BlockGiven b E s y0) (now : BlockHolds s b out.V y)
    (reads : b.use = .read ∨ b.use = .update) (tight : b.loose = false) (may : use ≠ .read → b.use ≠ .read) (free : ∀ p ∈ b.parts, p.valid = [])
    (inside : Inside b.size b.parts) (small : r < 31) (ne : r ≠ 30) (reg_ : out.g[r] = b.base s) (null : Bool) :
    BlockGiven ⟨.reg r, b.size, b.align, b.parts, use, null, false⟩ (only E fs next) v y ∧
      Within ⟨use.writes, (Place.reg r).address v, b.size⟩ ⟨b.use.writes, b.base s, b.size⟩ := by
  constructor
  · refine passNow (c := ⟨.reg r, b.size, b.align, b.parts, use, null, false⟩) (off := 0) (r := r) enter g reads now tight may rfl ne ?_ (by simp)
      (Nat.mod_self _) (Nat.zero_mod _) inside ?_ (valid_free _ free _)
    · rw [BitVec.add_zero, ← reg_]; simp [Claim.reg, small]
    · rw [BitVec.add_zero]; exact now.parts
  · refine ⟨fun wr => ?_, fun q h => ?_⟩
    · have a : use ≠ .read := fun e => absurd (show use.writes = true from wr) (by rw [e]; decide)
      have b' := may a
      show b.use.writes = true
      cases h : b.use <;> first | rfl | exact absurd h b'
    · rwa [handed_at enter small ne reg_] at h
/-- A struct of the caller for a callee that takes no NULL. -/
theorem Hand.block (enter : Entry E target pc s out v) {y0 y : Contents b.parts} (g : BlockGiven b E s y0) (now : BlockHolds s b out.V y)
    (reads : b.use = .read ∨ b.use = .update) (tight : b.loose = false) (may : use ≠ .read → b.use ≠ .read) (free : ∀ p ∈ b.parts, p.valid = [])
    (small : r < 31) (ne : r ≠ 30) (reg_ : out.g[r] = b.base s) :
    Hand (only E fs next) v ⟨.reg r, b.size, b.align, b.parts, use, false, false⟩ y (blockObj s b inside y) :=
  have h := hand (use := use) (fs := fs) (next := next) enter g now reads tight may free inside small ne reg_ false
  ⟨h.1, h.2⟩
/-- The same for a callee that would also take NULL. -/
theorem Hand.some (enter : Entry E target pc s out v) {y0 y : Contents b.parts} (g : BlockGiven b E s y0) (now : BlockHolds s b out.V y)
    (reads : b.use = .read ∨ b.use = .update) (tight : b.loose = false) (may : use ≠ .read → b.use ≠ .read) (free : ∀ p ∈ b.parts, p.valid = [])
    (small : r < 31) (ne : r ≠ 30) (reg_ : out.g[r] = b.base s) :
    Hand (only E fs next) v ⟨.reg r, b.size, b.align, b.parts, use, true, false⟩ (Option.some y) (blockObj s b inside y) :=
  have h := hand (use := use) (fs := fs) (next := next) enter g now reads tight may free inside small ne reg_ true
  ⟨h.1, h.2⟩
/-- A pointer of the caller that may be NULL, for a callee that takes NULL. -/
theorem Hand.maybe (enter : Entry E target pc s out v) {y : Option (Contents b.parts)} (g : ∀ z, y = Option.some z → ∃ y0, BlockGiven b E s y0)
    (null : y = Option.none → b.base s = 0) (now : (maybeObj s b inside y).holds out.V)
    (reads : b.use = .read ∨ b.use = .update) (tight : b.loose = false) (may : use ≠ .read → b.use ≠ .read) (free : ∀ p ∈ b.parts, p.valid = [])
    (small : r < 31) (ne : r ≠ 30) (reg_ : out.g[r] = b.base s) :
    Hand (only E fs next) v ⟨.reg r, b.size, b.align, b.parts, use, true, false⟩ y (maybeObj s b inside y) := by
  cases y with
  | some y =>
    obtain ⟨y0, g⟩ := g y rfl
    exact Hand.some (inside := inside) enter g now reads tight may free small ne reg_
  | none =>
    refine ⟨(handed_at enter small ne reg_).trans (null rfl), fun wr => ?_, fun q h => ?_⟩
    · have a : use ≠ .read := fun e => absurd (show use.writes = true from wr) (by rw [e]; decide)
      have b' := may a
      show b.use.writes = true
      cases h : b.use <;> first | rfl | exact absurd h b'
    · obtain ⟨i, hi, _⟩ := h
      exact absurd hi (Nat.not_lt_zero _)

/-- Every struct of the callee is an object of the caller: struct number j is object number `ms[j]`. -/
def Passed (E' : Env) (v : State) (os : List Obj) : (bs : List Block) → Ins bs → List Nat → Prop
  | [], _, ms => ms = []
  | b :: bs, x, m :: ms => (∃ o, os[m]? = some o ∧ Hand E' v b x.1 o) ∧ Passed E' v os bs x.2 ms
  | _ :: _, _, [] => False

theorem Passed.all {E' : Env} : {bs : List Block} → {x : Ins bs} → {ms : List Nat} → Passed E' v os bs x ms → All E' v bs x
  | [], _, _, _ => trivial
  | _ :: _, _, _ :: _, h => ⟨h.1.choose_spec.2.given, h.2.all⟩
  | _ :: _, _, [], h => h.elim
theorem Passed.length {E' : Env} : {bs : List Block} → {x : Ins bs} → {ms : List Nat} → Passed E' v os bs x ms → (areas v bs x).length = ms.length
  | [], _, _, h => by cases h; rfl
  | _ :: _, _, _ :: _, h => congrArg (· + 1) h.2.length
  | _ :: _, _, [], h => h.elim
theorem Passed.owned {E' : Env} : {bs : List Block} → {x : Ins bs} → {ms : List Nat} → Passed E' v os bs x ms →
    ∀ j (hj : j < (areas v bs x).length), ∃ ho : ms.getD j 0 < (os.map Obj.area).length, Within (areas v bs x)[j] (os.map Obj.area)[ms.getD j 0]
  | [], _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _ :: _, _, m :: _, h, 0, _ => by
    obtain ⟨⟨o, there, hand⟩, _⟩ := h
    obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp there
    refine ⟨by simpa using hi, ?_⟩
    have same : (os.map Obj.area)[m]'(by simpa using hi) = o.area := by simp [e]
    have w := hand.within
    rw [← same] at w
    exact w
  | _ :: _, _, _ :: _, h, j + 1, hj => h.2.owned j (Nat.lt_of_succ_lt_succ hj)
  | _ :: _, _, [], h, _, _ => h.elim

theorem areas_written : {bs : List Block} → {x : Ins bs} → {ms : List Nat} → {j : Nat} → (hj : j < (areas v bs x).length) → j < ms.length →
    ∃ b : Block, (b, ms.getD j 0) ∈ bs.zip ms ∧ (areas v bs x)[j].written = b.use.writes
  | [], _, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | _ :: _, _, [], _, _, h => absurd h (Nat.not_lt_zero _)
  | b :: _, _, _ :: _, 0, _, _ => ⟨b, List.mem_cons_self, rfl⟩
  | _ :: _, _, _ :: _, _ + 1, hj, h =>
    let ⟨b, mem, e⟩ := areas_written (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ h)
    ⟨b, List.mem_cons_of_mem _ mem, e⟩

/-! ## 3. The call -/
variable {plan : AccessPlan} {base : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i k K most kept : Nat} {f : Code} {reaches : List Code} {u : State}
  {blocks : List Block} {inputs : List RegBits} {free18 : Bool} {answer : Answer} {results : List RegBits}
  {allowed : State → Ins blocks → Rows [] → Prop} {stack : State → Ins blocks → Rows [] → Nat}
  {value : State → Ins blocks → Rows [] → answer.Value × Outs blocks × Results []}

/-- What stands after BL, callee, RET. `ms` are the objects that the callee got. The function goes on in the state `d`, with the registers and the memory of `w`:
its saved registers are still on the stack, and an object that the callee did not write holds what it held. For the others `left.written` says what they
hold; `whole` then puts all of them together again. -/
structure Returned (plan : AccessPlan) (E : Env) (s : State) (T : List Area) (N : Nat) (fr : Slots) (os : List Obj) (ms : List Nat) (blocks : List Block)
    (xs : Ins blocks) (out : StateSnap) (d v : State) (w : StateSnap) : Prop where
  reach : ∃ k, Run E k s d
  slots : Saves s N fr w.V
  same : ∀ m o, os[m]? = some o → ((blocks.zip ms).all fun p => p.2 != m || !p.1.use.writes) = true → o.holds w.V
  whole : ∀ os' : List Obj, os'.map Obj.area = os.map Obj.area → (∀ o ∈ os', o.holds w.V) → Now s T (stackObj s N :: os') w.V

theorem Now.call (now : Now s T (stackObj s N :: os) out.V) (room : StackGiven N E s) (slots : Saves s N fr out.V)
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (loaded : Loaded plan E (f :: reaches)) (live : 0 < f.text.count)
    (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (back : ∀ c ∈ f :: reaches, c.returnsTo (Layout.pc base t i + 4#64) = true)
    (cert : Works f reaches blocks [] inputs [] free18 kept answer results allowed stack none value) (saves : kept ≤ 30)
    (cursor : At E (Layout.pc base t i) u) (path : ∃ k, Run E k s u) (snap : atSnap s out u)
    (sp : out.sp = below s N + BitVec.ofNat 64 K) (high : (fr.all fun q => decide (K ≤ q.1)) = true)
    (sizes : most ≤ K ∧ K ≤ N ∧ K % 16 = 0 ∧ N % 16 = 0) (xs : Ins blocks)
    (numbers : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v → (∀ w ∈ inputs, w.ok v.regs.gpr) ∧
      allowed v xs () ∧ stack v xs () ≤ most ∧ stack v xs () % 16 = 0)
    (ms : List Nat) (once : ms.Nodup)
    (given : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      Passed (only E (f :: reaches) (Layout.pc base t i + 4#64)) v os blocks xs ms) :
    ∃ v d w n, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧
      Run E n u d ∧ Recorded plan E (InAreas T) n u d ∧ At E (Layout.pc base t i + 4#64) d ∧ atSnap s w d ∧
      Left blocks [] answer results free18 kept (stack v xs ()) (Layout.pc base t i + 4#64) v out w xs () (value v xs ()) ∧
      Returned plan E s T N fr os ms blocks xs out d v w := by
  obtain ⟨k, path⟩ := path
  have areas_ := now.areas
  subst areas_
  have h1 := room.room
  have h2 := room.low
  have spF : out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 (N - K) := by
    rw [sp, below]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have only_blocks (v : State) : calleeData blocks [] v xs () = Memory.areas v blocks xs := List.append_nil _
  obtain ⟨v, d, w, n, enter, run, log, next, whole, seen, left, others, frame_, rest⟩ :=
    callBlocks (N := N) (F := N - K) (most := most) (rest := os.map Obj.area) (arrays := []) caller good det loaded live ok back cert saves cursor path snap
      now.rest now.apart room (by omega) (by omega) sizes.2.2.2 spF xs () numbers (fun v enter => ⟨(given v enter).all, trivial⟩)
      (fun j => ms.getD j 0) (fun v enter j hj => by
        simp only [only_blocks v] at hj ⊢
        exact (given v enter).owned j hj)
      (fun v enter a b ha hb lt same => by
        simp only [only_blocks v] at ha hb
        rw [(given v enter).length] at ha hb
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.getD_some] at same
        exact absurd ((List.Nodup.getElem_inj once).mp same) (Nat.ne_of_lt lt))
  refine ⟨v, d, w, n, enter, run, log, next, seen, left, ⟨_, whole⟩, fun p hp => ?_, fun m o there quiet => ?_, fun os' same holds => ?_⟩
  · obtain ⟨fit, slot⟩ := slots p hp
    have far := of_decide_eq_true (List.all_eq_true.mp high p hp)
    have place : below s N + BitVec.ofNat 64 p.1 = (Joint.frame (N - K) []).base s + BitVec.ofNat 64 (p.1 - K) := by
      show s.regs.SP_EL0 - BitVec.ofNat 64 N + _ = s.regs.SP_EL0 - BitVec.ofNat 64 (N - K) + _
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    rw [place] at slot ⊢
    refine ⟨fit, ?_⟩
    have old : BlockHolds s (Joint.frame (N - K) [⟨p.1 - K, 8, 1, []⟩]) out.V ((#v[p.2], ()) : Contents [⟨p.1 - K, 8, 1, []⟩]) :=
      ⟨⟨fun i hi => by obtain rfl : i = 0 := by simpa using hi
                       exact slot, trivial⟩, fun no => nomatch no⟩
    have new := frame_ [⟨p.1 - K, 8, 1, []⟩] _ (fun q hq => by cases List.mem_singleton.mp hq; show p.1 - K + 8 * 1 ≤ N - K; omega) old
    exact new.parts.1 0 Nat.one_pos
  · obtain ⟨hm, e⟩ := List.getElem?_eq_some_iff.mp there
    subst e
    refine (os[m]).carry (V := out.V) (fun j hj => ?_) (now.holds _ (List.mem_cons_of_mem _ (List.getElem_mem hm)))
    refine rest m (by simpa using hm) _ ⟨j, by simpa using hj, by simp⟩ fun j' hj' own written => ?_
    simp only [only_blocks v] at hj' written
    obtain ⟨b, mem, e⟩ := areas_written (ms := ms) hj' (by rw [← (given v enter).length]; exact hj')
    have h := List.all_eq_true.mp quiet _ mem
    rw [e] at written
    simp only [own, written, bne_self_eq_false, Bool.not_true, Bool.or_self] at h
    exact absurd h (by decide)
  · refine ⟨by simp [same], now.apart, now.low, fun o ho => ?_, others⟩
    rcases List.mem_cons.mp ho with rfl | ho
    · trivial
    · exact holds o ho

/-! ## 4. The result, a number that was handed on, and a struct that the callee has written -/
theorem back_64 {g : Vector (BitVec 64) 31} {r : Nat} (small : r < 31) {x : BitVec 64} (h : slice g r 64 0 = x) : g[r] = x := by
  rw [slice_reg _ _ _ (.inl rfl)] at h
  simpa [reg, small] using h
theorem back_low {g : Vector (BitVec 64) 31} {r n : Nat} (small : r < 31) {x : BitVec n} (h : slice g r n 0 = x)
    (size : n = 64 ∨ n = 32 ∨ n = 16 ∨ n = 8 := by decide) : BitVec.setWidth n g[r] = x := by
  rw [slice_reg _ _ _ size, reg_low g r small (by omega)] at h
  exact (BitVec.setWidth_eq_extractLsb' (by omega)).trans h
theorem handed_low (enter : Entry E target pc s out v) (small : r < 31) (ne : r ≠ 30) {n : Nat} (size : n ≤ 64) {x : BitVec 64} (reg_ : out.g[r] = x) :
    arg n v r = BitVec.setWidth n x := by
  refine (enter.argAt ne n).trans ?_
  rw [reg_low _ r small size, reg_, BitVec.setWidth_eq_extractLsb' size]
theorem written_block (enter : Entry E target pc s out v) {y z : Contents b.parts} (now : BlockHolds s b out.V z)
    (after : WrittenBlock v ⟨.reg r, b.size, b.align, b.parts, use, false, false⟩ V y) (eq : ∀ q, Untagged q → w.V q = V q)
    (low : (b.base s).toNat + b.size ≤ 2^55) (small : r < 31) (ne : r ≠ 30) (reg_ : out.g[r] = b.base s) : (blockObj s b inside y).holds w.V :=
  updated enter now after eq (handed_at enter small ne reg_) low inside
theorem written_maybe (enter : Entry E target pc s out v) {y z : Option (Contents b.parts)} (now : (maybeObj s b inside z).holds out.V)
    (after : MaybeAfter v V ⟨.reg r, b.size, b.align, b.parts, .update, true, false⟩ z y) (eq : ∀ q, Untagged q → w.V q = V q)
    (low : ∀ x, z = Option.some x → (b.base s).toNat + b.size ≤ 2^55) (small : r < 31) (ne : r ≠ 30) (reg_ : out.g[r] = b.base s) :
    (maybeObj s b inside y).holds w.V ∧ (maybeObj s b inside y).area = (maybeObj s b inside z).area := by
  cases z with
  | none => cases (show y = Option.none from after); exact ⟨trivial, rfl⟩
  | some z =>
    cases y with
    | none => rcases (show Use.update = .read ∨ Use.update = .scratch from after) with h | h <;> exact absurd h (by decide)
    | some y => exact ⟨updated (null := true) enter now after eq (handed_at enter small ne reg_) (low z rfl) inside, rfl⟩

/-! ## 5. The example call -/
/-- Areas at known addresses, one behind the other, and the lent stack bytes behind all of them. -/
theorem apart_below {meet : List (Nat × Nat × Meet)} {x : Area} {all : List Area}
    (h : ((all ++ [x]).Pairwise fun a b => a.start.toNat + a.size ≤ b.start.toNat ∧ b.start.toNat + b.size ≤ 2^64)) : ApartAll meet (x :: all) := by
  have far : ∀ {a b : Area}, a.start.toNat + a.size ≤ b.start.toNat → b.start.toNat + b.size ≤ 2^64 →
      Versions.Apart a.start a.size b.start b.size ∧ Versions.Apart b.start b.size a.start a.size := by
    intro a b one two
    have := a.start.isLt
    constructor <;> intro k hk <;> simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
  obtain ⟨inner, _, cross⟩ := List.pairwise_append.mp h
  intro i j hi hj lt
  refine .inr (.inl ?_)
  match i, j, hi, hj, lt with
  | 0, j + 1, _, hj, _ =>
    have hj : j < all.length := Nat.lt_of_succ_lt_succ hj
    have c := cross all[j] (List.getElem_mem hj) x (List.mem_singleton.mpr rfl)
    exact (far c.1 c.2).2
  | i + 1, j + 1, hi, hj, lt =>
    have hi : i < all.length := Nat.lt_of_succ_lt_succ hi
    have hj : j < all.length := Nat.lt_of_succ_lt_succ hj
    have c := List.pairwise_iff_getElem.mp inner i j hi hj (Nat.lt_of_succ_lt_succ lt)
    exact (far c.1 c.2).1
end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
