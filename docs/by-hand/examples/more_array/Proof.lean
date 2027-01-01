/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.LibraryHeap
import CertiFFI.Card.Entry.CallSafety.JointSystemOwn
import CertiFFI.Card.Entry.CallSafety.JointHanded
import OpenDoor.more_array
import OpenDoor.more_array.Paths
/-! Our own example: `long *more_array(long *p) { return reallocarray(p, 8, sizeof *p); }`: a block with two numbers gets room for eight.
CONDITIONAL on `reallocarray`: assumed, not proved.
WHAT IT DOES NOT SAY: that NULL comes only if `reallocarray` answered NULL. A function that always answers NULL and leaves the block alone would fit, too. -/
noncomputable section
namespace OpenDoor.more_array
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open KitMem (InFootX Untagged)
open Steps.more_array
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-! ## The statement -/
/-- 4608 bytes of stack are the author's number; a small number assumes more. -/
def reallocarray : Assumption := { entry := .at_ 0x100083f0, room := 4608, calls := [0x10000840], outside := .system (.moves 0 (.times 1 2)), says := .library .reallocarray }
/-- x0: a block with two numbers of 8 bytes. -/
abbrev numbers : Memory.Block := ⟨.reg 0, 16, 8, [⟨0, 8, 2, []⟩], .read, false, false⟩
abbrev header : Header := { code := fun _ => code, blocks := [numbers], assumed := [reallocarray], free18 := true, kept := 18, answer := .bits 0 0 64 }
/-- The caller hands over this block. -/
abbrev places : List (Place × Nat) := [(.reg 0, 16)]
def number (m : header.Held) (i : Nat) (h : i < 2) : BitVec 64 := (show Vector (BitVec 64) 2 from m.blocks.1.1)[i]
/-- The new block: the 16 old bytes, lowest first; nothing is said about the 48 behind them. -/
def kept (m : header.Held) : List (Option (BitVec 8)) :=
  (List.range 16).map (fun i => some ((if i < 8 then number m 0 (by decide) else number m 1 (by decide)).extractLsb' (8 * (i % 8)) 8)) ++ List.replicate 48 none
def nothing : header.Left := ⟨((), ()), (), (), (), (), ()⟩
/-- NULL, and the caller's block is still there, unchanged; or the address of a new block of 64 bytes, aligned to 16, that begins with the two numbers, and the old block is gone. -/
def value (x : header.Seen) (m : header.Held) (e : End header) : Prop :=
  e = .returns ⟨0#64, (), nothing, []⟩ ∨ ∃ p : BitVec 64, p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ e = .returns ⟨p, (), nothing, [⟨p, kept m⟩]⟩ [] [x.x 0]
/-- 16 bytes of our own frame, 4608 for reallocarray. -/
theorem header_sound : header.sound 4624 = true := by decide +kernel
theorem places_sound : handedSound header.blocks places = true := by decide +kernel
/-- The same list written out. It differs only for x0 = NULL, and there the claim says nothing. -/
def handed (x : header.Seen) (_ : header.Held) : List (BitVec 64 × Nat) := [(x.x 0, 16)]
theorem handed_same {x : header.Seen} {m : header.Held} (nz : x.x 0 ≠ 0#64) : handedAt header places x m = handed x m := by
  show blockAt 16 (some (x.x 0)) ++ [] = _
  rw [List.append_nil]
  simp only [blockAt, ite_eq_right nz]
  rfl

/-! ## The first four instructions -/
variable {E : Env} {s t v origin : State} {m : header.Held} {own : Own} {plan : AccessPlan} {h : History} {w : StateSnap}
abbrev block (s : State) : BitVec 64 := arg 64 s 0
abbrev blocks (s : State) (m : header.Held) := handed (header.seen s) m
abbrev calls (s : State) (own : Own) := [Assumption.far 0 own s reallocarray]
abbrev touch (s : State) (m : header.Held) := header.scopeAll (header.allAreas 0 s () 4624 m ++ []) (blocks s m)
abbrev frameBase (s : State) := s.regs.SP_EL0 - BitVec.ofNat 64 16
abbrev entryOut (s : State) := path0.out image (initial s)
abbrev Clear (own : Own) (s : State) := ∀ q, Library.Stack (16 + 4608) s q → ¬ own.whole q

theorem noFar (only : OnlyThese plan [code]) : NoFar plan (calls s own) := by
  intro f mf x row
  obtain rfl := List.mem_singleton.mp mf
  obtain ⟨c, mc, i, hi, e⟩ := only _ _ row
  obtain rfl := List.mem_singleton.mp mc
  have outside : ∀ i : Fin code.text.count, (0x100083f0#64) ≠ Layout.pc code.pc code.text i := by decide +kernel
  exact outside ⟨i, hi⟩ e

theorem eight (g : Vector (BitVec 64) 31) : KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 8, 2⟩ : MoveWide.Fields) g = 8#64 := by
  change KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 8, 2⟩ : MoveWide.Fields) (Vector.replicate 31 0) = 8#64
  decide +kernel
/-- `mov x1, x2`. -/
theorem copied (g : Vector (BitVec 64) 31) : (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands ⟨1, 0, 2, 0, 31, 1⟩) (KitL1.onGpr g)).1 = g[2] := by
  change (0#64 ||| (KitL1.rd64G 2 g <<< (0 : Nat))) = _
  rw [BitVec.shiftLeft_zero, BitVec.zero_or, WordResult.read64 _ _ (by decide)]
  rfl

/-- The factors are both 8, and the compiler loads the number once. -/
theorem entry_regs (s : State) : (entryOut s).g[0] = block s ∧ (entryOut s).g[1] = 8#64 ∧ (entryOut s).g[2] = 8#64 ∧ ∀ j (hj : j < 31), 3 ≤ j → j < 29 → (entryOut s).g[j] = s.regs.gpr[j] := by
  have two : (path0.after2 image (initial s)).g = (s.regs.gpr.setIfInBounds 2 8#64).setIfInBounds 1 8#64 := by
    have one : (path0.after1 image (initial s)).g = s.regs.gpr.setIfInBounds 2 8#64 := congrArg (s.regs.gpr.setIfInBounds 2) (eight _)
    show (path0.after1 image (initial s)).g.setIfInBounds 1 _ = _
    rw [copied, one]
    rw [Vector.getElem_setIfInBounds_self (by decide)]
  obtain ⟨x, all⟩ : ∃ x, (entryOut s).g = (path0.after2 image (initial s)).g.setIfInBounds 29 x := ⟨_, rfl⟩
  rw [all, two]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp (disch := decide) only [Vector.getElem_setIfInBounds_ne]
    rfl
  · simp (disch := decide) only [Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]
  · simp (disch := decide) only [Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]
  · intro j hj lo hi
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]

theorem loc0 (s : State) : (initial s).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩ = frameBase s + BitVec.ofNat 64 0 :=
  FrameSlots.move (FrameSlots.top _ 16) (by decide +kernel)
theorem stack_at (s : State) : (entryOut s).sp = frameBase s := (loc0 s).trans (BitVec.add_zero _)

theorem entry_memory (s : State) :
    (Saved.Spill (entryOut s).V (frameBase s + BitVec.ofNat 64 0) 8 s.regs.gpr[29] ∧ Saved.Spill (entryOut s).V (frameBase s + BitVec.ofNat 64 8) 8 s.regs.gpr[30]) ∧
      Versions.Effect (memory s) (entryOut s).V (frameBase s) 16 := by
  have view : (entryOut s).V = patch (initial s).V ((initial s).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16
        (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 29 (KitL1.onGpr (initial s).g))
          (IsaWitness.Forms.Impl.LdstKit.storeData 64 30 (KitL1.onGpr (initial s).g))).extractLsb' (8 * j) 8) := rfl
  rw [view]
  exact ⟨FrameSlots.storePair (V := (initial s).V) ((Versions.storeReg (initial s).g 29 (by decide)).trans rfl) ((Versions.storeReg (initial s).g 30 (by decide)).trans rfl) (loc0 s),
    FrameSlots.effect (fun _ _ => rfl) (by decide) (by decide) (loc0 s) _⟩
/-- Up to the call only the frame is written. -/
theorem entry_same {q : BitVec 64} (no : ¬ Library.Stack (16 + 4608) s q) : (entryOut s).V q = memory s q :=
  Library.outside_frame (room := 4608) (entry_memory s).2 q no

/-! ## What the call keeps -/
structure Kept (own : Own) (s : State) (w : StateSnap) : Prop where
  sp : w.sp = frameBase s
  saved : ∀ j (hj : j < 31), 19 ≤ j → j < 29 → w.g[j] = s.regs.gpr[j]
  fp : Saved.Spill w.V (frameBase s + BitVec.ofNat 64 0) 8 s.regs.gpr[29]
  lr : Saved.Spill w.V (frameBase s + BitVec.ofNat 64 8) 8 s.regs.gpr[30]
  far : ∀ q, Untagged q → (memory s q).isSome = true → ¬ own.whole q → ¬ Library.Stack (16 + 4608) s q → w.V q = memory s q

theorem Kept.after {changes : BitVec 64 → Prop} (after : AfterHeap 4608 (entryOut s) changes w) (grant : ByteBudget E s (frameBase s) 16) (clear : Clear own s)
    (lib : ∀ q, changes q → own.whole q) : Kept own s w := by
  have off : ∀ q, changes q → ¬ InFootX (frameBase s) 16 q := fun q ch inside => clear q (Library.frame_stack inside) (lib q ch)
  exact ⟨after.sp.trans (stack_at s), fun j hj lo hi => (after.saved j hj lo (by omega)).trans ((entry_regs s).2.2.2 j hj (by omega) hi),
    after.slot (stack_at s) grant (by decide) off (by decide) (entry_memory s).1.1, after.slot (stack_at s) grant (by decide) off (by decide) (entry_memory s).1.2,
    after.far (stack_at s) lib fun _ _ _ _ no => entry_same no⟩

theorem stack_scope (clear : Clear own s) (l : own.Accounted [] (blocks s m)) (h : History) {p : BitVec 64} {n a : Nat}
    (span : CertiFFI.Card.Interrupt.SpanAt (InFootX (frameBase s) 16) p n a) : CertiFFI.Card.Interrupt.SpanAt (touch s m h) p n a := by
  refine ⟨span.low, span.aligned, fun i hi => ?_⟩
  have hit := Library.frame_stack (s := s) (F := 16) (room := 4608) (span.covers i hi)
  refine .inl ⟨⟨⟨true, below s 4624, 4624⟩, List.mem_append_left _ List.mem_cons_self, hit⟩, ?_⟩
  rintro ⟨b, mb, x⟩
  obtain ⟨j, le, _, _, whole⟩ := l.given b mb
  exact clear _ hit (whole _ (heap_prefix le x))

/-! ## The blocks at the end -/
abbrev one (v t : State) (r : Dealt) : History := [⟨0, v, t, r⟩]
theorem took_ {r : Dealt} (x0 : arg 64 v 0 = block s) (nz : block s ≠ 0#64) : header.took (one v t r) = if arg 64 t 0 = 0#64 then [] else [block s] := by
  change (if arg 64 t 0 = 0#64 ∨ arg 64 v 0 = 0#64 then [] else [arg 64 v 0]) ++ [] = _
  rw [x0, List.append_nil]
  by_cases a : arg 64 t 0 = 0#64 <;> simp [a, nz]
theorem news_ {r : Dealt} (x1 : arg 64 v 1 = 8#64) (x2 : arg 64 v 2 = 8#64) : header.news (one v t r) = if arg 64 t 0 = 0#64 then [] else [(arg 64 t 0, 64)] := by
  change (if arg 64 t 0 = 0#64 then [] else [(arg 64 t 0, (arg 64 v 1).toNat * (arg 64 v 2).toNat)]) ++ [] = _
  rw [x1, x2, List.append_nil]; rfl
theorem still_all (e : header.took h = []) : header.still (blocks s m) h = blocks s m := by unfold Header.still; rw [e]; simp
theorem gone_none (e : header.took h = []) : header.gone (blocks s m) h = [] := by unfold Header.gone; rw [e]; simp
theorem still_none (e : header.took h = [block s]) : header.still (blocks s m) h = [] := by
  unfold Header.still; rw [e]; show List.filter _ [(block s, 16)] = []; simp
theorem gone_all (e : header.took h = [block s]) : header.gone (blocks s m) h = blocks s m := by
  unfold Header.gone; rw [e]; show List.filter _ [(block s, 16)] = [(block s, 16)]; simp

theorem kept_length (m : header.Held) : (kept m).length = 64 := by simp [kept]
theorem kept_at {i : Nat} {b : BitVec 8} (e : (kept m)[i]? = some (some b)) :
    i < 16 ∧ (if i < 8 then number m 0 (by decide) else number m 1 (by decide)).extractLsb' (8 * (i % 8)) 8 = b := by
  unfold kept at e
  rw [List.getElem?_append] at e
  split at e
  · rename_i lt
    simp only [List.length_map, List.length_range] at lt
    refine ⟨lt, ?_⟩
    rw [List.getElem?_map, List.getElem?_range lt] at e
    exact Option.some.inj (Option.some.inj e)
  · rw [List.getElem?_replicate] at e
    split at e <;> cases e

/-- The two numbers, byte by byte, as the caller's block holds them. -/
theorem old_bytes (given : BlockGiven numbers E s m.blocks.1) {i : Nat} (lt : i < 16) :
    memory s (block s + BitVec.ofNat 64 i) = some ((if i < 8 then number m 0 (by decide) else number m 1 (by decide)).extractLsb' (8 * (i % 8)) 8) := by
  obtain ⟨_, read, _⟩ := given.read (.inl rfl)
  by_cases l : i < 8
  · have w : memory s (block s + BitVec.ofNat 64 (0 + 8 * 0) + BitVec.ofNat 64 i) = some ((number m 0 (by decide)).extractLsb' (8 * i) 8) := read.1 0 (by decide) i l
    rw [ite_eq_left l, Nat.mod_eq_of_lt l, ← w, BitVec.add_assoc, ← BitVec.ofNat_add, show 0 + 8 * 0 + i = i by omega]
  · have w : memory s (block s + BitVec.ofNat 64 (0 + 8 * 1) + BitVec.ofNat 64 (i - 8)) = some ((number m 1 (by decide)).extractLsb' (8 * (i - 8)) 8) := read.1 1 (by decide) (i - 8) (show i - 8 < 8 by omega)
    rw [ite_eq_right l, show i % 8 = i - 8 by omega, ← w, BitVec.add_assoc, ← BitVec.ofNat_add, show 0 + 8 * 1 + (i - 8) = i by omega]

/-! ## The last two instructions, for both answers -/
abbrev Goal (E : Env) (s : State) (m : header.Held) (own : Own) (h : History) (t : State) : Prop :=
  (header.vectors.any = true → Simd.Enabled t) ∧ (true = true → header.Follows 0 own E value s m h) ∧
    ∃ e, value (header.seen s (header.replies own h)) m e ∧ (true = true → header.Arrives 0 E s t e) ∧
      header.Holds 0 s own m 4624 (header.allAreas 0 s () 4624 m ++ header.errnoArea own) (blocks s m) h t e

theorem leave {res : BitVec 64} {fresh : List Fresh} {lost : List (BitVec 64)} (l : Steps.more_array.Loaded image plan E) (good : E.Safe) (det : CodeDet E.code) (apart : NoFar plan (calls s own))
    (low : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret) (clear : Clear own s) (acc : own.Accounted [] (blocks s m)) (grant : ByteBudget E s (frameBase s) 16)
    (k : Kept own s w) (x0 : w.g[0] = res) (val : value (header.seen s (header.replies own h)) m (.returns ⟨res, (), nothing, fresh⟩ [] lost))
    (st : StaysFor (own.leavesWith (header.still (blocks s m) h)) s origin)
    (tells : ∀ d : State, Walks (seeReset origin) (seeReset d) → (∀ q, Untagged q → memory d q = w.V q) → ∀ V : Bytes, (∀ q, Untagged q → V q = w.V q) → header.Tells (blocks s m) h d V fresh lost)
    (old : ∀ q, Untagged q → (memory s q).isSome = true → own.whole q → InBlocks (header.still (blocks s m) h) q → w.V q = memory s q) :
    HeapRest plan E (touch s m) (calls s own) own (Goal E s m own) s origin h (site image 5) w := by
  refine HeapRest.grant grant (fun q b => clear q (Library.frame_stack b)) ?_
  intro grant'
  have sp0 : w.sp = frameBase s + BitVec.ofNat 64 0 := k.sp.trans (BitVec.add_zero _).symm
  have a := FrameSlots.grantAt grant' 0 16 8 (by decide) (by decide) (by decide) sp0
  refine HeapRest.path apart (path1.body (img := image) l good det origin _ w s.regs.gpr[29] s.regs.gpr[30] (stack_scope clear acc h a.1)
    (FrameSlots.aligned grant' 0 (by decide) sp0) (FrameSlots.readPair grant' (by decide) sp0 k.fp k.lr)) ?_
  let e : StateSnap := path1.out image w s.regs.gpr[29] s.regs.gpr[30]
  have regs : ∀ j (hj : j < 31), 19 ≤ j → e.g[j] = s.regs.gpr[j] := by
    intro j hj lo
    change ((w.g.setIfInBounds 29 _).setIfInBounds 30 _)[j] = _
    by_cases h30 : j = 30
    · subst h30; simp
    by_cases h29 : j = 29
    · subst h29; simp
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact k.saved j hj lo (by omega)
  refine HeapRest.finish good det (Layout.checkedRet l (i := 6) (by decide +kernel)) low ((regs 30 (by decide) (by decide)).trans link) ?_
  intro d stop floats _ snap
  let V : Bytes := fun q => @ite _ (Untagged q) (Classical.propDecidable _) (w.V q) (memory s q)
  have inV : ∀ q, Untagged q → V q = w.V q := fun q lo => by simp only [V, ite_eq_left lo]
  have outV : ∀ q, ¬ Untagged q → V q = memory s q := fun q hi => by simp only [V, ite_eq_right hi]
  refine ⟨nofun, fun _ => follows_none rfl .., _, val, fun _ => ⟨stop, floats⟩, e.g, V, tells d snap.1 snap.2.2.2.2 V inV, ?_, ?_, by simp [AllPoint], ?_, nofun, trivial, trivial, ?_, ?_⟩
  · refine ⟨st.trans (.ofWalks snap.1), snap.2.1, ?_, trivial, fun q lo => (snap.2.2.2.2 q lo).trans (inV q lo).symm⟩
    refine snap.2.2.1.trans ?_
    change w.sp + BitVec.ofInt 64 16 = _
    rw [k.sp]; exact BitVec.sub_add_cancel _ _
  · exact fun j hj ge _ => regs j hj (by have : (18 : Nat) ≤ j := ge; omega)
  · show reg 64 e.g 0 = res
    change ((w.g.setIfInBounds 29 _).setIfInBounds 30 _)[0] = _
    simp (disch := decide) only [Vector.getElem_setIfInBounds_ne]
    exact x0
  · intro q has outside no
    by_cases lo : Untagged q
    · rw [inV q lo]
      by_cases lib : own.whole q
      · exact old q lo has lib (no rfl lib)
      · exact k.far q lo has lib fun stk => outside _ (List.mem_append_left _ List.mem_cons_self) rfl stk
    · exact outV q lo
  · have post : nothing.Holds 0 own.errno s V m := ⟨⟨.inl rfl, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩
    cases header.gone (blocks s m) h with
    | nil => exact post
    | cons => exact ⟨V, fun _ _ => rfl, post⟩

/-! ## The whole function -/
theorem works_written : WorksJoint header ((), ()) 0 (fun _ _ => True) (fun _ _ => 4624) none value handed := by
  refine ⟨nofun, ?_⟩
  intro plan E s l good det start own hid m hs prem
  obtain ⟨_, ⟨assume, _⟩, _, ⟨_, _, _, _, _, given, _⟩, _, lent, _, library, away, init⟩ := prem
  have bg : BlockGiven numbers E s m.blocks.1 := given.1
  have nz : block s ≠ 0#64 := bg.some
  obtain ⟨heap, only⟩ := init.1 rfl
  have heap : HeapGiven own E (blocks s m) := heap
  have starts : own.Starts (blocks s m) := (library rfl).2
  have clear : Clear own s := fun q hit => (away rfl).1 _ List.mem_cons_self q hit
  have stack : StackGiven (16 + 4608) E s := lent (show (4624 : Nat) ≠ 0 by decide)
  have grant : ByteBudget E s (frameBase s) 16 := Library.StackGiven.frame stack (by decide) (by decide)
  have apart := noFar (own := own) (s := s) only
  have acc := heap.accounted starts
  have mine : (block s, 16) ∈ blocks s m := List.mem_cons_self
  have ours : own.Ours [] (block s) := acc.ours mine
  have ask : reallocarray.Holds () header.caller 0 own E s [code] (calls s own) (touch s m) 0 := assume
  obtain ⟨there, _, does⟩ := ask (show (0x100083f0 : BitVec 64) ≠ 0#64 by decide)
  have there : ∃ word, E.code 0x100083f0 word := there
  have a0 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) (loc0 s)
  intro n _ all _ low link
  refine HeapRest.start (own := own) (scope := touch s m) (fars := calls s own) start (startSnap s) ?_
  refine HeapRest.path apart (path0.body (img := image) l good det s _ (initial s) (stack_scope clear acc [] a0.1) (FrameSlots.aligned grant 1 (by decide) (FrameSlots.top _ 16)) a0.2) ?_
  have row := Library.Site.of (library := [0x100083f0]) (target := 0x100083f0) (i := 4) l good (by decide +kernel) there List.mem_cons_self stack (stack_at s) (by decide) (by decide) (by decide)
  have x0 {v : State} (e : PathCall.Entry E 0x100083f0 (site image 4) s (entryOut s) v) : arg 64 v 0 = block s := (e.regs.regs 0 (by decide) (by decide)).trans (entry_regs s).1
  have x1 {v : State} (e : PathCall.Entry E 0x100083f0 (site image 4) s (entryOut s) v) : arg 64 v 1 = 8#64 := (e.regs.regs 1 (by decide) (by decide)).trans (entry_regs s).2.1
  have x2 {v : State} (e : PathCall.Entry E 0x100083f0 (site image 4) s (entryOut s) v) : arg 64 v 2 = 8#64 := (e.regs.regs 2 (by decide) (by decide)).trans (entry_regs s).2.2.1
  have owes {v : State} (e : PathCall.Entry E 0x100083f0 (site image 4) s (entryOut s) v) : own.OwesBlock [] v (.system (.moves 0 (.times 1 2))) := by
    refine ⟨?_, ?_⟩
    · show (arg 64 v 1).toNat * (arg 64 v 2).toNat ≠ 0
      rw [x1 e, x2 e]; decide
    · rw [x0 e]; exact .inr ours
  refine HeapRest.callStays (k := 0) (distance := 0x100083f0) (c := reallocarray.contract () header.caller 0 own []) (f := reallocarray.far 0 own s) good det row rfl rfl rfl rfl
    (by rw [show site image 4 = 0 + BitVec.ofNat 64 0x10000840 by decide +kernel]; exact List.mem_map.mpr ⟨0x10000840, List.mem_cons_self, rfl⟩) (fun q l => clear q (Library.lent_in (stack_at s) l)) heap.tidy starts.within ?_ (fun v e => ⟨⟨trivial, owes e⟩, owes e, fun _ hit => hit.imp_right Or.inl⟩) ?_
  · intro v came owed due changes
    have b := does .call 0x10000840 List.mem_cons_self [] v came owed due (fun _ => changes)
    exact ⟨b.1, fun t r ret => (b.2 t r ret).1⟩
  intro v t record w e _ go regs mem after stays
  have go : own.GoesOn [] ⟨0, v, t, record⟩ (.system (.moves 0 (.times 1 2))) := go
  have lib : ∀ q, (reallocarray.contract () header.caller 0 own []).Changes v q → own.whole q :=
    fun q hit => hit.elim (starts.within q) fun b => (owes e).taken_whole heap.tidy b
  have k : Kept own s w := .after after grant clear lib
  -- What stood in the caller's block when `reallocarray` was called.
  have before (q : BitVec 64) (lo : Untagged q) (wh : own.whole q) : memory v q = memory s q :=
    (e.snap.2.2.2.2 q lo).trans (entry_same fun stk => clear q stk wh)
  rcases go with ⟨zero, _, keeps, copy⟩ | ⟨⟨size, new⟩, copied⟩
  · -- NULL: the old block is still there.
    have zero : arg 64 t 0 = 0#64 := zero
    have took := (took_ (r := record) (t := t) (x0 e) nz).trans (ite_eq_left zero)
    refine leave (res := 0#64) (fresh := []) (lost := []) l good det apart low link clear acc grant k (by rw [regs]; exact zero) (.inl rfl) ?_ (fun d _ _ V _ => ?_) ?_
    · rw [still_all took]
      refine ((StaysFor.ofWalks e.snap.1).trans keeps).weaken ?_
      rintro q (out | hit)
      · exact out.imp_left fun no b => no (starts.within q b)
      · obtain ⟨b, mb, inside⟩ := hit
        obtain ⟨j, le, _, g, _⟩ := acc.given b mb
        exact .inl (heap.tidy.out _ j g q (heap_prefix le inside))
    · unfold Header.Tells
      rw [show header.allocates = true by rfl]
      refine ⟨?_, ?_, nofun⟩
      · rw [news_ (x1 e) (x2 e), ite_eq_left zero]; exact .refl _
      · rw [gone_none took]; exact .refl _
    · intro q lo has wh hit
      rw [still_all took] at hit
      obtain ⟨b, mb, inside⟩ := hit
      obtain ⟨j, le, _, g, _⟩ := acc.given b mb
      obtain rfl := List.mem_singleton.mp mb
      have inB : own.Block [] (arg 64 v 0) q := by rw [x0 e]; exact ⟨j, g, heap_prefix le inside⟩
      have now := before q lo wh
      exact (congrFun mem q).trans ((copy q inB (by rw [now]; exact has)).trans now)
  · -- A new block, and the old one is gone.
    have sz : (Size.times 1 2).of v = 64 := by show (arg 64 v 1).toNat * (arg 64 v 2).toNat = 64; rw [x1 e, x2 e]; rfl
    rw [sz] at new
    have some_ : arg 64 t 0 ≠ 0#64 := new.some
    have took := (took_ (r := record) (t := t) (x0 e) nz).trans (ite_eq_right some_)
    refine leave (res := arg 64 t 0) (fresh := [⟨arg 64 t 0, kept m⟩]) (lost := [block s]) l good det apart low link clear acc grant k (by rw [regs]; rfl)
      (.inr ⟨_, some_, new.aligned 16 (by decide) (by decide), rfl⟩) ?_ (fun d walk now V same => ?_) ?_
    · rw [still_none took]
      refine stays.weaken fun q hq => hq.imp_left fun no => ⟨fun b => no (starts.within q b), fun b => no ((owes e).taken_whole heap.tidy b)⟩
    · unfold Header.Tells
      rw [show header.allocates = true by rfl]
      refine ⟨?_, ?_, ?_⟩
      · rw [news_ (x1 e) (x2 e), ite_eq_right some_, List.map_singleton, kept_length]
      · rw [gone_all took]; exact .refl _
      · intro f mf
        obtain rfl := List.mem_singleton.mp mf
        rw [kept_length]
        refine ⟨Walks.usable walk new.usable fun i hi => ?_, fun i b hb => ?_⟩
        · rw [now _ (heap_low new.usable.read.low hi), mem]
          exact new.usable.read.present i hi
        · obtain ⟨lt, rfl⟩ := kept_at hb
          obtain ⟨j, le, small, g, whole⟩ := acc.given _ mine
          have here : own.whole (block s + BitVec.ofNat 64 i) := whole _ ⟨i, Nat.lt_of_lt_of_le lt le, rfl⟩
          have low_ : Untagged (block s + BitVec.ofNat 64 i) := heap_low small (Nat.lt_of_lt_of_le lt le)
          have was : memory v (block s + BitVec.ofNat 64 i) = _ := (before _ low_ here).trans (old_bytes bg lt)
          have moved := copied j (by rw [show arg 64 v 0 = block s from x0 e]; exact g) i (Nat.lt_min.mpr ⟨Nat.lt_of_lt_of_le lt le, by rw [sz]; omega⟩)
            (by rw [show arg 64 v 0 = block s from x0 e, was]; rfl)
          rw [show arg 64 v 0 = block s from x0 e] at moved
          exact (same _ (heap_low new.usable.read.low (by omega))).trans ((congrFun mem _).trans (moved.trans was))
    · intro q _ _ _ hit
      rw [still_none took] at hit
      obtain ⟨_, mb, _⟩ := hit; cases mb

theorem works : WorksJoint header ((), ()) 0 (fun _ _ => True) (fun _ _ => 4624) none value (handedAt header places) := by
  refine ⟨works_written.1, ?_⟩
  intro plan E s l good det start own hid m hs prem
  have nz : (header.seen s).x 0 ≠ 0#64 := prem.2.2.2.1.2.2.2.2.2.1.1.some
  have e : hs = header.handed (handed (header.seen s) m) := congrArg header.handed (handed_same nz)
  have w := works_written.2 plan E s l good det start own hid m
  rw [← e] at w
  exact w prem
end OpenDoor.more_array
end
