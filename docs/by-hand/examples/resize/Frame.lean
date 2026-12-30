/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.resize.Statement
import CertiFFI.Card.Entry.CallSafety.JointHeapMove
/-! Facts at the call, and the way from the first instruction to the three calls. -/
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
noncomputable section
namespace OpenDoor.resize
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Interrupt
open CertiFFI.Card.Entry.CallSafety.Claim.Library (LowFloats Way Home)
open IsaWitness.Forms IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 16000
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open Steps.resize
open IsaWitness.Release.Export.Entry.CallSafety
set_option maxHeartbeats 1500000
variable {E : Env} {plan : AccessPlan} {base : BitVec 64} {s t u v : State} {m : header.Held} {own : Own} {img : Image} {w z : StateSnap} {h : History} {p : BitVec 64}

/-! ## Names -/
theorem word (g : Vector (BitVec 64) 31) (r : Nat) (h : r < 31) : ((Claim.reg 64 g r).extractLsb' 0 64) = g[r] := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [Claim.reg, h, hi]
theorem arg_of (v : State) (r : Nat) (h : r < 31) : arg 64 v r = v.regs.gpr[r] := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [arg, Claim.reg, h, hi]
abbrev size (s : State) := arg 64 s 2
def slot (m : header.Held) (i : Fin 3) : BitVec 64 := match i with
  | 0 => (show Vector (BitVec 64) 1 from m.blocks.2.1.1)[0]
  | 1 => (show Vector (BitVec 64) 1 from m.blocks.2.1.2.1)[0]
  | 2 => (show Vector (BitVec 64) 1 from m.blocks.2.1.2.2.1)[0]
abbrev block (m : header.Held) : List (BitVec 64 × Nat) := if old m = 0#64 then [] else [(old m, (was m).toNat)]
theorem handed_eq (x : header.Seen) (m : header.Held) : handed x m = block m := by
  show (if old m = 0#64 then [] else [(Handed.startOf (old m) 0, 0 + 1 * (was m).toNat + 0)]) ++ [] = _
  rw [List.append_nil, Handed.startOf_zero, Nat.zero_add, Nat.one_mul, Nat.add_zero]
theorem handed_same : handed = fun _ m => block m := funext fun x => funext fun m => handed_eq x m

abbrev calls (base : BitVec 64) (s : State) (own : Own) := [alloc.far base own s, renew.far base own s, release.far base own s]
abbrev regions (s : State) (m : header.Held) : List Memory.Area :=
  [⟨true, below s 96, 96⟩, ⟨true, holder.base s, 16⟩, ⟨false, pool.base s, 24⟩, ⟨false, text.place.address s, 1 * (bytes_ m).length⟩]
abbrev touch (s : State) (m : header.Held) := header.scope (regions s m) (block m)
theorem region_eq (base : BitVec 64) (s : State) (m : header.Held) : header.allAreas base s () 96 m = regions s m := rfl
abbrev frameBase (s : State) := s.regs.SP_EL0 - BitVec.ofNat 64 32
abbrev Clear (own : Own) (s : State) := ∀ q, Library.Stack (32 + 64) s q → ¬ own.whole q

/-! ## What holds at the call -/
structure Facts (E : Env) (s : State) (own : Own) (m : header.Held) : Prop where
  box : Memory.BlockGiven holder E s m.blocks.1
  ptr : Memory.BlockGiven pool E s m.blocks.2.1
  txt : ArrayGiven text E s (bytes_ m)
  stack : StackGiven (32 + 64) E s
  starts : own.Starts (block m)
  heap : HeapGiven own E (block m)
  away : AwayOr own 96 s (block m) (regions s m)
  apart : ApartAll [] (regions s m)
  zero : old m = 0#64 ↔ was m = 0#64
  there : ∀ i, slot m i ≠ 0#64

theorem Facts.oldEq (a : Facts E s own m) : text.place.address s = old m := by
  change (if holder.base s = 0 then 0 else number (memory s) (holder.base s + BitVec.ofNat 64 0) 8) = _
  rw [ite_eq_right a.box.some]
  exact number_of_view ((a.box.holds (.inr rfl)).1 0 (by decide))
theorem Facts.wasEq (a : Facts E s own m) : (bytes_ m).length = (was m).toNat := by
  have c := a.txt.count
  change (if holder.base s = 0 then 0 else (number (memory s) (holder.base s + BitVec.ofNat 64 8) 8).toNat) = _ at c
  rw [ite_eq_right a.box.some] at c
  have n8 : number (memory s) (holder.base s + BitVec.ofNat 64 8) 8 = was m := number_of_view ((a.box.holds (.inr rfl)).2.1 0 (by decide))
  exact c.symm.trans (congrArg BitVec.toNat n8)
theorem Facts.slotEq0 (a : Facts E s own m) (base : BitVec 64) : alloc.entry.start base s = slot m 0 := by
  change (if pool.base s = 0 then 0 else number (memory s) (pool.base s + BitVec.ofNat 64 0) 8) = _
  rw [ite_eq_right a.ptr.some]
  exact number_of_view ((a.ptr.holds (.inl rfl)).1 0 (by decide))
theorem Facts.slotEq1 (a : Facts E s own m) (base : BitVec 64) : renew.entry.start base s = slot m 1 := by
  change (if pool.base s = 0 then 0 else number (memory s) (pool.base s + BitVec.ofNat 64 8) 8) = _
  rw [ite_eq_right a.ptr.some]
  exact number_of_view ((a.ptr.holds (.inl rfl)).2.1 0 (by decide))
theorem Facts.slotEq2 (a : Facts E s own m) (base : BitVec 64) : release.entry.start base s = slot m 2 := by
  change (if pool.base s = 0 then 0 else number (memory s) (pool.base s + BitVec.ofNat 64 16) 8) = _
  rw [ite_eq_right a.ptr.some]
  exact number_of_view ((a.ptr.holds (.inl rfl)).2.2.1 0 (by decide))

theorem Facts.within (a : Facts E s own m) : own.Within [] := a.starts.within
theorem Facts.clear (a : Facts E s own m) : Clear own s := by
  have aw := a.away
  cases e : block m with
  | nil => rw [e] at aw; exact aw _ List.mem_cons_self
  | cons b bs => rw [e] at aw; exact aw.1 _ (List.mem_singleton_self _)
theorem Facts.frame (a : Facts E s own m) : ByteBudget E s (frameBase s) 32 :=
  Library.StackGiven.frame a.stack (by decide) (by decide)
/-- The old block is one that our function may give back or make larger. -/
theorem Facts.ours (a : Facts E s own m) : old m = 0 ∨ own.Ours [] (old m) := by
  by_cases z : old m = 0#64
  · exact .inl z
  have mem : (old m, (was m).toNat) ∈ block m := by rw [block, ite_eq_right z]; exact List.mem_singleton_self _
  obtain ⟨_, n, _, _, given⟩ := a.heap.given _ mem
  refine .inr ⟨n, given, ?_⟩
  have st := a.starts
  rw [block, ite_eq_right z] at st
  exact fun q inside => (st q).mpr (.inr ⟨_, List.mem_singleton_self _, n, given, inside⟩)
theorem Facts.holds (a : Facts E s own m) (z : old m ≠ 0#64) : ∃ n, (was m).toNat ≤ n ∧ own.given [] (old m) n := by
  have mem : (old m, (was m).toNat) ∈ block m := by rw [block, ite_eq_right z]; exact List.mem_singleton_self _
  obtain ⟨_, n, le, _, given⟩ := a.heap.given _ mem
  exact ⟨n, le, given⟩

/-- The struct lies in no block and not in the library: it is written, so it shares no byte with the text. -/
theorem Facts.boxAway (a : Facts E s own m) : ∀ q, bytes (holder.base s) 16 q → ¬ own.whole q := by
  have aw := a.away
  by_cases z : old m = 0#64
  · rw [show block m = [] from ite_eq_left z] at aw
    exact aw ⟨true, holder.base s, 16⟩ (by simp [regions])
  · rw [show block m = [(old m, (was m).toNat)] from ite_eq_right z] at aw
    rcases aw.2 ⟨true, holder.base s, 16⟩ (by simp [regions]) with away | ⟨b, mem, incl⟩
    · exact away
    · exfalso
      cases List.mem_singleton.mp mem
      have apart : Versions.Apart (holder.base s) 16 (text.place.address s) (1 * (bytes_ m).length) :=
        ((a.apart 1 3 (by simp [regions]) (by simp [regions]) (by simp [regions])).resolve_left (fun h => Bool.noConfusion h.1)).resolve_right (by simp)
      obtain ⟨i, hi, e⟩ := incl _ (heap_first (holder.base s) (by decide : 1 ≤ 16))
      change i < (was m).toNat at hi
      change holder.base s = old m + BitVec.ofNat 64 i at e
      have n := apart i (by rw [a.wasEq]; omega)
      rw [a.oldEq, ← e, BitVec.sub_self] at n
      exact absurd n (by decide)
theorem apartStack {b : BitVec 64} {n : Nat} (apart : Versions.Apart (below s 96) 96 b n) :
    ∀ q, bytes b n q → ¬ Library.Stack 96 s q := by
  rintro q ⟨i, hi, rfl⟩ ⟨j, hj, e⟩
  have n : 96 ≤ (b + BitVec.ofNat 64 i - (s.regs.SP_EL0 - BitVec.ofNat 64 96)).toNat := apart i hi
  rw [e, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at n
  have := Nat.mod_le j (2^64)
  omega
theorem Facts.boxFar (a : Facts E s own m) : ∀ q, bytes (holder.base s) 16 q → ¬ Library.Stack 96 s q :=
  apartStack (((a.apart 0 1 (by simp [regions]) (by simp [regions]) (by simp [regions])).resolve_left (fun h => Bool.noConfusion h.1)).resolve_right (by simp))
theorem Facts.poolFar (a : Facts E s own m) : ∀ q, bytes (pool.base s) 24 q → ¬ Library.Stack 96 s q :=
  apartStack (((a.apart 0 2 (by simp [regions]) (by simp [regions]) (by simp [regions])).resolve_left (fun h => Bool.noConfusion h.1)).resolve_right (by simp))

/-! ## What our own steps may touch -/
theorem blockWhole (a : Facts E s own m) {q : BitVec 64} (hit : InBlocks (block m) q) : own.whole q := by
  obtain ⟨b, mem, inside⟩ := hit
  obtain ⟨_, n, le, _, given⟩ := a.heap.given b mem
  refine (a.starts.iff q).mpr (.inr ⟨b, mem, n, given, heap_prefix le inside⟩)
/-- Memory outside every block and outside the library: at any time. -/
theorem fromAreas {n al : Nat} (a : Facts E s own m) (h : History) (sp : SpanAt (Memory.InAreas (regions s m)) p n al)
    (no : ∀ i < n, ¬ own.whole (p + BitVec.ofNat 64 i)) : SpanAt (touch s m h) p n al :=
  ⟨sp.low, sp.aligned, fun i hi => .inl ⟨sp.covers i hi, fun b => no i hi (blockWhole a b)⟩⟩
/-- Before the first call also inside the caller's block. -/
theorem fromStart {n al : Nat} (sp : SpanAt (Memory.InAreas (regions s m)) p n al) : SpanAt (touch s m []) p n al := by
  refine ⟨sp.low, sp.aligned, fun i hi => ?_⟩
  by_cases b : InBlocks (block m) (p + BitVec.ofNat 64 i)
  · refine .inr ?_
    show InBlocks ([] ++ header.still (block m) []) _
    rw [List.nil_append, Header.still, show (fun b : BitVec 64 × Nat => !(header.took []).contains b.1) = fun _ => true from rfl, filter_all_blocks]
    exact b
  · exact .inl ⟨sp.covers i hi, b⟩
theorem subHit {i j k n : Nat} (b : BitVec 64) (fit : i + k ≤ n) (lt : j < k) :
    bytes b n (b + BitVec.ofNat 64 i + BitVec.ofNat 64 j) :=
  ⟨i+j, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩
theorem stack_scope (a : Facts E s own m) (h : History) {p : BitVec 64} {n al : Nat}
    (span : SpanAt (InFootX (frameBase s) 32) p n al) : SpanAt (touch s m h) p n al :=
  fromAreas a h ⟨span.low, span.aligned, fun i hi => ⟨⟨true, below s 96, 96⟩, List.mem_cons_self, Library.frame_stack (s := s) (F := 32) (room := 64) (span.covers i hi)⟩⟩
    fun i hi => a.clear _ (Library.frame_stack (s := s) (F := 32) (room := 64) (span.covers i hi))

/-! ## The way in: seven instructions, the same for all four ways -/
theorem loc0 (s : State) : (initial s).sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩ = frameBase s + BitVec.ofNat 64 0 :=
  FrameSlots.move (FrameSlots.top _ 32) (by decide +kernel)
theorem loc2 (s : State) : (path0.after1 img (initial s)).sp + BitVec.ofInt 64 16 = frameBase s + BitVec.ofNat 64 16 :=
  FrameSlots.move (loc0 s) (by decide +kernel)
theorem saved_after1 (s : State) (j : Nat) (hj : j < 31) (ne : j ≠ 29) : (path0.after1 img (initial s)).g[j] = s.regs.gpr[j] := by
  change (s.regs.gpr.setIfInBounds 29 _)[j] = _
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
/-- After the seventh instruction. -/
abbrev entry (img : Image) (s : State) (m : header.Held) := path0.after7 img (initial s) (old m)
theorem base_regs (img : Image) (s : State) : (path0.after5 img (initial s)).g[19] = holder.base s := by
  have h3 : (path0.after3 img (initial s)).g = (path0.after1 img (initial s)).g.setIfInBounds 19 s.regs.gpr[0] :=
    congrArg ((path0.after1 img (initial s)).g.setIfInBounds 19 ·)
      ((Transfer.copyX (path0.after2 img (initial s)).g 0 19 (by decide)).trans (saved_after1 (img := img) s 0 (by decide) (by decide)))
  have h4 : (path0.after4 img (initial s)).g[19] = (path0.after3 img (initial s)).g[19] := by
    change ((path0.after3 img (initial s)).g.setIfInBounds 20 _)[19] = _
    simp (disch := decide) only [Vector.getElem_setIfInBounds_ne]
  have h5 : (path0.after5 img (initial s)).g[19] = (path0.after4 img (initial s)).g[19] := by
    change ((path0.after4 img (initial s)).g.setIfInBounds 0 _)[19] = _
    simp (disch := decide) only [Vector.getElem_setIfInBounds_ne]
  rw [h5, h4, h3, Vector.getElem_setIfInBounds_self]
  exact (arg_of s 0 (by decide)).symm
theorem entry_regs (img : Image) (s : State) (m : header.Held) :
    let g := (entry img s m).g
    g[0] = pool.base s ∧ g[1] = old m ∧ g[2] = size s ∧ g[19] = holder.base s ∧ g[20] = size s ∧
    ∀ j (hj : j < 31), 21 ≤ j → j < 29 → g[j] = s.regs.gpr[j] := by
  intro g
  have h3 : (path0.after3 img (initial s)).g = (path0.after1 img (initial s)).g.setIfInBounds 19 s.regs.gpr[0] :=
    congrArg ((path0.after1 img (initial s)).g.setIfInBounds 19 ·)
      ((Transfer.copyX (path0.after2 img (initial s)).g 0 19 (by decide)).trans (saved_after1 (img := img) s 0 (by decide) (by decide)))
  have h4 : (path0.after4 img (initial s)).g = (path0.after3 img (initial s)).g.setIfInBounds 20 s.regs.gpr[2] := by
    refine congrArg ((path0.after3 img (initial s)).g.setIfInBounds 20 ·) ((Transfer.copyX (path0.after3 img (initial s)).g 2 20 (by decide)).trans ?_)
    change (path0.after3 img (initial s)).g[2] = _
    rw [h3]; simp (disch := decide) only [Vector.getElem_setIfInBounds_ne]
    exact saved_after1 (img := img) s 2 (by decide) (by decide)
  have h5 : (path0.after5 img (initial s)).g = (path0.after4 img (initial s)).g.setIfInBounds 0 s.regs.gpr[1] := by
    refine congrArg ((path0.after4 img (initial s)).g.setIfInBounds 0 ·) ((Transfer.copyX (path0.after4 img (initial s)).g 1 0 (by decide)).trans ?_)
    change (path0.after4 img (initial s)).g[1] = _
    rw [h4, h3]; simp (disch := decide) only [Vector.getElem_setIfInBounds_ne]
    exact saved_after1 (img := img) s 1 (by decide) (by decide)
  have h6 : g = (path0.after5 img (initial s)).g.setIfInBounds 1 (old m) :=
    congrArg ((path0.after5 img (initial s)).g.setIfInBounds 1 ·) (Transfer.loadX _)
  have p0 : holder.base s = s.regs.gpr[0] := arg_of s 0 (by decide)
  have p1 : pool.base s = s.regs.gpr[1] := arg_of s 1 (by decide)
  have p2 : size s = s.regs.gpr[2] := arg_of s 2 (by decide)
  have two : g[2] = s.regs.gpr[2] := by
    rw [h6, h5, h4, h3]; simp (disch := decide) only [Vector.getElem_setIfInBounds_ne]
    exact saved_after1 (img := img) s 2 (by decide) (by decide)
  refine ⟨?_, ?_, two.trans p2.symm, ?_, ?_, ?_⟩
  · rw [h6, h5, p1]; simp (disch := decide) only [Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]
  · rw [h6]; simp (disch := decide) only [Vector.getElem_setIfInBounds_self]
  · rw [h6, h5, h4, h3, p0]; simp (disch := decide) only [Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]
  · rw [h6, h5, h4, p2]; simp (disch := decide) only [Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]
  · intro j hj lo hi
    rw [h6, h5, h4, h3]; simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact saved_after1 (img := img) s j hj (by omega)

/-- The four registers of the caller that lie in the frame. -/
structure Slots (s : State) (V : Bytes) : Prop where
  fp : Saved.Spill V (frameBase s + BitVec.ofNat 64 0) 8 s.regs.gpr[29]
  lr : Saved.Spill V (frameBase s + BitVec.ofNat 64 8) 8 s.regs.gpr[30]
  x19 : Saved.Spill V (frameBase s + BitVec.ofNat 64 16) 8 s.regs.gpr[19]
  x20 : Saved.Spill V (frameBase s + BitVec.ofNat 64 24) 8 s.regs.gpr[20]
theorem entry_memory (img : Image) (s : State) (m : header.Held) :
    Slots s (entry img s m).V ∧ Versions.Effect (memory s) (entry img s m).V (frameBase s) 32 := by
  have v1 : (path0.after1 img (initial s)).V =
      patch (initial s).V ((initial s).sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩) 16
        (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 29 (KitL1.onGpr (initial s).g))
          (IsaWitness.Forms.Impl.LdstKit.storeData 64 30 (KitL1.onGpr (initial s).g))).extractLsb' (8 * j) 8) := rfl
  have s01 : Saved.Spill (path0.after1 img (initial s)).V (frameBase s + BitVec.ofNat 64 0) 8 s.regs.gpr[29] ∧
      Saved.Spill (path0.after1 img (initial s)).V (frameBase s + BitVec.ofNat 64 8) 8 s.regs.gpr[30] := by
    rw [v1]
    exact FrameSlots.storePair (V := (initial s).V)
      ((Versions.storeReg (initial s).g 29 (by decide)).trans rfl) ((Versions.storeReg (initial s).g 30 (by decide)).trans rfl) (loc0 s)
  have e1 : Versions.Effect (memory s) (path0.after1 img (initial s)).V (frameBase s) 32 := by
    rw [v1]
    exact FrameSlots.effect (fun _ _ => rfl) (by decide) (by decide) (loc0 s) _
  have view : (entry img s m).V =
      patch (path0.after1 img (initial s)).V ((path0.after1 img (initial s)).sp + BitVec.ofInt 64 16) 16
        (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 19 (KitL1.onGpr (path0.after1 img (initial s)).g))
          (IsaWitness.Forms.Impl.LdstKit.storeData 64 20 (KitL1.onGpr (path0.after1 img (initial s)).g))).extractLsb' (8 * j) 8) := rfl
  rw [view]
  have last := FrameSlots.storePair (V := (path0.after1 img (initial s)).V)
    ((Versions.storeReg (path0.after1 img (initial s)).g 19 (by decide)).trans (saved_after1 (img := img) s 19 (by decide) (by decide)))
    ((Versions.storeReg (path0.after1 img (initial s)).g 20 (by decide)).trans (saved_after1 (img := img) s 20 (by decide) (by decide)))
    (loc2 (img := img) s)
  exact ⟨⟨FrameSlots.carry s01.1 (by decide) (by decide) (loc2 (img := img) s) _,
    FrameSlots.carry s01.2 (by decide) (by decide) (loc2 (img := img) s) _, last.1, last.2⟩,
    FrameSlots.effect e1 (by decide) (by decide) (loc2 (img := img) s) _⟩

/-- Before the first call only the frame has changed. -/
theorem entry_same (img : Image) (s : State) (m : header.Held) (q : BitVec 64) (no : ¬ Library.Stack 96 s q) : (entry img s m).V q = memory s q :=
  Library.outside_frame (F := 32) (room := 64) (entry_memory img s m).2 q no
theorem readStart {V : Bytes} {b x : BitVec 64} {i n : Nat} (far : ∀ q, bytes b n q → ¬ Library.Stack 96 s q)
    (same : ∀ q, ¬ Library.Stack 96 s q → V q = memory s q) (fit : i + 8 ≤ n)
    (read : ReadOK s (memory s) (b + BitVec.ofNat 64 i) 8 x) : ReadOK s V (b + BitVec.ofNat 64 i) 8 x :=
  ⟨fun j hj => (same _ (far _ (subHit b fit hj))).trans (read.bytes j hj), read.normal, read.low⟩

/-- What the four ways in ask of memory, but for the pointer that each reads from the struct of the allocator. -/
structure WayIn (E : Env) (P : BitVec 64 → Prop) (img : Image) (s : State) (m : header.Held) : Prop where
  span0 : SpanAt P ((initial s).sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩) 16 16
  stack0 : stackOK (initial s).sp 31
  perm0 : WriteNormalOK E s ((initial s).sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩) 16
  span2 : SpanAt P ((path0.after1 img (initial s)).sp + BitVec.ofInt 64 (16)) 16 8
  stack2 : stackOK (path0.after1 img (initial s)).sp 31
  perm2 : WriteNormalOK E s ((path0.after1 img (initial s)).sp + BitVec.ofInt 64 (16)) 16
  span6 : SpanAt P (baseOf (path0.after5 img (initial s)).g (path0.after5 img (initial s)).sp 19 + BitVec.ofInt 64 (0)) 8 8
  perm6 : ReadOK s (path0.after5 img (initial s)).V (baseOf (path0.after5 img (initial s)).g (path0.after5 img (initial s)).sp 19 + BitVec.ofInt 64 (0)) 8 (old m)
theorem wayIn (a : Facts E s own m) (img : Image) : WayIn E (touch s m []) img s m := by
  have g := a.frame
  have a0 := FrameSlots.grantAt g 0 16 16 (by decide) (by decide) (by decide) (loc0 s)
  have a2 := FrameSlots.grantAt g 16 16 8 (by decide) (by decide) (by decide) (loc2 (img := img) s)
  have addr : baseOf (path0.after5 img (initial s)).g (path0.after5 img (initial s)).sp 19 + BitVec.ofInt 64 0 = holder.base s + BitVec.ofNat 64 0 :=
    congrArg (· + BitVec.ofNat 64 0) (base_regs img s)
  refine ⟨stack_scope a [] a0.1, FrameSlots.aligned g 2 (by decide) (FrameSlots.top _ 32), a0.2, stack_scope a [] a2.1, FrameSlots.aligned g 0 (by decide) (loc0 s), a2.2, ?_, ?_⟩
  · rw [addr]
    exact fromStart (a.box.span (w := true) (by simp [regions]; exact .inr rfl) (by decide) (by decide) (by decide))
  · rw [addr]
    exact readStart a.boxFar (entry_same img s m) (by decide) (a.box.loadNow (.inr rfl) (by decide) ((a.box.holds (.inr rfl)).1 0 (by decide)))
/-- The pointer in the struct of the allocator. -/
theorem poolRead (a : Facts E s own m) (img : Image) {i : Nat} {x : BitVec 64} (fit : i + 8 ≤ 24) (al : i % 8 = 0)
    (hold : Versions.wordView (memory s) (pool.base s + BitVec.ofNat 64 i) 8 x) :
    SpanAt (touch s m []) (pool.base s + BitVec.ofNat 64 i) 8 8 ∧ ReadOK s (entry img s m).V (pool.base s + BitVec.ofNat 64 i) 8 x :=
  ⟨fromStart (a.ptr.span (w := false) (by simp [regions]; exact .inl rfl) fit (by decide) al),
   readStart a.poolFar (entry_same img s m) fit (a.ptr.loadNow (.inl rfl) fit hold)⟩

/-! ## At the three calls -/
abbrev atAlloc (img : Image) (s : State) (m : header.Held) := path0.out img (initial s) (old m) (slot m 0)
abbrev atRenew (img : Image) (s : State) (m : header.Held) := path1.out img (initial s) (old m) (slot m 1)
abbrev atGive (img : Image) (s : State) (m : header.Held) := path3.out img (initial s) (old m) (slot m 2)
theorem base0 (img : Image) (s : State) (m : header.Held) (i : Nat) : baseOf (entry img s m).g (entry img s m).sp 0 + BitVec.ofNat 64 i = pool.base s + BitVec.ofNat 64 i :=
  congrArg (· + BitVec.ofNat 64 i) (entry_regs img s m).1
theorem wayAlloc (a : Facts E s own m) (l : Steps.resize.Loaded img plan E) (good : E.Safe) (det : CodeDet E.code) (nz : size s ≠ 0#64) (none : old m = 0#64) :
    RecordedContractN plan E (touch s m []) 11 (site img 0) (site img 25) (atSnap s (initial s)) (atSnap s (atAlloc img s m)) := by
  have c := wayIn a img
  obtain ⟨x0, x1, x2, _⟩ := entry_regs img s m
  have b : baseOf (path0.after23 img (initial s) (old m)).g (path0.after23 img (initial s) (old m)).sp 0 + BitVec.ofInt 64 0 = pool.base s + BitVec.ofNat 64 0 := by
    refine congrArg (· + BitVec.ofNat 64 0) ?_
    change ((entry img s m).g.setIfInBounds 1 _)[0] = _
    simp (disch := decide) only [Vector.getElem_setIfInBounds_ne]; exact x0
  have r := poolRead a img (i := 0) (x := slot m 0) (by decide) (by decide) ((a.ptr.holds (.inl rfl)).1 0 (by decide))
  refine path0.body (img := img) l good det s _ (initial s) (old m) (slot m 0) c.span0 c.stack0 c.perm0 c.span2 c.stack2 c.perm2 c.span6 c.perm6
    (by rw [show cbzIsZero 1 2 (path0.after6 img (initial s) (old m)).g = false from (CompareValue.cbzX _ 2#5 (by decide) x2).trans (decide_eq_false nz)]; rfl)
    ((CompareValue.cbzX _ 1#5 (by decide) x1).trans (decide_eq_true none)) ?_ ?_
  · rw [b]; exact r.1
  · rw [b]; exact r.2
theorem wayRenew (a : Facts E s own m) (l : Steps.resize.Loaded img plan E) (good : E.Safe) (det : CodeDet E.code) (nz : size s ≠ 0#64) (some : old m ≠ 0#64) :
    RecordedContractN plan E (touch s m []) 10 (site img 0) (site img 15) (atSnap s (initial s)) (atSnap s (atRenew img s m)) := by
  have c := wayIn a img
  obtain ⟨x0, x1, x2, _⟩ := entry_regs img s m
  have r := poolRead a img (i := 8) (x := slot m 1) (by decide) (by decide) ((a.ptr.holds (.inl rfl)).2.1 0 (by decide))
  refine path1.body (img := img) l good det s _ (initial s) (old m) (slot m 1) c.span0 c.stack0 c.perm0 c.span2 c.stack2 c.perm2 c.span6 c.perm6
    (by rw [show cbzIsZero 1 2 (path1.after6 img (initial s) (old m)).g = false from (CompareValue.cbzX _ 2#5 (by decide) x2).trans (decide_eq_false nz)]; rfl)
    ((CompareValue.cbzX _ 1#5 (by decide) x1).trans (decide_eq_false some)) ?_ ?_
  · exact (base0 img s m 8).symm ▸ r.1
  · exact (base0 img s m 8).symm ▸ r.2
theorem wayGive (a : Facts E s own m) (l : Steps.resize.Loaded img plan E) (good : E.Safe) (det : CodeDet E.code) (zero : size s = 0#64) (some : old m ≠ 0#64) :
    RecordedContractN plan E (touch s m []) 10 (site img 0) (site img 10) (atSnap s (initial s)) (atSnap s (atGive img s m)) := by
  have c := wayIn a img
  obtain ⟨x0, x1, x2, _⟩ := entry_regs img s m
  have r := poolRead a img (i := 16) (x := slot m 2) (by decide) (by decide) ((a.ptr.holds (.inl rfl)).2.2.1 0 (by decide))
  refine path3.body (img := img) l good det s _ (initial s) (old m) (slot m 2) c.span0 c.stack0 c.perm0 c.span2 c.stack2 c.perm2 c.span6 c.perm6
    (by rw [show cbzIsZero 1 2 (path3.after6 img (initial s) (old m)).g = true from (CompareValue.cbzX _ 2#5 (by decide) x2).trans (decide_eq_true zero)]; rfl)
    ((CompareValue.cbzX _ 1#5 (by decide) x1).trans (decide_eq_false some)) ?_ ?_
  · exact (base0 img s m 16).symm ▸ r.1
  · exact (base0 img s m 16).symm ▸ r.2
theorem wayNone (a : Facts E s own m) (l : Steps.resize.Loaded img plan E) (good : E.Safe) (det : CodeDet E.code) (zero : size s = 0#64) (none : old m = 0#64) :
    RecordedContractN plan E (touch s m []) 9 (site img 0) (site img 11) (atSnap s (initial s)) (atSnap s (path2.out img (initial s) (old m))) := by
  have c := wayIn a img
  obtain ⟨x0, x1, x2, _⟩ := entry_regs img s m
  exact path2.body (img := img) l good det s _ (initial s) (old m) c.span0 c.stack0 c.perm0 c.span2 c.stack2 c.perm2 c.span6 c.perm6
    (by rw [show cbzIsZero 1 2 (path2.after6 img (initial s) (old m)).g = true from (CompareValue.cbzX _ 2#5 (by decide) x2).trans (decide_eq_true zero)]; rfl)
    ((CompareValue.cbzX _ 1#5 (by decide) x1).trans (decide_eq_true none))
end OpenDoor.resize
end
