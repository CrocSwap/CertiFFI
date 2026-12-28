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
/-- A value remembered on the function's own stack. -/
inductive SlotVal where
  | x (v : BitVec 64)
  | w (v : BitVec 32)
  | h (v : BitVec 16)
  | b (v : BitVec 8)

instance : Coe (BitVec 64) SlotVal := ⟨SlotVal.x⟩

/-- Size in bytes. -/
def SlotVal.bytes : SlotVal → Nat
  | .x _ => 8
  | .w _ => 4
  | .h _ => 2
  | .b _ => 1

def SlotVal.value : (z : SlotVal) → BitVec (z.bytes * 8)
  | .x v => v
  | .w v => v
  | .h v => v
  | .b v => v

/-- Stack offsets from the lowest lent byte, newest first. -/
abbrev Slots := List (Nat × SlotVal)

def Saves (s : State) (N : Nat) (fr : Slots) (V : Bytes) : Prop :=
  ∀ p ∈ fr,
    p.1 + p.2.bytes ≤ N ∧
    Saved.Spill V (below s N + BitVec.ofNat 64 p.1) p.2.bytes p.2.value

/-- The new write misses every place still being remembered. -/
abbrev SlotFree (fr : Slots) (k n : Nat) : Prop :=
  (fr.all fun q =>
    decide (q.1 + q.2.bytes ≤ k ∨ k + n ≤ q.1)) = true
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

/-- Preserve every old spill outside the write, using its own width. -/
private theorem Saves.afterStore (h : Saves s N fr V) (bound : N ≤ 2^55) {j size : Nat} {p : BitVec 64}
    (fit : j + size ≤ N) (free : SlotFree fr j size) (at_ : p = below s N + BitVec.ofNat 64 j)
    (f : Nat → BitVec 8) : Saves s N fr (patch V p size f) := by
  subst at_
  rintro ⟨k, z⟩ hq
  have away : k + z.bytes ≤ j ∨ j + size ≤ k := of_decide_eq_true (List.all_eq_true.mp free _ hq)
  obtain ⟨le, old⟩ := h _ hq
  change k + z.bytes ≤ N at le
  refine ⟨le, old.carry ?_⟩
  intro i hi
  change i < z.bytes at hi
  apply Versions.Effect.ofPatch V _ size f
  let b := below s N
  have eq : b + BitVec.ofNat 64 k + BitVec.ofNat 64 i - (b + BitVec.ofNat 64 j) =
      BitVec.ofNat 64 (k + i) - BitVec.ofNat 64 j := by
    rw [← BitVec.sub_sub, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm b, BitVec.add_sub_cancel]
  rw [eq, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- `str x, [sp, #k]` into a new place of the stack. -/
theorem Now.push (now : Now s T (stackObj s N :: os) V) (room : StackGiven N E s) (saves : Saves s N fr V) {p : BitVec 64} {k : Nat}
    (at_ : p = below s N + BitVec.ofNat 64 k) (fit : k + 8 ≤ N) (lane : k % 8 = 0)
    (free : SlotFree fr k 8) {d x : BitVec (8 * 8)} (data : d = x) :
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
    · exact saves.afterStore n fit free at_ _ q hq
/-- `stp x, y, [sp, #k]` into new places of the stack. -/
theorem Now.pushTwo (now : Now s T (stackObj s N :: os) V) (room : StackGiven N E s) (saves : Saves s N fr V) {p : BitVec 64} {k k' al : Nat}
    (at_ : p = below s N + BitVec.ofNat 64 k) (next : k' = k + 8) (fit : k + 16 ≤ N) (lane : k % al = 0) (unit : 16 % al = 0)
    (free : SlotFree fr k 16) {d : BitVec (16 * 8)} {x y : BitVec 64} (data : d = IsaWitness.Release.Export.SvebM1b.pair16 x y) :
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
    · refine ⟨by show k + 8 ≤ N; omega, fun i (hi : i < 8) => (all i (by omega)).trans (congrArg some ?_)⟩
      have := byte_in (o := 0) _ x (WriteGen.two_x_lo x y) i (by omega)
      rwa [Nat.zero_add] at this
    rcases List.mem_cons.mp hq with rfl | hq
    · refine ⟨by show k + 8 + 8 ≤ N; omega, fun i (hi : i < 8) => ?_⟩
      have h := all (8 + i) (by omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h
      show patch V _ 16 _ (below s N + BitVec.ofNat 64 (k + 8) + BitVec.ofNat 64 i) = _
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      exact h.trans (congrArg some (byte_in (o := 8) _ y (WriteGen.two_x_hi x y) i (by omega)))
    · exact saves.afterStore n fit free rfl _ q hq
/-- `str w, [sp, #k]` into a new place of the stack. -/
theorem Now.pushW (now : Now s T (stackObj s N :: os) V) (room : StackGiven N E s) (saves : Saves s N fr V) {p : BitVec 64} {k : Nat}
    (at_ : p = below s N + BitVec.ofNat 64 k) (fit : k + 4 ≤ N) (lane : k % 4 = 0)
    (free : SlotFree fr k 4) {d x : BitVec (4 * 8)} (data : d = x) :
    SpanAt (InAreas T) p 4 4 ∧ WriteNormalOK E s p 4 ∧ Now s T (stackObj s N :: os) (patch V p 4 fun j => d.extractLsb' (8 * j) 8) ∧
      Saves s N ((k, .w x) :: fr) (patch V p 4 fun j => d.extractLsb' (8 * j) 8) := by
  subst data
  obtain ⟨span, write⟩ := FrameSlots.grantAt room.bytes k 4 4 fit lane (by decide) at_
  have n := small room
  refine ⟨in_stack now span, write, ?_, ?_⟩
  · subst at_
    exact now.store (i := 0) (o := stackObj s N) (o' := stackObj s N) rfl rfl rfl fit (Versions.Effect.ofWord V _ 4 d) trivial
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨fit, by subst at_; exact Saved.Spill.store V _ 4 d (by decide)⟩
    · exact saves.afterStore n fit free at_ _ q hq
/-- `stp w, w, [sp, #k]` into new places of the stack. -/
theorem Now.pushTwoW (now : Now s T (stackObj s N :: os) V) (room : StackGiven N E s) (saves : Saves s N fr V) {p : BitVec 64} {k k' : Nat}
    (at_ : p = below s N + BitVec.ofNat 64 k) (next : k' = k + 4) (fit : k + 8 ≤ N) (lane : k % 4 = 0)
    (free : SlotFree fr k 8) {d : BitVec (8 * 8)} {x y : BitVec 32} (data : d = Pair32.pair8 x y) :
    SpanAt (InAreas T) p 8 4 ∧ WriteNormalOK E s p 8 ∧ Now s T (stackObj s N :: os) (patch V p 8 fun j => d.extractLsb' (8 * j) 8) ∧
      Saves s N ((k, .w x) :: (k', .w y) :: fr) (patch V p 8 fun j => d.extractLsb' (8 * j) 8) := by
  subst data next
  obtain ⟨span, write⟩ := FrameSlots.grantAt room.bytes k 8 4 fit lane (by decide) at_
  have n := small room
  have all := Saved.Spill.store V p 8 (Pair32.pair8 x y) (by decide)
  refine ⟨in_stack now span, write, ?_, ?_⟩
  · subst at_
    exact now.store (i := 0) (o := stackObj s N) (o' := stackObj s N) rfl rfl rfl fit (Versions.Effect.ofWord V _ 8 _) trivial
  · subst at_
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · refine ⟨by show k + 4 ≤ N; omega, fun i (hi : i < 4) => (all i (by omega)).trans (congrArg some ?_)⟩
      have := byte_in (o := 0) _ x (WriteGen.two_w_lo x y) i (by omega)
      rwa [Nat.zero_add] at this
    rcases List.mem_cons.mp hq with rfl | hq
    · refine ⟨by show k + 4 + 4 ≤ N; omega, fun i (hi : i < 4) => ?_⟩
      have h := all (4 + i) (by omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h
      show patch V _ 8 _ (below s N + BitVec.ofNat 64 (k + 4) + BitVec.ofNat 64 i) = _
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      exact h.trans (congrArg some (byte_in (o := 4) _ y (WriteGen.two_w_hi x y) i (by omega)))
    · exact saves.afterStore n fit free rfl _ q hq
/-- `strh w, [sp, #k]` into a new place of the stack. -/
theorem Now.pushH (now : Now s T (stackObj s N :: os) V) (room : StackGiven N E s) (saves : Saves s N fr V) {p : BitVec 64} {k : Nat}
    (at_ : p = below s N + BitVec.ofNat 64 k) (fit : k + 2 ≤ N) (lane : k % 2 = 0)
    (free : SlotFree fr k 2) {d x : BitVec (2 * 8)} (data : d = x) :
    SpanAt (InAreas T) p 2 2 ∧ WriteNormalOK E s p 2 ∧ Now s T (stackObj s N :: os) (patch V p 2 fun j => d.extractLsb' (8 * j) 8) ∧
      Saves s N ((k, .h x) :: fr) (patch V p 2 fun j => d.extractLsb' (8 * j) 8) := by
  subst data
  obtain ⟨span, write⟩ := FrameSlots.grantAt room.bytes k 2 2 fit lane (by decide) at_
  have n := small room
  refine ⟨in_stack now span, write, ?_, ?_⟩
  · subst at_
    exact now.store (i := 0) (o := stackObj s N) (o' := stackObj s N) rfl rfl rfl fit (Versions.Effect.ofWord V _ 2 d) trivial
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨fit, by subst at_; exact Saved.Spill.store V _ 2 d (by decide)⟩
    · exact saves.afterStore n fit free at_ _ q hq
/-- `strb w, [sp, #k]` into a new place of the stack. -/
theorem Now.pushB (now : Now s T (stackObj s N :: os) V) (room : StackGiven N E s) (saves : Saves s N fr V) {p : BitVec 64} {k : Nat}
    (at_ : p = below s N + BitVec.ofNat 64 k) (fit : k + 1 ≤ N) (lane : k % 1 = 0)
    (free : SlotFree fr k 1) {d x : BitVec (1 * 8)} (data : d = x) :
    SpanAt (InAreas T) p 1 1 ∧ WriteNormalOK E s p 1 ∧ Now s T (stackObj s N :: os) (patch V p 1 fun j => d.extractLsb' (8 * j) 8) ∧
      Saves s N ((k, .b x) :: fr) (patch V p 1 fun j => d.extractLsb' (8 * j) 8) := by
  subst data
  obtain ⟨span, write⟩ := FrameSlots.grantAt room.bytes k 1 1 fit lane (by decide) at_
  have n := small room
  refine ⟨in_stack now span, write, ?_, ?_⟩
  · subst at_
    exact now.store (i := 0) (o := stackObj s N) (o' := stackObj s N) rfl rfl rfl fit (Versions.Effect.ofWord V _ 1 d) trivial
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨fit, by subst at_; exact Saved.Spill.store V _ 1 d (by decide)⟩
    · exact saves.afterStore n fit free at_ _ q hq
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
/-- `ldr w, [sp, #k]`: place number `i` of those written. -/
theorem Now.popW (now : Now s T (stackObj s N :: os) V) (room : StackGiven N E s) (saves : Saves s N fr V) {p : BitVec 64} {k : Nat}
    (at_ : p = below s N + BitVec.ofNat 64 k) (lane : k % 4 = 0) (i : Nat) {x : BitVec 32} (there : fr[i]? = some (k, .w x)) :
    SpanAt (InAreas T) p 4 4 ∧ ReadOK s V p 4 x := by
  have h := saves _ (List.mem_of_getElem? there)
  obtain ⟨span, wr⟩ := FrameSlots.grantAt room.bytes k 4 4 h.1 lane (by decide) at_
  subst at_
  exact ⟨in_stack now span, Saved.Spill.read h.2 wr.normal wr.access.low⟩
/-- `ldp w, w, [sp, #k]`: places number `i` and `j`. -/
theorem Now.popTwoW (now : Now s T (stackObj s N :: os) V) (room : StackGiven N E s) (saves : Saves s N fr V) {p : BitVec 64} {k k' : Nat}
    (at_ : p = below s N + BitVec.ofNat 64 k) (next : k' = k + 4) (lane : k % 4 = 0) (i j : Nat) {x y : BitVec 32}
    (lo : fr[i]? = some (k, .w x)) (hi : fr[j]? = some (k', .w y)) :
    SpanAt (InAreas T) p 8 4 ∧ ReadOK s V p 8 (Pair32.pair8 x y) := by
  subst next
  have a := saves _ (List.mem_of_getElem? lo)
  have b := saves _ (List.mem_of_getElem? hi)
  have fit : k + 8 ≤ N := b.1
  obtain ⟨span, wr⟩ := FrameSlots.grantAt room.bytes k 8 4 fit lane (by decide) at_
  subst at_
  refine ⟨in_stack now span, ?_, wr.normal, wr.access.low⟩
  exact two_words (x := x) (y := y) a.2 (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact b.2)
/-- `ldrh w, [sp, #k]`: place number `i` of those written. -/
theorem Now.popH (now : Now s T (stackObj s N :: os) V) (room : StackGiven N E s) (saves : Saves s N fr V) {p : BitVec 64} {k : Nat}
    (at_ : p = below s N + BitVec.ofNat 64 k) (lane : k % 2 = 0) (i : Nat) {x : BitVec 16} (there : fr[i]? = some (k, .h x)) :
    SpanAt (InAreas T) p 2 2 ∧ ReadOK s V p 2 x := by
  have h := saves _ (List.mem_of_getElem? there)
  obtain ⟨span, wr⟩ := FrameSlots.grantAt room.bytes k 2 2 h.1 lane (by decide) at_
  subst at_
  exact ⟨in_stack now span, Saved.Spill.read h.2 wr.normal wr.access.low⟩
/-- `ldrb w, [sp, #k]`: place number `i` of those written. -/
theorem Now.popB (now : Now s T (stackObj s N :: os) V) (room : StackGiven N E s) (saves : Saves s N fr V) {p : BitVec 64} {k : Nat}
    (at_ : p = below s N + BitVec.ofNat 64 k) (lane : k % 1 = 0) (i : Nat) {x : BitVec 8} (there : fr[i]? = some (k, .b x)) :
    SpanAt (InAreas T) p 1 1 ∧ ReadOK s V p 1 x := by
  have h := saves _ (List.mem_of_getElem? there)
  obtain ⟨span, wr⟩ := FrameSlots.grantAt room.bytes k 1 1 h.1 lane (by decide) at_
  subst at_
  exact ⟨in_stack now span, Saved.Spill.read h.2 wr.normal wr.access.low⟩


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

/-- An `outStruct` (or `rwStruct`) of the caller for a callee's `outStruct` (no read permission needed). -/
theorem Hand.fill (enter : Entry E target pc s out v) {y0 y : Contents b.parts} {ws : List WrittenField}
    (g : BlockGiven b E s y0) (w : b.use.writes = true)
    (small : r < 31) (ne : r ≠ 30) (reg_ : out.g[r] = b.base s) :
    Hand (only E fs next) v ⟨.reg r, b.size, b.align, b.parts, .fill, false, false⟩ y (fillObj s b ws) := by
  have at' : (Place.reg r).address v = b.base s := handed_at enter small ne reg_
  have bw : b.use ≠ .read := fun h => by rw [h] at w; exact absurd w (by decide)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · show (Place.reg r).address v ≠ 0; rw [at']; exact g.some
  · show ((Place.reg r).address v).toNat + b.size ≤ 2^55; rw [at']; exact g.low
  · show ((Place.reg r).address v).toNat % b.align = 0; rw [at']; exact g.aligned
  · rintro (h | h) <;> cases h
  · intro _; show Access.WriteGrant (only E fs next) v ((Place.reg r).address v) b.size
    rw [at']; exact writeGrantAt enter (g.write bw)
  · intro _; exact w
  · intro q h; dsimp only [Block.base, OrNull.option, Option.isSome] at h; rwa [at'] at h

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
    have old : BlockHolds s (Joint.frame (N - K) [⟨p.1 - K, p.2.bytes, 1, []⟩]) out.V ((#v[p.2.value], ()) : Contents [⟨p.1 - K, p.2.bytes, 1, []⟩]) :=
      ⟨⟨fun i hi => by obtain rfl : i = 0 := by simpa using hi
                       exact slot, trivial⟩, fun no => nomatch no⟩
    have new := frame_ [⟨p.1 - K, p.2.bytes, 1, []⟩] _ (fun q hq => by cases List.mem_singleton.mp hq; show p.1 - K + p.2.bytes * 1 ≤ N - K; omega) old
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

/-- After a callee writes a caller's `outStruct` `b`, its fields hold `y` and its padding is still kept. -/
theorem written_fill {use : Use} {y : Contents b.parts} {ws : List WrittenField}
    (enter : Entry E target pc s out v) (old : FillHolds s b ws out.V)
    (after : WrittenBlock v ⟨.reg r, b.size, b.align, b.parts, use, false, false⟩ V y)
    (eq : ∀ q, Untagged q → w.V q = V q)
    (low : (b.base s).toNat + b.size ≤ 2^55) (inside : Inside b.size b.parts)
    (small : r < 31) (ne : r ≠ 30) (reg_ : out.g[r] = b.base s) :
    Holds w.V (b.base s) b.parts y ∧ FillHolds s b [] w.V := by
  obtain ⟨fields, padding⟩ := wrote enter after eq (handed_at enter small ne reg_) low inside rfl
  exact ⟨fields, ⟨fun tight j hj pad => (padding j hj pad).trans (old.1 tight j hj pad), fun _ h => nomatch h⟩⟩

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

/-! ## 6. Local structs on the caller's stack -/
section LocalCall

/-- Where one struct of the callee lies in the caller: caller object `m` of `os`, or bytes `[k, k + b.size)` of the caller's lent stack. -/
inductive Owner where
  | obj (m : Nat)
  | stack (k : Nat)
  deriving DecidableEq

theorem Saves.cons {fr : Slots} (h : Saves s N fr V) {k : Nat} {z : SlotVal}
    (fit : k + z.bytes ≤ N) (val : Saved.Spill V (below s N + BitVec.ofNat 64 k) z.bytes z.value) :
    Saves s N ((k, z) :: fr) V := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨fit, val⟩
  · exact h p hp

theorem Saves.fieldX {fr : Slots} (h : Saves s N fr V) {k off m : Nat} (sum : k + off = m) (i : Nat) {x : BitVec 64}
    (there : fr[i]? = some (m, .x x)) :
    Versions.wordView V (below s N + BitVec.ofNat 64 k + BitVec.ofNat 64 off) 8 x := by
  subst sum
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (h _ (List.mem_of_getElem? there)).2

theorem Saves.fieldW {fr : Slots} (h : Saves s N fr V) {k off m : Nat} (sum : k + off = m) (i : Nat) {x : BitVec 32}
    (there : fr[i]? = some (m, .w x)) :
    Versions.wordView V (below s N + BitVec.ofNat 64 k + BitVec.ofNat 64 off) 4 x := by
  subst sum
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (h _ (List.mem_of_getElem? there)).2

theorem Saves.fieldH {fr : Slots} (h : Saves s N fr V) {k off m : Nat} (sum : k + off = m) (i : Nat) {x : BitVec 16}
    (there : fr[i]? = some (m, .h x)) :
    Versions.wordView V (below s N + BitVec.ofNat 64 k + BitVec.ofNat 64 off) 2 x := by
  subst sum
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (h _ (List.mem_of_getElem? there)).2

theorem Saves.fieldB {fr : Slots} (h : Saves s N fr V) {k off m : Nat} (sum : k + off = m) (i : Nat) {x : BitVec 8}
    (there : fr[i]? = some (m, .b x)) :
    Versions.wordView V (below s N + BitVec.ofNat 64 k + BitVec.ofNat 64 off) 1 x := by
  subst sum
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (h _ (List.mem_of_getElem? there)).2

theorem Saves.partX {fr : Slots} (h : Saves s N fr V) {k off m : Nat} (sum : k + off = m) (i : Nat) {x : BitVec 64}
    (there : fr[i]? = some (m, .x x)) :
    ∀ j (hj : j < 1), Versions.wordView V (below s N + BitVec.ofNat 64 k + BitVec.ofNat 64 (off + 8 * j)) 8 (#v[x])[j] := by
  intro j hj
  obtain rfl : j = 0 := by omega
  simpa using h.fieldX sum i there

theorem Saves.partW {fr : Slots} (h : Saves s N fr V) {k off m : Nat} (sum : k + off = m) (i : Nat) {x : BitVec 32}
    (there : fr[i]? = some (m, .w x)) :
    ∀ j (hj : j < 1), Versions.wordView V (below s N + BitVec.ofNat 64 k + BitVec.ofNat 64 (off + 4 * j)) 4 (#v[x])[j] := by
  intro j hj
  obtain rfl : j = 0 := by omega
  simpa using h.fieldW sum i there

theorem Saves.partH {fr : Slots} (h : Saves s N fr V) {k off m : Nat} (sum : k + off = m) (i : Nat) {x : BitVec 16}
    (there : fr[i]? = some (m, .h x)) :
    ∀ j (hj : j < 1), Versions.wordView V (below s N + BitVec.ofNat 64 k + BitVec.ofNat 64 (off + 2 * j)) 2 (#v[x])[j] := by
  intro j hj
  obtain rfl : j = 0 := by omega
  simpa using h.fieldH sum i there

theorem Saves.partB {fr : Slots} (h : Saves s N fr V) {k off m : Nat} (sum : k + off = m) (i : Nat) {x : BitVec 8}
    (there : fr[i]? = some (m, .b x)) :
    ∀ j (hj : j < 1), Versions.wordView V (below s N + BitVec.ofNat 64 k + BitVec.ofNat 64 (off + 1 * j)) 1 (#v[x])[j] := by
  intro j hj
  obtain rfl : j = 0 := by omega
  simpa using h.fieldB sum i there

theorem local_spill {k off m size : Nat} {x : BitVec (size * 8)} (sum : k + off = m)
    (h : Versions.wordView V (below s N + BitVec.ofNat 64 k + BitVec.ofNat 64 off) size x) :
    Saved.Spill V (below s N + BitVec.ofNat 64 m) size x := by
  subst sum
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h

theorem Saves.addX {fr : Slots} (h : Saves s N fr V) {k off m : Nat} {x : BitVec 64}
    (sum : k + off = m) (fit : m + 8 ≤ N)
    (val : Versions.wordView V (below s N + BitVec.ofNat 64 k + BitVec.ofNat 64 off) 8 x) :
    Saves s N ((m, .x x) :: fr) V :=
  h.cons (z := .x x) fit (local_spill sum val)

theorem Saves.addW {fr : Slots} (h : Saves s N fr V) {k off m : Nat} {x : BitVec 32}
    (sum : k + off = m) (fit : m + 4 ≤ N)
    (val : Versions.wordView V (below s N + BitVec.ofNat 64 k + BitVec.ofNat 64 off) 4 x) :
    Saves s N ((m, .w x) :: fr) V :=
  h.cons (z := .w x) fit (local_spill sum val)

theorem Saves.addH {fr : Slots} (h : Saves s N fr V) {k off m : Nat} {x : BitVec 16}
    (sum : k + off = m) (fit : m + 2 ≤ N)
    (val : Versions.wordView V (below s N + BitVec.ofNat 64 k + BitVec.ofNat 64 off) 2 x) :
    Saves s N ((m, .h x) :: fr) V :=
  h.cons (z := .h x) fit (local_spill sum val)

theorem Saves.addB {fr : Slots} (h : Saves s N fr V) {k off m : Nat} {x : BitVec 8}
    (sum : k + off = m) (fit : m + 1 ≤ N)
    (val : Versions.wordView V (below s N + BitVec.ofNat 64 k + BitVec.ofNat 64 off) 1 x) :
    Saves s N ((m, .b x) :: fr) V :=
  h.cons (z := .b x) fit (local_spill sum val)

theorem present_of_holds {p : BitVec 64} {size : Nat} {ps : List Part} {x : Contents ps}
    (h : Holds V p ps x)
    (cov : (List.range size).all (fun j => ps.any fun q => decide (q.offset ≤ j ∧ j < q.offset + q.size * q.count)) = true) :
    ∀ j < size, (V (p + BitVec.ofNat 64 j)).isSome := by
  intro j hj
  have h1 := List.all_eq_true.mp cov j (List.mem_range.mpr hj)
  obtain ⟨q, hq, h2⟩ := List.any_eq_true.mp h1
  have ⟨lo, hi⟩ := of_decide_eq_true h2
  exact holdsPresent ps x h j ⟨q, hq, lo, hi⟩

theorem present_of_saves {fr : Slots} (h : Saves s N fr V) {k size : Nat}
    (cov : (List.range size).all (fun j => fr.any fun q => decide (q.1 ≤ k + j ∧ k + j < q.1 + q.2.bytes)) = true) :
    ∀ j < size, (V (below s N + BitVec.ofNat 64 k + BitVec.ofNat 64 j)).isSome := by
  intro j hj
  have h1 := List.all_eq_true.mp cov j (List.mem_range.mpr hj)
  obtain ⟨q, hq, h2⟩ := List.any_eq_true.mp h1
  have ⟨lo, hi⟩ := of_decide_eq_true h2
  have byte := (h q hq).2 (k + j - q.1) (by omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at byte ⊢
  rw [show q.1 + (k + j - q.1) = k + j by omega] at byte
  rw [byte]
  rfl

private theorem handStack {target pc : BitVec 64} {out : StateSnap} {fs : List Code} {next : BitVec 64} {r : Nat}
    (enter : Entry E target pc s out v) (room : StackGiven N E s)
    {c : Block} {y : Contents c.parts} {k : Nat}
    (place : c.place = .reg r) (small : r < 31) (ne : r ≠ 30)
    (reg_ : out.g[r] = below s N + BitVec.ofNat 64 k)
    (pos : 0 < k) (fit : k + c.size ≤ N) (lane : k % c.align = 0) (unit : 16 % c.align = 0)
    (inside : Inside c.size c.parts) (free : ∀ p ∈ c.parts, p.valid = [])
    (read : c.use = .read ∨ c.use = .update →
      (∀ j < c.size, (out.V (below s N + BitVec.ofNat 64 k + BitVec.ofNat 64 j)).isSome) ∧
      Holds out.V (below s N + BitVec.ofNat 64 k) c.parts y) :
    BlockGiven c (only E fs next) v y ∧
      Within ⟨c.use.writes, c.base v, c.size⟩ (stackObj s N).area := by
  have at' : c.base v = below s N + BitVec.ofNat 64 k := by
    rw [Block.base, place]
    exact handed_at enter small ne reg_
  have hblow : (below s N).toNat + N ≤ 2^55 := stack_low room
  have baseNat : (below s N + BitVec.ofNat 64 k).toNat = (below s N).toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have normal_s : Access.Normal s (below s N + BitVec.ofNat 64 k) c.size :=
    ⟨by omega, fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact room.bytes.normal (k + j) (by omega)⟩
  have write_s : Access.WriteGrant E s (below s N + BitVec.ofNat 64 k) c.size :=
    ⟨normal_s,
     fun j hj => by
       rw [BitVec.add_assoc, ← BitVec.ofNat_add]
       exact room.bytes.byte (k + j) (by omega),
     fun q hq => room.bytes.inW q (inFoot_sub_window fit hq)⟩
  have al_s : (below s N + BitVec.ofNat 64 k).toNat % c.align = 0 :=
    (FrameSlots.grantAt room.bytes k c.size c.align fit lane unit rfl).1.aligned
  constructor
  · refine ⟨?_, ?_, ?_, fun hr => ?_, fun _ => ?_⟩
    · rw [at']
      intro zero
      have e := congrArg BitVec.toNat zero
      rw [baseNat] at e
      change _ = 0 at e
      omega
    · rw [at', baseNat]; omega
    · rw [at']; exact al_s
    · obtain ⟨there, holds⟩ := read hr
      rw [at']
      exact ⟨grantAt enter normal_s there, holdsAt enter (by omega) c.parts y inside holds, valid_free _ free _⟩
    · rw [at']; exact writeGrantAt enter write_s
  · refine ⟨fun _ => rfl, fun q hq => ?_⟩
    rw [at'] at hq
    obtain ⟨j, hj, rfl⟩ := hq
    dsimp only [stackObj] at hj ⊢
    refine ⟨k + j, by omega, ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A local struct on the caller's stack for a callee that takes no NULL. -/
theorem Hand.onStack {target pc : BitVec 64} {out : StateSnap} {fs : List Code} {next : BitVec 64} {r : Nat}
    (c : Block) (enter : Entry E target pc s out v) (room : StackGiven N E s)
    {y : Contents c.parts} {k : Nat}
    (small : r < 31) (ne : r ≠ 30) (reg_ : out.g[r] = below s N + BitVec.ofNat 64 k)
    (pos : 0 < k) (fit : k + c.size ≤ N) (lane : k % c.align = 0) (unit : 16 % c.align = 0)
    (inside : Inside c.size c.parts) (free : ∀ p ∈ c.parts, p.valid = [])
    (read : c.use = .read ∨ c.use = .update →
      (∀ j < c.size, (out.V (below s N + BitVec.ofNat 64 k + BitVec.ofNat 64 j)).isSome) ∧
      Holds out.V (below s N + BitVec.ofNat 64 k) c.parts y) :
    Hand (only E fs next) v ⟨.reg r, c.size, c.align, c.parts, c.use, false, false⟩ y (stackObj s N) :=
  have h := handStack (fs := fs) (next := next) (c := ⟨.reg r, c.size, c.align, c.parts, c.use, false, false⟩)
    enter room rfl small ne reg_ pos fit lane unit inside free read
  ⟨h.1, h.2⟩

/-- The same for a callee that would also take NULL. -/
theorem Hand.onStackSome {target pc : BitVec 64} {out : StateSnap} {fs : List Code} {next : BitVec 64} {r : Nat}
    (c : Block) (enter : Entry E target pc s out v) (room : StackGiven N E s)
    {y : Contents c.parts} {k : Nat}
    (small : r < 31) (ne : r ≠ 30) (reg_ : out.g[r] = below s N + BitVec.ofNat 64 k)
    (pos : 0 < k) (fit : k + c.size ≤ N) (lane : k % c.align = 0) (unit : 16 % c.align = 0)
    (inside : Inside c.size c.parts) (free : ∀ p ∈ c.parts, p.valid = [])
    (read : c.use = .read ∨ c.use = .update →
      (∀ j < c.size, (out.V (below s N + BitVec.ofNat 64 k + BitVec.ofNat 64 j)).isSome) ∧
      Holds out.V (below s N + BitVec.ofNat 64 k) c.parts y) :
    Hand (only E fs next) v ⟨.reg r, c.size, c.align, c.parts, c.use, true, false⟩ (Option.some y) (stackObj s N) :=
  have h := handStack (fs := fs) (next := next) (c := ⟨.reg r, c.size, c.align, c.parts, c.use, true, false⟩)
    enter room rfl small ne reg_ pos fit lane unit inside free read
  ⟨h.1, h.2⟩

/-- What a written local struct holds in the caller's next snapshot, in the callee's fields. -/
theorem written_local {w : StateSnap} {c : Block} {y : Contents c.parts} {k : Nat}
    (after : WrittenBlock v c V y) (eq : ∀ q, Untagged q → w.V q = V q)
    (at' : c.base v = below s N + BitVec.ofNat 64 k) (room : StackGiven N E s)
    (fit : k + c.size ≤ N) (inside : Inside c.size c.parts) :
    Holds w.V (below s N + BitVec.ofNat 64 k) c.parts y := by
  have low := stack_low room
  have baseNat : (below s N + BitVec.ofNat 64 k).toNat = (below s N).toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have fields := after.1
  rw [at'] at fields
  refine Holds.carry (size := c.size) (fun j hj => eq _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt ?_)) c.parts y inside fields
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, baseNat]; omega

/-- Every struct of the callee is either an object of `os` or a local struct on the caller's stack. -/
def PassedLocal (E' : Env) (s v : State) (N : Nat) (os : List Obj) : (bs : List Block) → Ins bs → List Owner → Prop
  | [], _, ps => ps = []
  | b :: bs, x, .obj m :: ps =>
      (∃ o, os[m]? = some o ∧ Hand E' v b x.1 o) ∧ PassedLocal E' s v N os bs x.2 ps
  | b :: bs, x, .stack k :: ps =>
      b.base v = below s N + BitVec.ofNat 64 k ∧ Hand E' v b x.1 (stackObj s N) ∧ PassedLocal E' s v N os bs x.2 ps
  | _ :: _, _, [] => False

theorem PassedLocal.all {E' : Env} : {bs : List Block} → {x : Ins bs} → {ps : List Owner} →
    PassedLocal E' s v N os bs x ps → All E' v bs x
  | [], _, _, _ => trivial
  | _ :: _, _, .obj _ :: _, h => ⟨h.1.choose_spec.2.given, h.2.all⟩
  | _ :: _, _, .stack _ :: _, h => ⟨h.2.1.given, h.2.2.all⟩
  | _ :: _, _, [], h => h.elim

theorem PassedLocal.length {E' : Env} : {bs : List Block} → {x : Ins bs} → {ps : List Owner} →
    PassedLocal E' s v N os bs x ps → (areas v bs x).length = ps.length
  | [], _, _, h => by cases h; rfl
  | _ :: _, _, .obj _ :: _, h => congrArg (· + 1) h.2.length
  | _ :: _, _, .stack _ :: _, h => congrArg (· + 1) h.2.2.length
  | _ :: _, _, [], h => h.elim

theorem PassedLocal.blocks_length {E' : Env} : {bs : List Block} → {x : Ins bs} → {ps : List Owner} →
    PassedLocal E' s v N os bs x ps → bs.length = ps.length
  | [], _, _, h => by cases h; rfl
  | _ :: _, _, .obj _ :: _, h => congrArg (· + 1) h.2.blocks_length
  | _ :: _, _, .stack _ :: _, h => congrArg (· + 1) h.2.2.blocks_length
  | _ :: _, _, [], h => h.elim

/-- Owner in `stackObj s N :: os` of each area of `calleeAreas`: 0 for stack and local structs, `m + 1` for `.obj m`. -/
def ownerOf (ps : List Owner) : Nat → Nat
  | 0 => 0
  | j + 1 => match ps[j]? with
    | some (.obj m) => m + 1
    | _ => 0

theorem PassedLocal.owned {E' : Env} : {bs : List Block} → {x : Ins bs} → {ps : List Owner} →
    PassedLocal E' s v N os bs x ps →
    ∀ j (hj : j < (areas v bs x).length),
      ∃ ho : ownerOf ps (j + 1) < (⟨true, below s N, N⟩ :: os.map Obj.area).length,
        Within (areas v bs x)[j] (⟨true, below s N, N⟩ :: os.map Obj.area)[ownerOf ps (j + 1)]
  | [], _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _ :: _, _, .obj m :: _, h, 0, _ => by
    obtain ⟨⟨o, there, hand⟩, _⟩ := h
    obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp there
    refine ⟨by simpa [ownerOf] using Nat.succ_lt_succ hi, ?_⟩
    have same : (⟨true, below s N, N⟩ :: os.map Obj.area)[m + 1]'(by simpa using Nat.succ_lt_succ hi) = o.area := by simp [e]
    have w := hand.within
    rw [← same] at w
    exact w
  | _ :: _, _, .stack _ :: _, h, 0, _ => by
    obtain ⟨_, hand, _⟩ := h
    exact ⟨Nat.succ_pos _, hand.within⟩
  | _ :: _, _, .obj _ :: _, h, j + 1, hj => h.2.owned j (Nat.lt_of_succ_lt_succ hj)
  | _ :: _, _, .stack _ :: _, h, j + 1, hj => h.2.2.owned j (Nat.lt_of_succ_lt_succ hj)
  | _ :: _, _, [], h, _, _ => h.elim

theorem PassedLocal.area_spec {E' : Env} : {bs : List Block} → {x : Ins bs} → {ps : List Owner} →
    PassedLocal E' s v N os bs x ps →
    ∀ j (hj : j < (areas v bs x).length),
      ∃ (hb : j < bs.length) (hp : j < ps.length),
        (areas v bs x)[j].written = bs[j].use.writes ∧
        (areas v bs x)[j].start = bs[j].base v ∧
        (areas v bs x)[j].size ≤ bs[j].size ∧
        (∀ k, ps[j] = .stack k → bs[j].base v = below s N + BitVec.ofNat 64 k)
  | [], _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | b :: _, x, .obj _ :: _, _, 0, _ =>
    ⟨Nat.succ_pos _, Nat.succ_pos _, rfl, rfl,
     by change (if (OrNull.option b.null x.1).isSome then b.size else 0) ≤ b.size; split <;> omega,
     fun _ h => nomatch h⟩
  | b :: _, x, .stack k :: _, h, 0, _ =>
    ⟨Nat.succ_pos _, Nat.succ_pos _, rfl, rfl,
     by change (if (OrNull.option b.null x.1).isSome then b.size else 0) ≤ b.size; split <;> omega,
     fun k' hk => by cases hk; exact h.1⟩
  | _ :: _, _, .obj _ :: _, h, j + 1, hj => by
    obtain ⟨hb, hp, w, st, sz, stk⟩ := h.2.area_spec j (Nat.lt_of_succ_lt_succ hj)
    exact ⟨Nat.succ_lt_succ hb, Nat.succ_lt_succ hp, w, st, sz, stk⟩
  | _ :: _, _, .stack _ :: _, h, j + 1, hj => by
    obtain ⟨hb, hp, w, st, sz, stk⟩ := h.2.2.area_spec j (Nat.lt_of_succ_lt_succ hj)
    exact ⟨Nat.succ_lt_succ hb, Nat.succ_lt_succ hp, w, st, sz, stk⟩
  | _ :: _, _, [], h, _, _ => h.elim

/-- Decidable separation check: each local lies in `[K, N)`, no caller object is handed twice, and no two locals overlap. -/
def OwnersApart (K N : Nat) (blocks : List Block) (ps : List Owner) : Bool :=
  let pairs := blocks.zip ps
  (pairs.all fun bp => match bp.2 with
    | .obj _ => true
    | .stack k => decide (K ≤ k ∧ k + bp.1.size ≤ N)) &&
  ((List.range pairs.length).all fun i =>
    (List.range pairs.length).all fun j =>
      if i < j then
        match pairs[i]?, pairs[j]? with
        | some (_, .obj m1), some (_, .obj m2) => m1 != m2
        | some (b1, .stack k1), some (b2, .stack k2) => decide (k1 + b1.size ≤ k2 ∨ k2 + b2.size ≤ k1)
        | _, _ => true
      else true)

private theorem stack_apart {p : BitVec 64} {N k1 s1 k2 s2 : Nat}
    (low : p.toNat + N ≤ 2^55) (f1 : k1 + s1 ≤ N) (f2 : k2 + s2 ≤ N)
    (sep : k1 + s1 ≤ k2 ∨ k2 + s2 ≤ k1) :
    Versions.Apart (p + BitVec.ofNat 64 k1) s1 (p + BitVec.ofNat 64 k2) s2 := by
  intro i hi
  have eq : p + BitVec.ofNat 64 k2 + BitVec.ofNat 64 i - (p + BitVec.ofNat 64 k1) =
      BitVec.ofNat 64 (k2 + i) - BitVec.ofNat 64 k1 := by
    rw [← BitVec.sub_sub, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm p, BitVec.add_sub_cancel]
  rw [eq, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem apart_shrink {p q : BitVec 64} {n m n' m' : Nat}
    (h : Versions.Apart p n q m) (hn : n' ≤ n) (hm : m' ≤ m) : Versions.Apart p n' q m' :=
  fun i hi => Nat.le_trans hn (h i (Nat.lt_of_lt_of_le hi hm))

/-- What stands after BL, callee, RET when some callee structs are local variables on the caller's stack. -/
structure ReturnedLocal (plan : AccessPlan) (E : Env) (s : State) (T : List Area) (N : Nat) (fr : Slots) (os : List Obj) (ps : List Owner)
    (blocks : List Block) (xs : Ins blocks) (out : StateSnap) (d v : State) (w : StateSnap) : Prop where
  reach : ∃ k, Run E k s d
  keepSlots : ∀ (is : List Nat) {fr' : Slots}, is.filterMap (fun i => fr[i]?) = fr' →
    (fr'.all fun q => (blocks.zip ps).all fun bp =>
      match bp.2 with
      | .obj _ => true
      | .stack k => !bp.1.use.writes || decide (q.1 + q.2.bytes ≤ k ∨ k + bp.1.size ≤ q.1)) = true →
    Saves s N fr' w.V
  same : ∀ m o, os[m]? = some o → ((blocks.zip ps).all fun bp => bp.2 != .obj m || !bp.1.use.writes) = true → o.holds w.V
  whole : ∀ os' : List Obj, os'.map Obj.area = os.map Obj.area → (∀ o ∈ os', o.holds w.V) → Now s T (stackObj s N :: os') w.V

/-- The general form of `Now.callLocal`: how the call runs is the premise `runs`, so that it serves unsigned and signed calls. -/
theorem Now.callLocalFrom {plan : AccessPlan} {target pc next : BitVec 64} {fs : List Code} {Went : Nat → State → Prop} {K most kept : Nat}
    {out : StateSnap} {fr : Slots}
    {blocks : List Block} {inputs : List RegBits} {free18 : Bool} {answer : Answer} {results : List RegBits}
    {allowed : State → Ins blocks → Rows [] → Prop} {stack : State → Ins blocks → Rows [] → Nat}
    {value : State → Ins blocks → Rows [] → answer.Value × Outs blocks × Results []}
    (now : Now s T (stackObj s N :: os) out.V) (room : StackGiven N E s) (slots : Saves s N fr out.V)
    (ran : ∀ n d, Went n d → ∃ k, Run E k s d)
    (sp : out.sp = below s N + BitVec.ofNat 64 K) (high : (fr.all fun q => decide (K ≤ q.1)) = true)
    (sizes : most ≤ K ∧ K ≤ N ∧ K % 16 = 0 ∧ N % 16 = 0) (xs : Ins blocks)
    (numbers : ∀ v, Entry E target pc s out v → (∀ w ∈ inputs, w.ok v.regs.gpr) ∧
      allowed v xs () ∧ stack v xs () ≤ most ∧ stack v xs () % 16 = 0)
    (ps : List Owner) (sep : OwnersApart K N blocks ps = true)
    (given : ∀ v, Entry E target pc s out v →
      PassedLocal (only E fs next) s v N os blocks xs ps)
    (runs : (∀ v, Entry E target pc s out v → Supplied blocks [] inputs [] allowed stack (only E fs next) v xs () ∧
        ApartAll [] (calleeAreas blocks [] (stack v xs ()) v xs () ++ [])) →
      (∀ v, Entry E target pc s out v → ∀ q, InAreas (calleeAreas blocks [] (stack v xs ()) v xs () ++ []) q → InAreas T q) →
      ∃ v d w n, Entry E target pc s out v ∧ Went n d ∧ atSnap s w d ∧
        Left blocks [] answer results free18 kept (stack v xs ()) next v out w xs () (value v xs ())) :
    ∃ v d w n, Entry E target pc s out v ∧ Went n d ∧ atSnap s w d ∧
      Left blocks [] answer results free18 kept (stack v xs ()) next v out w xs () (value v xs ()) ∧
      ReturnedLocal plan E s T N fr os ps blocks xs out d v w := by
  have areas_ := now.areas
  subst areas_
  have hroom := room.room
  have hlow := room.low
  have hblow : (below s N).toNat + N ≤ 2^55 := stack_low room
  have spF : out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 (N - K) := by
    rw [sp, below]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have spv (v : State) (enter : Entry E target pc s out v) :
      v.regs.SP_EL0 = below s N + BitVec.ofNat 64 K := enter.regs.sp.trans sp
  have spvF (v : State) (enter : Entry E target pc s out v) :
      v.regs.SP_EL0 = s.regs.SP_EL0 - BitVec.ofNat 64 (N - K) := enter.regs.sp.trans spF
  have below_v (v : State) (enter : Entry E target pc s out v)
      {m : Nat} (hm : m ≤ K) : below v m = below s N + BitVec.ofNat 64 (K - m) := by
    rw [below, spv v enter]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have only_blocks (v : State) : calleeAreas blocks [] (stack v xs ()) v xs () =
      ⟨true, below v (stack v xs ()), stack v xs ()⟩ :: Memory.areas v blocks xs := by
    simp [calleeAreas, arrayAreas]
  obtain ⟨sepBounds, sepPairs⟩ := Bool.and_eq_true _ _ |>.mp sep
  have mine_eq : (stackObj s N :: os).map Obj.area = ⟨true, below s N, N⟩ :: os.map Obj.area := rfl
  have all_owned (v : State) (enter : Entry E target pc s out v) :
      ∀ j (hj : j < (calleeAreas blocks [] (stack v xs ()) v xs ()).length),
        ∃ ho : ownerOf ps j < (⟨true, below s N, N⟩ :: os.map Obj.area).length,
          Within (calleeAreas blocks [] (stack v xs ()) v xs ())[j]
            (⟨true, below s N, N⟩ :: os.map Obj.area)[ownerOf ps j] := by
    intro j hj
    obtain ⟨_, _, small, _⟩ := numbers v enter
    simp only [only_blocks v] at hj ⊢
    cases j with
    | zero =>
      exact ⟨Nat.succ_pos _, fun _ => rfl, fun q h => Joint.lent_inside room (by omega) (spvF v enter) h⟩
    | succ j =>
      exact (given v enter).owned j (Nat.lt_of_succ_lt_succ hj)
  have covers (v : State) (enter : Entry E target pc s out v) (a : Area)
      (mem : a ∈ calleeAreas blocks [] (stack v xs ()) v xs ()) :
      ∃ c ∈ (⟨true, below s N, N⟩ :: os.map Obj.area), Within a c := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
    obtain ⟨ho, within⟩ := all_owned v enter j hj
    exact ⟨_, List.getElem_mem ho, within⟩
  have supplied (v : State) (enter : Entry E target pc s out v) :
      Supplied blocks [] inputs [] allowed stack (only E fs next) v xs () := by
    obtain ⟨regs, may, small, part⟩ := numbers v enter
    have g := given v enter
    refine ⟨regs, g.all, trivial, may, fun _ => Joint.lend enter room (by omega) (by omega) part sizes.2.2.2 spF, ?_⟩
    refine calleeApart (ownerOf ps) now.apart (all_owned v enter) fun a b ha hb lt same => ?_
    simp only [only_blocks v] at ha hb ⊢
    have lenB : blocks.length = ps.length := g.blocks_length
    have lenP : (blocks.zip ps).length = ps.length := by simp [List.length_zip, lenB]
    cases b with
    | zero => exact absurd lt (Nat.not_lt_zero _)
    | succ b' =>
      have hb' : b' < (Memory.areas v blocks xs).length := Nat.lt_of_succ_lt_succ hb
      obtain ⟨hbb, hbp, _, stB, szB, stkB⟩ := g.area_spec b' hb'
      cases a with
      | zero =>
        have hown : ownerOf ps (b' + 1) = 0 := same.symm
        cases hpb : ps[b'] with
        | obj m => simp [ownerOf, hbp, hpb] at hown
        | stack kb =>
          have hmem : (blocks[b'], Owner.stack kb) ∈ blocks.zip ps := by
            rw [← hpb]
            have : b' < (blocks.zip ps).length := by omega
            have := List.getElem_mem this
            simpa [List.getElem_zip] using this
          have hbound := of_decide_eq_true (List.all_eq_true.mp sepBounds _ hmem)
          dsimp only at hbound
          refine Or.inr ?_
          show Versions.Apart (below v (stack v xs ())) (stack v xs ()) (Memory.areas v blocks xs)[b'].start (Memory.areas v blocks xs)[b'].size
          rw [below_v v enter (by omega), stB, stkB kb hpb]
          exact apart_shrink (stack_apart hblow (by omega) (by omega) (Or.inl (by omega))) (Nat.le_refl _) szB
      | succ a' =>
        have ha' : a' < (Memory.areas v blocks xs).length := Nat.lt_of_succ_lt_succ ha
        have lt' : a' < b' := Nat.lt_of_succ_lt_succ lt
        obtain ⟨hab, hap, _, stA, szA, stkA⟩ := g.area_spec a' ha'
        have hpA : (blocks.zip ps)[a']? = some (blocks[a'], ps[a']) := by
          rw [List.getElem?_eq_getElem (by omega), List.getElem_zip]
        have hpB : (blocks.zip ps)[b']? = some (blocks[b'], ps[b']) := by
          rw [List.getElem?_eq_getElem (by omega), List.getElem_zip]
        have hpair := List.all_eq_true.mp (List.all_eq_true.mp sepPairs a' (List.mem_range.mpr (by omega))) b' (List.mem_range.mpr (by omega))
        rw [ite_eq_left lt', hpA, hpB] at hpair
        cases hpa : ps[a'] <;> cases hpb : ps[b']
        · rename_i ma mb
          simp only [ownerOf, hap, hbp, List.getElem?_eq_getElem, hpa, hpb] at same
          have eqm : ma = mb := Nat.succ.inj same
          rw [hpa, hpb] at hpair
          simp [eqm] at hpair
        · simp only [ownerOf, hap, hbp, List.getElem?_eq_getElem, hpa, hpb] at same
          exact absurd same (Nat.succ_ne_zero _)
        · simp only [ownerOf, hap, hbp, List.getElem?_eq_getElem, hpa, hpb] at same
          exact absurd same.symm (Nat.succ_ne_zero _)
        · rename_i ka kb
          rw [hpa, hpb] at hpair
          have hdisj := of_decide_eq_true hpair
          have hmemA : (blocks[a'], Owner.stack ka) ∈ blocks.zip ps := by
            rw [← hpa]; have : a' < (blocks.zip ps).length := by omega
            simpa [List.getElem_zip] using List.getElem_mem this
          have hmemB : (blocks[b'], Owner.stack kb) ∈ blocks.zip ps := by
            rw [← hpb]; have : b' < (blocks.zip ps).length := by omega
            simpa [List.getElem_zip] using List.getElem_mem this
          have hboundA := of_decide_eq_true (List.all_eq_true.mp sepBounds _ hmemA)
          have hboundB := of_decide_eq_true (List.all_eq_true.mp sepBounds _ hmemB)
          dsimp only at hboundA hboundB
          refine Or.inr ?_
          show Versions.Apart (Memory.areas v blocks xs)[a'].start (Memory.areas v blocks xs)[a'].size
            (Memory.areas v blocks xs)[b'].start (Memory.areas v blocks xs)[b'].size
          rw [stA, stkA ka hpa, stB, stkB kb hpb]
          exact apart_shrink (stack_apart hblow (by omega) (by omega) hdisj) szA szB
  obtain ⟨v, d, w, n, enter, went, seen, left⟩ :=
    runs (fun v enter => ⟨supplied v enter, by simpa using (supplied v enter).apart⟩)
      (fun v enter q ⟨a, mem, h⟩ => by
        rw [List.append_nil] at mem
        obtain ⟨c, hc, within⟩ := covers v enter a mem
        exact ⟨c, hc, within.2 q h⟩)
  have small := (numbers v enter).2.2.1
  have g := given v enter
  have lenB : blocks.length = ps.length := g.blocks_length
  have lenP : (blocks.zip ps).length = ps.length := by simp [List.length_zip, lenB]
  have others : OthersUnchanged s (⟨true, below s N, N⟩ :: os.map Obj.area) w.V :=
    Joint.outside now.rest left.others fun a mem written q h => by
      obtain ⟨c, hc, within⟩ := covers v enter a mem
      exact ⟨c, hc, within.1 written, within.2 q h⟩
  refine ⟨v, d, w, n, enter, went, seen, left, ran n d went, ?_, ?_, ?_⟩
  · intro is fr' e disj p hp
    have hp_fr : p ∈ fr := by
      rw [← e] at hp
      obtain ⟨idx, _, there⟩ := List.mem_filterMap.mp hp
      exact List.mem_of_getElem? there
    obtain ⟨fit, old⟩ := slots p hp_fr
    have far : K ≤ p.1 := of_decide_eq_true (List.all_eq_true.mp high p hp_fr)
    have disj_p := List.all_eq_true.mp disj p hp
    refine ⟨fit, old.carry fun j hj => ?_⟩
    refine left.others _ fun a mem written near => ?_
    rw [only_blocks v] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨t', ht', eq⟩ := near
      dsimp only at ht' eq
      rw [below_v v enter (by omega)] at eq
      have eq' := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq'
      omega
    · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem mem
      obtain ⟨hbi, hpi, wrI, stI, szI, stkI⟩ := g.area_spec idx hidx
      cases hpidx : ps[idx] with
      | obj r =>
        obtain ⟨ho, within⟩ := g.owned idx hidx
        simp only [ownerOf, hpi, List.getElem?_eq_getElem, hpidx] at ho within
        have inStack : Claim.bytes (below s N) N (below s N + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
          refine ⟨p.1 + j, by omega, ?_⟩
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact apart_bytes now.apart (i := 0) (j := r + 1) (Nat.succ_pos _) ho (Nat.succ_ne_zero _).symm (Or.inl rfl)
          inStack (within.2 _ near)
      | stack ks =>
        have hmem : (blocks[idx], Owner.stack ks) ∈ blocks.zip ps := by
          rw [← hpidx]; have : idx < (blocks.zip ps).length := by omega
          simpa [List.getElem_zip] using List.getElem_mem this
        have hok := List.all_eq_true.mp disj_p _ hmem
        rw [wrI] at written
        simp only [written, Bool.not_true, Bool.false_or] at hok
        have hsep := of_decide_eq_true hok
        have hbound := of_decide_eq_true (List.all_eq_true.mp sepBounds _ hmem)
        dsimp only at hsep hbound
        obtain ⟨t', ht', eq⟩ := near
        rw [stI, stkI ks hpidx] at eq
        have eq' := congrArg BitVec.toNat eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq'
        omega
  · intro m o there quiet
    obtain ⟨hm, e⟩ := List.getElem?_eq_some_iff.mp there
    subst e
    refine (os[m]).carry (V := out.V) (fun j hj => ?_) (now.holds _ (List.mem_cons_of_mem _ (List.getElem_mem hm)))
    refine left.others _ fun a mem written near => ?_
    have hm' : m + 1 < (⟨true, below s N, N⟩ :: os.map Obj.area).length := by simpa using Nat.succ_lt_succ hm
    have here : Claim.bytes (⟨true, below s N, N⟩ :: os.map Obj.area)[m + 1].start
        (⟨true, below s N, N⟩ :: os.map Obj.area)[m + 1].size (os[m].area.start + BitVec.ofNat 64 j) := by
      exact ⟨j, by simpa using hj, by simp⟩
    rw [only_blocks v] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact apart_bytes now.apart (i := 0) (j := m + 1) (Nat.succ_pos _) (by simpa using Nat.succ_lt_succ hm)
        (Nat.succ_ne_zero _).symm (Or.inl rfl) (Joint.lent_inside room (by omega) (spvF v enter) near) here
    · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem mem
      obtain ⟨hbi, hpi, wrI, _, _, _⟩ := g.area_spec idx hidx
      obtain ⟨ho, within⟩ := g.owned idx hidx
      cases hpidx : ps[idx] with
      | stack ks =>
        simp only [ownerOf, hpi, List.getElem?_eq_getElem, hpidx] at ho within
        exact apart_bytes now.apart (i := 0) (j := m + 1) (Nat.succ_pos _) (by simpa using Nat.succ_lt_succ hm)
          (Nat.succ_ne_zero _).symm (Or.inl rfl) (within.2 _ near) here
      | obj r =>
        simp only [ownerOf, hpi, List.getElem?_eq_getElem, hpidx] at ho within
        by_cases same : r = m
        · subst same
          have hmem : (blocks[idx], Owner.obj r) ∈ blocks.zip ps := by
            rw [← hpidx]; have : idx < (blocks.zip ps).length := by omega
            simpa [List.getElem_zip] using List.getElem_mem this
          have hok := List.all_eq_true.mp quiet _ hmem
          dsimp only at hok
          rw [wrI] at written
          simp only [written, bne_self_eq_false, Bool.not_true, Bool.or_self] at hok
          exact absurd hok (by decide)
        · exact apart_bytes now.apart (i := r + 1) (j := m + 1) ho (by simpa using Nat.succ_lt_succ hm)
            (fun eq => same (Nat.succ.inj eq)) (Or.inl (within.1 written)) (within.2 _ near) here
  · intro os' same holds
    refine ⟨by simp [same], now.apart, now.low, fun o ho => ?_, others⟩
    rcases List.mem_cons.mp ho with rfl | ho
    · trivial
    · exact holds o ho

/-- Call rule allowing callee structs to be either caller objects in `os` or local structs on the caller's stack. -/
theorem Now.callLocal {plan : AccessPlan} {base : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i K most kept : Nat}
    {f : Code} {reaches : List Code} {u : State} {out : StateSnap} {fr : Slots}
    {blocks : List Block} {inputs : List RegBits} {free18 : Bool} {answer : Answer} {results : List RegBits}
    {allowed : State → Ins blocks → Rows [] → Prop} {stack : State → Ins blocks → Rows [] → Nat}
    {value : State → Ins blocks → Rows [] → answer.Value × Outs blocks × Results []}
    (now : Now s T (stackObj s N :: os) out.V) (room : StackGiven N E s) (slots : Saves s N fr out.V)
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
    (ps : List Owner) (sep : OwnersApart K N blocks ps = true)
    (given : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      PassedLocal (only E (f :: reaches) (Layout.pc base t i + 4#64)) s v N os blocks xs ps) :
    ∃ v d w n, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧
      Run E n u d ∧ Recorded plan E (InAreas T) n u d ∧ At E (Layout.pc base t i + 4#64) d ∧ atSnap s w d ∧
      Left blocks [] answer results free18 kept (stack v xs ()) (Layout.pc base t i + 4#64) v out w xs () (value v xs ()) ∧
      ReturnedLocal plan E s T N fr os ps blocks xs out d v w := by
  obtain ⟨k0, path⟩ := path
  obtain ⟨v, d, w, n, enter, ⟨run, log, after⟩, seen, left, rest⟩ :=
    now.callLocalFrom (fs := f :: reaches) (next := Layout.pc base t i + 4#64) (value := value) (results := results) (answer := answer) (free18 := free18) (kept := kept)
      (Went := fun n d => Run E n u d ∧ Recorded plan E (InAreas T) n u d ∧ At E (Layout.pc base t i + 4#64) d)
      room slots (fun _ _ went => ⟨_, path.append went.1⟩) sp high sizes xs numbers ps sep given fun supplied inside => by
        obtain ⟨v, d, w, n, enter, run, log, after, seen, left⟩ :=
          callWorksAt (more := []) (scope := InAreas T) caller good det loaded live ok back cursor path snap (fun _ _ => worksAt cert) saves
            (fun _ h => nomatch h) xs () supplied inside
        exact ⟨v, d, w, _, enter, ⟨run, log, after⟩, seen, left⟩
  exact ⟨v, d, w, n, enter, run, log, after, seen, left, rest⟩

end LocalCall
end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
