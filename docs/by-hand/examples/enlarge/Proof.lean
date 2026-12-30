/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointToldRules
import CertiFFI.Card.Entry.CallSafety.JointHandedFrom
import CertiFFI.Card.Entry.CallSafety.NoMember
import OpenDoor.enlarge
import OpenDoor.enlarge.Paths
/-! Our own example: `int enlarge(struct box *b) { return grow(b, 64) && grow(b, 128); }`. CONDITIONAL on `grow`: assumed, not proved. -/
noncomputable section
namespace OpenDoor.enlarge
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option autoImplicit false

/-! ## The statement -/
/-- `struct box` at x0: text, len, cap. -/
abbrev box (use : Use) : Block := ⟨.reg 0, 24, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩, ⟨16, 8, 1, []⟩], use, false, false⟩
abbrev Fields := Contents (box .update).parts
def fields (text len cap : BitVec 64) : Fields := (#v[text], #v[len], #v[cap], ())
def textOf (b : Fields) : BitVec 64 := b.1[0]
def lenOf (b : Fields) : BitVec 64 := b.2.1[0]
def capOf (b : Fields) : BitVec 64 := b.2.2.1[0]
/-- The first `len` bytes of the text, and all `cap` of them. -/
abbrev used : ArrayArg := ⟨1, .stored (.reg 0) 0, .stored (.reg 0) 8 8, .read⟩
abbrev whole (use : Use) : ArrayArg := ⟨1, .stored (.reg 0) 0, .stored (.reg 0) 16 8, use⟩
abbrev old : Place := .stored (.reg 0) 0
/-- The block at `text`, if there is one. -/
def held (b : Fields) : List (BitVec 64) := if textOf b = 0#64 then [] else [textOf b]
/-- What stands in a new block of `n` bytes that begins with `xs`: of the rest nothing is known. -/
def filled (xs : List (BitVec 8)) (n : Nat) : List (Option (BitVec 8)) := xs.map some ++ List.replicate (n - xs.length) none

abbrev growSays : Described :=
  { blocks := [box .update], arrays := [used], library := true, inputs := [⟨1, 0, 64, []⟩], answer := .bits 0 0 32,
    allowed := fun x m => (lenOf m.blocks.1).toNat ≤ (x.x 1).toNat ∧ 0 < (x.x 1).toNat }
/-- No memory: nothing has changed. Else a new block that begins with the old bytes; the old one is gone. -/
def growModel : growSays.Dealing := fun x m out gone =>
  let b : Fields := m.blocks.1
  out = ⟨0#32, (), ⟨(b, ()), ((), ()), (), (), (), ()⟩, []⟩ ∧ gone = [] ∨
  ∃ p : BitVec 64, p ≠ 0#64 ∧ gone = held b ∧
    out = ⟨1#32, (), ⟨(fields p (lenOf b) (x.x 1), ()), ((), ()), (), (), (), ()⟩, [⟨p, filled m.arrays.1 (x.x 1).toNat⟩]⟩
def grow : Assumption := { entry := .at_ 0x10000240, room := 4096, calls := [0x10000154, 0x10000164], outside := .system (.told [old] 16), says := .dealing growSays [old] }

abbrev handedOver : List HandedBy := [.computed { pointer := old, size := { each := some (1, .field ⟨.reg 0, 16, 8⟩) } }]
abbrev header : Header :=
  { code := fun _ => code, blocks := [box .update], arrays := [whole .read], assumed := [grow], free18 := true, kept := 18, answer := .bits 0 0 32 }
/-- Room for the first 64 bytes, and `len` is not more than `cap`. -/
def allowed (_ : header.Seen) (m : header.Held) : Prop := (lenOf m.blocks.1).toNat ≤ (capOf m.blocks.1).toNat ∧ (lenOf m.blocks.1).toNat ≤ 64
/-- Nothing has changed; or only the first call gave a block; or the second did, and then the block of the first is gone, too. -/
def value (_ : header.Seen) (m : header.Held) (e : End header) : Prop :=
  let b : Fields := m.blocks.1
  e = .returns ⟨0#32, (), ⟨(b, ()), ((), ()), (), (), (), ()⟩, []⟩ [] [] ∨
  (∃ p : BitVec 64, p ≠ 0#64 ∧ e = .returns ⟨0#32, (), ⟨(fields p (lenOf b) 64#64, ()), ((), ()), (), (), (), ()⟩, [⟨p, filled (m.arrays.1.take (lenOf b).toNat) 64⟩]⟩ [] (held b)) ∨
  ∃ p : BitVec 64, p ≠ 0#64 ∧ e = .returns ⟨1#32, (), ⟨(fields p (lenOf b) 128#64, ()), ((), ()), (), (), (), ()⟩, [⟨p, filled (m.arrays.1.take (lenOf b).toNat) 128⟩]⟩ [] (held b)
def models : Models header.assumed := (growModel, ())

/-! ## Registers -/
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open KitMem (InFootX)
open Steps.enlarge
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

variable {E : Env} {s : State} {own : Own} {plan : AccessPlan}
/-- The address of the box. -/
abbrev at_ (s : State) := arg 64 s 0
abbrev frameBase (s : State) := s.regs.SP_EL0 - BitVec.ofNat 64 32
abbrev entryOut (s : State) := path0.out image (initial s)

theorem mov64 (g : Vector (BitVec 64) 31) : KitL1.moveWideG .MoveWideOp_Z ⟨1, 0, 64, 1⟩ g = 64#64 := by
  change KitL1.moveWideG .MoveWideOp_Z ⟨1, 0, 64, 1⟩ (Vector.replicate 31 0) = 64#64
  decide +kernel
theorem mov128 (g : Vector (BitVec 64) 31) : KitL1.moveWideG .MoveWideOp_Z ⟨1, 0, 128, 1⟩ g = 128#64 := by
  change KitL1.moveWideG .MoveWideOp_Z ⟨1, 0, 128, 1⟩ (Vector.replicate 31 0) = 128#64
  decide +kernel

theorem entry_g (s : State) : ∃ v, (entryOut s).g = ((s.regs.gpr.setIfInBounds 1 64#64).setIfInBounds 29 v).setIfInBounds 19 (at_ s) := by
  obtain ⟨v, two⟩ : ∃ v, (path0.after2 image (initial s)).g = (path0.after1 image (initial s)).g.setIfInBounds 29 v := ⟨_, rfl⟩
  have one : (path0.after1 image (initial s)).g = s.regs.gpr.setIfInBounds 1 64#64 := by
    unfold path0.after1
    rw [mov64]
    rfl
  have last : (entryOut s).g = (path0.after3 image (initial s)).g.setIfInBounds 19 (path0.after3 image (initial s)).g[0] := by
    unfold entryOut path0.out path0.after4
    rw [Transfer.copyX _ _ _ (by decide)]
    rfl
  have three : (path0.after3 image (initial s)).g = (s.regs.gpr.setIfInBounds 1 64#64).setIfInBounds 29 v := (show _ = (path0.after2 image (initial s)).g from rfl).trans (two.trans (by rw [one]))
  have first : (path0.after3 image (initial s)).g[0] = at_ s := by
    rw [three]
    simp
    rfl
  exact ⟨v, by rw [last, first, three]⟩
theorem entry_regs (s : State) : (entryOut s).g[0] = at_ s ∧ (entryOut s).g[1] = 64#64 ∧ (entryOut s).g[19] = at_ s ∧
    ∀ j (hj : j < 31), 20 ≤ j → j < 29 → (entryOut s).g[j] = s.regs.gpr[j] := by
  obtain ⟨v, e⟩ := entry_g s
  rw [e]
  refine ⟨by simp; rfl, by simp, by simp, fun j hj lo hi => ?_⟩
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]

theorem again_g (w : StateSnap) : (path2.out image w).g = (w.g.setIfInBounds 0 w.g[19]).setIfInBounds 1 128#64 := by
  unfold path2.out path2.after8
  rw [mov128]
  unfold path2.after7
  rw [Transfer.copyX _ _ _ (by decide)]
  rfl
theorem again_regs (w : StateSnap) : (path2.out image w).g[0] = w.g[19] ∧ (path2.out image w).g[1] = 128#64 ∧
    ∀ j (hj : j < 31), 19 ≤ j → (path2.out image w).g[j] = w.g[j] := by
  rw [again_g]
  refine ⟨by simp, by simp, fun j hj lo => ?_⟩
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]

/-- The three registers that come back from the stack. -/
def restored (g : Vector (BitVec 64) 31) (s : State) := ((g.setIfInBounds 19 s.regs.gpr[19]).setIfInBounds 29 s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30]
theorem restored_regs {g : Vector (BitVec 64) 31} (same : ∀ j (hj : j < 31), 20 ≤ j → j < 29 → g[j] = s.regs.gpr[j]) :
    (restored g s)[0] = g[0] ∧ ∀ j (hj : j < 31), 19 ≤ j → (restored g s)[j] = s.regs.gpr[j] := by
  unfold restored
  refine ⟨by simp, fun j hj lo => ?_⟩
  by_cases a : j = 19
  · subst j; simp
  by_cases b : j = 29
  · subst j; simp
  by_cases c : j = 30
  · subst j; simp
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  exact same j hj (by omega) (by omega)
theorem last_g (w : StateSnap) : (path1.out image w s.regs.gpr[19] s.regs.gpr[29] s.regs.gpr[30]).g = restored w.g s := by
  unfold path1.out path1.after13 path1.after12
  rw [Transfer.loadX]
  rfl
/-- `cmp w0, #0` and `cset w0, ne`. -/
def flagged (x : BitVec 64) : BitVec 64 := if x.setWidth 32 = 0#32 then 0#64 else 1#64
theorem last_g' (w : StateSnap) : (path3.out image w s.regs.gpr[19] s.regs.gpr[29] s.regs.gpr[30]).g = restored (w.g.setIfInBounds 0 (flagged w.g[0])) s := by
  have same (v : BitVec 64) : w.g.setIfInBounds 31 v = w.g := by
    ext i hi
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  have flags : condHolds 0#4 (KitL1.addSubImmU true (⟨0, 31, 0, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site image 10) w.g w.sp 0#4)).2 = decide (w.g[0].setWidth 32 = 0#32) :=
    CompareValue.sub_eq (.inl rfl) (w.g[0].setWidth 32) 0#32
  have pick : KitL1.selectU true false (Conditional.Csinc.operands (⟨0, 31, 0, 31, 0⟩)) (snapRegs (site image 11) (path3.after10 image w).g (path3.after10 image w).sp ((path3.after10 image w).fl.getD 0#4)) = flagged w.g[0] := by
    rw [FlagValue.select_eq]
    change FlagValue.choose false true false 0#4 _ 0#64 0#64 = _
    rw [FlagValue.setBit]
    change (if !condHolds 0#4 (KitL1.addSubImmU true (⟨0, 31, 0, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site image 10) w.g w.sp 0#4)).2 then 1#64 else 0#64) = _
    rw [flags]
    unfold flagged
    by_cases h : w.g[0].setWidth 32 = 0#32 <;> simp [h]
  unfold path3.out path3.after13 path3.after12
  rw [Transfer.loadX]
  unfold path3.after11
  rw [pick]
  unfold path3.after10
  dsimp only
  rw [same]
  rfl

/-! ## The stack -/
theorem loc0 (s : State) : (initial s).sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩ = frameBase s + BitVec.ofNat 64 0 :=
  FrameSlots.move (FrameSlots.top _ 32) (by decide +kernel)
theorem stack_at (s : State) : (entryOut s).sp = frameBase s := (loc0 s).trans (BitVec.add_zero _)
theorem loc3 (s : State) : baseOf (path0.after2 image (initial s)).g (path0.after2 image (initial s)).sp 31 + BitVec.ofInt 64 16 = frameBase s + BitVec.ofNat 64 16 :=
  FrameSlots.move (loc0 s) (by decide +kernel)
theorem saved19 (s : State) : (path0.after2 image (initial s)).g[19] = s.regs.gpr[19] := by
  change ((s.regs.gpr.setIfInBounds 1 _).setIfInBounds 29 _)[19] = _
  simp

structure Slots (s : State) (V : Bytes) : Prop where
  fp : Saved.Spill V (frameBase s + BitVec.ofNat 64 0) 8 s.regs.gpr[29]
  lr : Saved.Spill V (frameBase s + BitVec.ofNat 64 8) 8 s.regs.gpr[30]
  x19 : Saved.Spill V (frameBase s + BitVec.ofNat 64 16) 8 s.regs.gpr[19]
theorem entry_memory (s : State) : Slots s (entryOut s).V ∧ Versions.Effect (memory s) (entryOut s).V (frameBase s) 32 := by
  have saved := FrameSlots.storePair (V := (initial s).V)
    ((Versions.storeReg (initial s).g 29 (by decide)).trans rfl)
    ((Versions.storeReg (initial s).g 30 (by decide)).trans rfl) (loc0 s)
  have view : (entryOut s).V = patch (path0.after2 image (initial s)).V
      (baseOf (path0.after2 image (initial s)).g (path0.after2 image (initial s)).sp 31 + BitVec.ofInt 64 16) 8
      (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 19 (KitL1.onGpr (path0.after2 image (initial s)).g))).extractLsb' (8 * j) 8) := rfl
  rw [view]
  refine ⟨⟨FrameSlots.carry saved.1 (by decide) (by decide) (loc3 s) _, FrameSlots.carry saved.2 (by decide) (by decide) (loc3 s) _,
    FrameSlots.storeWord ((Versions.storeReg _ 19 (by decide)).trans (saved19 s)) (loc3 s)⟩, ?_⟩
  refine FrameSlots.effect ?_ (by decide) (by decide) (loc3 s) _
  have v : (path0.after2 image (initial s)).V = patch (initial s).V ((initial s).sp + LoadStore.StpPre.offset ⟨1,124,30,31,29⟩) 16
      (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 29 (KitL1.onGpr (initial s).g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 30 (KitL1.onGpr (initial s).g))).extractLsb' (8 * j) 8) := rfl
  rw [v]
  exact FrameSlots.effect (fun _ _ => rfl) (by decide) (by decide) (loc0 s) _
theorem Slots.after {out w : StateSnap} {changes : BitVec 64 → Prop} (h : Slots s out.V) (after : AfterHeap 4096 out changes w) (sp : out.sp = frameBase s)
    (grant : ByteBudget E s (frameBase s) 32) (clear : ∀ q, changes q → ¬ InFootX (frameBase s) 32 q) : Slots s w.V :=
  ⟨after.slot sp grant (by decide) clear (by decide) h.fp, after.slot sp grant (by decide) clear (by decide) h.lr, after.slot sp grant (by decide) clear (by decide) h.x19⟩

section
open IsaWitness.Release.Export.Entry.CallSafety
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)

variable {E : Env} {s t u v origin : State} {own : Own} {plan : AccessPlan} {h : History} {w : StateSnap} {b : Fields} {xs : List (BitVec 8)} {V W : Bytes} {n p a : BitVec 64}

/-! ## The box and the text in a view of memory -/
abbrev Holds3 (V : Bytes) (a : BitVec 64) (b : Fields) : Prop := Memory.Holds V a (box .update).parts b
theorem holds_words : Holds3 V a b ↔ Versions.wordView V (a + BitVec.ofNat 64 0) 8 (textOf b) ∧ Versions.wordView V (a + BitVec.ofNat 64 8) 8 (lenOf b) ∧ Versions.wordView V (a + BitVec.ofNat 64 16) 8 (capOf b) := by
  constructor
  · exact fun x => ⟨x.1 0 Nat.one_pos, x.2.1 0 Nat.one_pos, x.2.2.1 0 Nat.one_pos⟩
  · rintro ⟨x, y, z⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, trivial⟩ <;> obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    · exact x
    · exact y
    · exact z
theorem word_move {k : Nat} {d : BitVec (8 * 8)} (fit : k + 8 ≤ 24) (same : ∀ q, Claim.bytes a 24 q → W q = V q) (x : Versions.wordView V (a + BitVec.ofNat 64 k) 8 d) : Versions.wordView W (a + BitVec.ofNat 64 k) 8 d :=
  fun i hi => (same _ ⟨k + i, by omega, by rw [BitVec.ofNat_add, BitVec.add_assoc]⟩).trans (x i hi)
theorem holds_move (same : ∀ q, Claim.bytes a 24 q → W q = V q) (x : Holds3 V a b) : Holds3 W a b := by
  obtain ⟨x, y, z⟩ := holds_words.mp x
  exact holds_words.mpr ⟨word_move (by decide) same x, word_move (by decide) same y, word_move (by decide) same z⟩
theorem holds_there (x : Holds3 V a b) {i : Nat} (hi : i < 24) : (V (a + BitVec.ofNat 64 i)).isSome = true := by
  obtain ⟨x, y, z⟩ := holds_words.mp x
  have part {k : Nat} {d : BitVec (8 * 8)} (x : Versions.wordView V (a + BitVec.ofNat 64 k) 8 d) (lo : k ≤ i) (up : i < k + 8) : (V (a + BitVec.ofNat 64 i)).isSome = true := by
    have := x (i - k) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show k + (i - k) = i by omega] at this
    rw [this]; rfl
  by_cases p : i < 8
  · exact part x (Nat.zero_le _) p
  by_cases q : i < 16
  · exact part y (by omega) q
  · exact part z (by omega) hi

/-- The bytes `xs` stand at `p`. -/
def Text (V : Bytes) (p : BitVec 64) (xs : List (BitVec 8)) : Prop := ∀ i (hi : i < xs.length), V (p + BitVec.ofNat 64 i) = some xs[i]
theorem text_words : StoreLoop.Words V p 1 xs ↔ Text V p xs := by
  have one (i : Nat) (hi : i < xs.length) (j : Nat) (hj : j < 1) : (V (p + BitVec.ofNat 64 (1 * i) + BitVec.ofNat 64 j) = some (BitVec.extractLsb' (8 * j) 8 (xs[i]?.getD 0 : BitVec (1 * 8)))) ↔ V (p + BitVec.ofNat 64 i) = some xs[i] := by
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    rw [Nat.one_mul, BitVec.add_zero, List.getElem?_eq_getElem hi]
    have : BitVec.extractLsb' (8 * 0) 8 (xs[i] : BitVec (1 * 8)) = xs[i] := by
      apply BitVec.eq_of_toNat_eq
      simp
    exact ⟨fun x => x.trans (congrArg some this), fun x => x.trans (congrArg some this.symm)⟩
  exact ⟨fun x i hi => (one i hi 0 Nat.one_pos).mp (x i hi 0 Nat.one_pos), fun x i hi j hj => (one i hi j hj).mpr (x i hi)⟩
theorem text_move (same : ∀ q, Claim.bytes p xs.length q → W q = V q) (x : Text V p xs) : Text W p xs :=
  fun i hi => (same _ ⟨i, hi, rfl⟩).trans (x i hi)

/-! ## What stays true all the time, and what holds between the calls -/
structure Ground (own : Own) (E : Env) (s : State) : Prop where
  clear : ∀ q, Library.Stack (32 + 4096) s q → ¬ own.whole q
  away : ∀ q, Claim.bytes (at_ s) 24 q → ¬ own.whole q
  apart : ∀ q, Claim.bytes (at_ s) 24 q → ¬ Library.Stack (32 + 4096) s q
  some : at_ s ≠ 0
  aligned : (at_ s).toNat % 8 = 0
  write : Access.WriteGrant E s (at_ s) 24
  stack : StackGiven (32 + 4096) E s

/-- After the calls `h`: the box holds `b`, and at its text stand `xs`. -/
structure Between (own : Own) (s : State) (h : History) (origin : State) (w : StateSnap) (b : Fields) (xs : List (BitVec 8)) : Prop where
  sp : w.sp = frameBase s
  saved : ∀ j (hj : j < 31), 20 ≤ j → j < 29 → w.g[j] = s.regs.gpr[j]
  x19 : w.g[19] = at_ s
  slots : Slots s w.V
  box : Holds3 w.V (at_ s) b
  far : ∀ q, KitMem.Untagged q → (memory s q).isSome = true → ¬ own.whole q → ¬ Library.Stack (32 + 4096) s q → ¬ Claim.bytes (at_ s) 24 q → w.V q = memory s q
  text : Text w.V (textOf b) xs
  len : xs.length = (lenOf b).toNat
  low : (textOf b).toNat + xs.length ≤ 2^55
  normal : ∀ i < xs.length, NormalLeaf (seeReset origin) (textOf b + BitVec.ofNat 64 i)
  mine : ∀ q, Claim.bytes (textOf b) xs.length q → ¬ own.bytes h q ∧ ¬ Library.Stack (32 + 4096) s q ∧ ¬ Claim.bytes (at_ s) 24 q
  tidy : own.Tidy h
  within : own.Within h
  ours : textOf b = 0 ∨ own.Ours h (textOf b)

/-! ## The call -/
abbrev given (b : Fields) (xs : List (BitVec 8)) : Held growSays.blocks growSays.arrays growSays.vars growSays.errno growSays.coded := ⟨(b, ()), (xs, ()), (), (), (), (), ()⟩

section Entry
variable {target pc : BitVec 64} (ground : Ground own E s) (before : StaysFor own.leaves s origin) (now : Between own s h origin w b xs)
  (arg0 : w.g[0] = at_ s) (arg1 : w.g[1] = n) (e : PathCall.Entry E target pc origin w v)
include e
theorem entry_view (q : BitVec 64) (low : KitMem.Untagged q) : memory v q = w.V q := e.snap.2.2.2.2 q low
include arg0
theorem entry_box : arg 64 v 0 = at_ s := (e.regs.regs 0 (by decide) (by decide)).trans arg0
omit arg0 in
include arg1 in
theorem entry_size : arg 64 v 1 = n := (e.regs.regs 1 (by decide) (by decide)).trans arg1
include ground now
theorem entry_holds : Holds3 (memory v) (at_ s) b :=
  holds_move (fun _ ⟨_, hi, eq⟩ => eq ▸ entry_view e _ (Library.untagged_at ground.write.low hi)) now.box
theorem entry_text : Place.address v old = textOf b := by
  have word := (holds_words.mp (entry_holds ground now arg0 e)).1
  show (if arg 64 v 0 = 0 then 0 else number (memory v) (arg 64 v 0 + BitVec.ofNat 64 0) 8) = _
  rw [entry_box arg0 e, ite_eq_right ground.some]
  exact number_of_view word
theorem entry_len : (if arg 64 v 0 = 0 then 0 else (number (memory v) (arg 64 v 0 + BitVec.ofNat 64 8) 8).toNat) = xs.length := by
  have word := (holds_words.mp (entry_holds ground now arg0 e)).2.1
  rw [entry_box arg0 e, ite_eq_right ground.some, number_of_view word]
  exact now.len.symm
include before arg1
theorem entry_finds (fit : xs.length ≤ n.toNat ∧ 0 < n.toNat) : growSays.Finds 0 own h E v (given b xs) := by
  have x0 := entry_box arg0 e
  have stays := before.trans (.ofWalks e.snap.1)
  have size : (seen growSays.floats v).x 1 = n := entry_size arg1 e
  refine ⟨⟨?_, trivial⟩, ⟨?_, trivial⟩, trivial, trivial, trivial, ?_⟩
  · refine ⟨?_, ?_, ?_, fun _ => ⟨⟨⟨?_, fun i hi => ?_⟩, fun i hi => ?_⟩, ?_, ?_⟩, fun _ => ⟨⟨?_, fun i hi => ?_⟩, fun i hi => ?_, ?_⟩⟩
    all_goals simp only [Block.base, Place.address, x0]
    · exact ground.some
    · exact ground.write.low
    · exact ground.aligned
    · exact ground.write.low
    · exact stays.normal _ (.inl (ground.away _ ⟨i, hi, rfl⟩)) (ground.write.normal i hi)
    · exact holds_there (entry_holds ground now arg0 e) hi
    · exact entry_holds ground now arg0 e
    · exact ⟨fun _ _ => .inl rfl, fun _ _ => .inl rfl, fun _ _ => .inl rfl, trivial⟩
    · exact ground.write.low
    · exact stays.normal _ (.inl (ground.away _ ⟨i, hi, rfl⟩)) (ground.write.normal i hi)
    · refine stays.write _ _ (fun j hj => .inl (ground.away _ ?_)) (ground.write.byte i hi)
      obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
      exact ⟨i, hi, BitVec.add_zero _⟩
    · exact ground.write.inW
  · have view (q : BitVec 64) (hit : Claim.bytes (textOf b) xs.length q) : memory v q = w.V q := by
      obtain ⟨i, hi, rfl⟩ := hit
      exact entry_view e _ (Library.untagged_at now.low hi)
    refine ⟨entry_len ground now arg0 e, ?_, ?_, fun _ => ?_, fun no => absurd rfl no⟩
    all_goals simp only [entry_text ground now arg0 e, Nat.one_mul]
    · exact now.low
    · exact Nat.mod_one _
    · refine ⟨⟨⟨now.low, fun i hi => (StaysFor.ofWalks (P := fun _ => True) e.snap.1).normal _ trivial (now.normal i hi)⟩, fun i hi => ?_⟩, text_words.mpr (text_move view now.text)⟩
      show (memory v _).isSome = true
      rw [view _ ⟨i, hi, rfl⟩, now.text i hi]; rfl
  · show (lenOf b).toNat ≤ ((seen growSays.floats v).x 1).toNat ∧ 0 < ((seen growSays.floats v).x 1).toNat
    rw [size, ← now.len]
    exact fit
end Entry
end

section

variable {E : Env} {s t u v origin : State} {own : Own} {plan : AccessPlan} {h : History} {w : StateSnap} {b : Fields} {xs : List (BitVec 8)} {n p : BitVec 64} {m : header.Held}

/-- The block at `text` that the caller hands over, with at least `cap` bytes. -/
def blocks (m : header.Held) : List (BitVec 64 × Nat) := if textOf m.blocks.1 = 0#64 then [] else [(textOf m.blocks.1, (capOf m.blocks.1).toNat)]
abbrev calls (s : State) (own : Own) := [Assumption.far 0 own s grow]
abbrev touch (s : State) (m : header.Held) := header.scope (header.allAreas 0 s () 4128 m ++ []) (blocks m)
abbrev GrowHolds (own : Own) (E : Env) (s : State) (m : header.Held) := grow.Holds growModel header.caller 0 own E s [code] (calls s own) (touch s m) 0
abbrev told : Outside := .system (.told [old] 16)

theorem apart_of {p q : BitVec 64} {n k : Nat} (no : ∀ x, Claim.bytes q k x → ¬ Claim.bytes p n x) : Versions.Apart p n q k := by
  intro i hi
  refine Nat.le_of_not_lt fun lt => no _ ⟨i, hi, rfl⟩ ⟨_, lt, ?_⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm p, BitVec.sub_add_cancel]
/-- Of all that `grow` works on it writes only the box. -/
theorem written {m : Held growSays.blocks growSays.arrays growSays.vars growSays.errno growSays.coded} {a : Area} (mem : a ∈ growSays.areas 0 v m) (wr : a.written = true) : a = ⟨true, arg 64 v 0, 24⟩ := by
  change a ∈ [(⟨true, arg 64 v 0, 24⟩ : Area), ⟨false, _, _⟩] at mem
  rcases List.mem_cons.mp mem with e | e
  · exact e
  · rw [List.mem_singleton.mp e] at wr; cases wr
theorem filled_length {n : Nat} (fit : xs.length ≤ n) : (filled xs n).length = n := by
  simp [filled]; omega
theorem filled_get {n i : Nat} (hi : i < xs.length) : (filled xs n)[i]? = some (some xs[i]) := by
  simp [filled, List.getElem?_append_left, hi]
theorem held_mem {x : BitVec 64} (mem : x ∈ held b) : textOf b ≠ 0 ∧ x = textOf b := by
  unfold held at mem
  split at mem
  · cases mem
  · exact ⟨‹_›, List.mem_singleton.mp mem⟩

section Entry
variable {target pc : BitVec 64} (ground : Ground own E s) (before : StaysFor own.leaves s origin) (now : Between own s h origin w b xs)
  (arg0 : w.g[0] = at_ s) (arg1 : w.g[1] = n) (fit : xs.length ≤ n.toNat ∧ 0 < n.toNat) (e : PathCall.Entry E target pc origin w v)
include ground now arg0 e
theorem entry_block : own.OwesBlock h v told := by
  have text := entry_text ground now arg0 e
  refine ⟨fun x mx => ?_, ?_⟩
  · rw [List.mem_singleton.mp mx, text]
    exact now.ours
  · simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil]
    split <;> simp
theorem entry_changes (q : BitVec 64) (hit : (grow.contract growModel header.caller 0 own h).Changes v q) : own.bytes h q ∨ own.Taken h v told q ∨ Claim.bytes (at_ s) 24 q := by
  rcases hit with (⟨_, lib⟩ | ⟨E', m', _, a, ma, wr, inside⟩) | taken
  · exact .inl lib
  · rw [written ma wr, entry_box arg0 e] at inside
    exact .inr (.inr inside)
  · exact .inr (.inl taken)
theorem entry_whole {q : BitVec 64} (hit : own.Taken h v told q) : own.whole q := (entry_block ground now arg0 e).taken_whole now.tidy hit
include before arg1 fit
theorem entry_owes : (grow.contract growModel header.caller 0 own h).Owes 4096 E v := by
  have finds := entry_finds ground before now arg0 arg1 e fit
  have x0 := entry_box arg0 e
  have text := entry_text ground now arg0 e
  have lent (q : BitVec 64) (hit : Claim.bytes (below v 4096) 4096 q) : Library.Stack (32 + 4096) s q := by
    refine Library.lent_in (room := 4096) now.sp ?_
    have : v.regs.SP_EL0 = w.sp := e.snap.2.2.1
    unfold below at hit
    rw [this] at hit
    exact hit
  have three : (⟨true, below v 4096, 4096⟩ : Area) :: growSays.areas 0 v (given b xs) = [⟨true, below v 4096, 4096⟩, ⟨true, at_ s, 24⟩, ⟨false, textOf b, xs.length⟩] := by
    show [(⟨true, below v 4096, 4096⟩ : Area), ⟨true, arg 64 v 0, 24⟩, ⟨false, Place.address v old, 1 * xs.length⟩] = _
    rw [x0, text, Nat.one_mul]
  refine ⟨⟨⟨fun w mw => ?_, nofun, given b xs, finds, ?_, fun _ a ma q hit lib => ?_⟩, fun m' _ a ma wr q hit x mx inside => ?_⟩, entry_block ground now arg0 e⟩
  · rw [List.mem_singleton.mp mw]; exact .inl rfl
  · rw [three]
    intro i j hi hj lt
    simp only [List.length_cons, List.length_nil] at hi hj
    refine .inr (.inl ?_)
    have cases3 : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases cases3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact apart_of fun q inside hit => ground.apart q inside (lent q hit)
    · exact apart_of fun q inside hit => (now.mine q inside).2.1 (lent q hit)
    · exact apart_of fun q inside hit => (now.mine q inside).2.2 hit
  · rw [three] at ma
    rcases List.mem_cons.mp ma with rfl | ma
    · exact ground.clear q (lent q hit) (now.within q lib)
    rcases List.mem_cons.mp ma with rfl | ma
    · exact ground.away q hit (now.within q lib)
    · rw [List.mem_singleton.mp ma] at hit
      exact (now.mine q hit).1 lib
  · rw [written ma wr, x0] at hit
    rw [List.mem_singleton.mp mx, text] at inside
    exact ground.away q hit (now.tidy.block_whole now.ours inside)
end Entry

/-- **One call of `grow`.** It finds the box with `b` and the text `xs`, and asks for `n` bytes. -/
theorem grow_call {Done : History → State → Prop} {pc : BitVec 64} {offset : Nat} (good : E.Safe) (det : CodeDet E.code) (assume : GrowHolds own E s m)
    (site : Library.Site plan E [0x10000240] s pc 0x10000240 4096 w) (place : offset ∈ grow.calls) (atPC : pc = 0 + BitVec.ofNat 64 offset)
    (ground : Ground own E s) (inScope : ∀ q, Claim.bytes (at_ s) 24 q → touch s m h q) (now : Between own s h origin w b xs)
    (arg0 : w.g[0] = at_ s) (arg1 : w.g[1] = n) (fit : xs.length ≤ n.toNat ∧ 0 < n.toNat)
    (none : ∀ v t r z, own.GoesOn h ⟨0, v, t, r⟩ told → r.new = [] → r.gone = [] → Between own s (⟨0, v, t, r⟩ :: h) t z b xs → z.g[0].setWidth 32 = 0#32 →
      StaysFor (fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) origin t → (∀ q, KitMem.Untagged q → own.Block h (textOf b) q → (w.V q).isSome = true → z.V q = w.V q) → z.V = memory t →
      HeapRest plan E (touch s m) (calls s own) own Done s t (⟨0, v, t, r⟩ :: h) (pc + 4#64) z)
    (one : ∀ v t r z p, own.GoesOn h ⟨0, v, t, r⟩ told → r.new = [(p, n.toNat)] → r.gone = held b → p ≠ 0#64 → Between own s (⟨0, v, t, r⟩ :: h) t z (fields p (lenOf b) n) xs → z.g[0].setWidth 32 = 1#32 →
      Usable t p n.toNat → (∀ q, Claim.bytes p n.toNat q → own.Block (⟨0, v, t, r⟩ :: h) p q) → z.V = memory t →
      HeapRest plan E (touch s m) (calls s own) own Done s t (⟨0, v, t, r⟩ :: h) (pc + 4#64) z) :
    HeapRest plan E (touch s m) (calls s own) own Done s origin h pc w := by
  refine HeapRest.stays fun before => ?_
  obtain ⟨_, _, ask⟩ := assume (show (0x10000240 : BitVec 64) ≠ 0#64 by decide)
  have grant := Library.StackGiven.frame ground.stack (by decide) (by decide)
  refine HeapRest.callTells (k := 0) (distance := 0x10000240) (Also := fun v t r => grow.says.Fits 0 own h v t r growModel) (c := grow.contract growModel header.caller 0 own h)
    (f := grow.far 0 own s) good det site rfl rfl rfl rfl ?_ (fun q l => ground.clear q (Library.lent_in now.sp l)) now.tidy now.within ?_ ?_ ?_
  · rw [atPC]
    exact List.mem_map.mpr ⟨offset, place, rfl⟩
  · intro v came owed c changes
    rw [atPC] at came
    exact ask .call offset place h v came owed c (fun _ => changes)
  · intro v e
    exact ⟨entry_owes ground before now arg0 arg1 fit e, entry_block ground now arg0 e, fun q hit => (entry_changes ground now arg0 e q hit).imp_right (.imp_right (inScope q))⟩
  intro v t r z e _ goes fits zg zV after _
  have goes : own.GoesOn h ⟨0, v, t, r⟩ told := goes
  have due := entry_block ground now arg0 e
  have x0 := entry_box arg0 e
  have text := entry_text ground now arg0 e
  have view := entry_view e
  have tidy := goes.tidy now.tidy
  have within := goes.within now.tidy now.within due
  have moved := entry_changes ground now arg0 e
  have whole {q : BitVec 64} (hit : own.Taken h v told q) := entry_whole ground now arg0 e hit
  have saved : ∀ j (hj : j < 31), 20 ≤ j → j < 29 → z.g[j] = s.regs.gpr[j] := fun j hj lo hi => (after.saved j hj (by omega) (by omega)).trans (now.saved j hj lo hi)
  have x19 := (after.saved 19 (by decide) (by decide) (by decide)).trans now.x19
  have slots : Slots s z.V := now.slots.after after now.sp grant fun q change inside => by
    have low := Library.frame_stack (room := 4096) inside
    rcases moved q change with a | a | a
    · exact ground.clear q low (now.within q a)
    · exact ground.clear q low (whole a)
    · exact ground.apart q a low
  have far : ∀ q, KitMem.Untagged q → (memory s q).isSome = true → ¬ own.whole q → ¬ Library.Stack (32 + 4096) s q → ¬ Claim.bytes (at_ s) 24 q → z.V q = memory s q := by
    intro q lo has no out nb
    have old := now.far q lo has no out nb
    refine (after.same q lo (by rw [old]; exact has) (fun change => ?_) (fun l => out (Library.lent_in now.sp l))).trans old
    rcases moved q change with a | a | a
    · exact no (now.within q a)
    · exact no (whole a)
    · exact nb a
  obtain ⟨out, val, new, bytesNew, ans, _, left⟩ := Described.Deals.answer_back (c := ⟨0, v, t, r⟩) fits (entry_finds ground before now arg0 arg1 e fit)
  have box := left.1.1
  rcases val with ⟨rfl, gone⟩ | ⟨p, nz, gone, rfl⟩
  · -- No memory.
    have gone : r.gone = [] := gone
    have new : r.new = [] := new
    have box : Holds3 z.V (at_ s) b := by
      rw [zV, ← x0]
      exact box.1
    have stays : StaysFor (fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) origin t :=
      (StaysFor.ofWalks e.snap.1).trans (goes.2.2.2.1.weaken fun q hit => hit.imp_left fun no => ⟨no, fun ⟨x, mx, _⟩ => by
        have mx : x ∈ r.gone := mx
        rw [gone] at mx; cases mx⟩)
    have bytes (q : BitVec 64) : own.bytes (⟨0, v, t, r⟩ :: h) q ↔ own.bytes h q := by
      refine ((goes.no_new new).1 q).trans ⟨fun x => ?_, .inl⟩
      rcases x with x | ⟨x, mx, _⟩
      · exact x
      · have mx : x ∈ r.gone := mx
        rw [gone] at mx
        cases mx
    have block (q : BitVec 64) (lo : KitMem.Untagged q) (hit : own.Block h (textOf b) q) (has : (w.V q).isSome = true) : z.V q = w.V q := by
      have := goes.2.2.2.2 old (List.mem_singleton_self _) (by show _ ∉ r.gone; rw [gone]; exact List.not_mem_nil) q (by rw [text]; exact hit) (by rw [view q lo]; exact has)
      rw [zV, ← view q lo]
      exact this
    refine none v t r z goes new gone ⟨after.sp.trans now.sp, saved, x19, slots, box, far, ?_, now.len, now.low, ?_, ?_, tidy, within, ?_⟩ ?_ stays block zV
    · refine text_move (fun q hit => ?_) now.text
      have lo : KitMem.Untagged q := by
        obtain ⟨i, hi, rfl⟩ := hit
        exact Library.untagged_at now.low hi
      have has : (w.V q).isSome = true := by
        obtain ⟨i, hi, rfl⟩ := hit
        rw [now.text i hi]; rfl
      by_cases inside : own.Block h (textOf b) q
      · exact block q lo inside has
      · obtain ⟨lib, stk, nb⟩ := now.mine q hit
        refine after.same q lo has (fun change => ?_) fun l => stk (Library.lent_in now.sp l)
        rcases moved q change with a | ⟨x, mx, _, a⟩ | a
        · exact lib a
        · rw [List.mem_singleton.mp mx, text] at a
          exact inside a
        · exact nb a
    · exact fun i hi => stays.normal _ (.inl (now.mine _ ⟨i, hi, rfl⟩).1) (now.normal i hi)
    · exact fun q hit => ⟨fun a => (now.mine q hit).1 ((bytes q).mp a), (now.mine q hit).2⟩
    · exact now.ours.imp_right fun ours => goes.ours_still ours (by show _ ∉ r.gone; rw [gone]; exact List.not_mem_nil)
    · rw [zg]; exact ans
  · -- A new block.
    have size : (seen growSays.floats v).x 1 = n := entry_size arg1 e
    rw [size] at new bytesNew box
    have gone : r.gone = held b := gone
    have new : r.new = [(p, n.toNat)] := by
      refine new.trans ?_
      show [(p, (filled xs n.toNat).length)] = _
      rw [filled_length fit.1]
    have box : Holds3 z.V (at_ s) (fields p (lenOf b) n) := by
      rw [zV, ← x0]
      exact box.1
    obtain ⟨_, k, fresh⟩ := goes.one_new (p := p) (n := n.toNat) new
    have from_ (q : BitVec 64) (hit : Claim.bytes p xs.length q) : own.whole q ∧ ¬ own.bytes (⟨0, v, t, r⟩ :: h) q := by
      have all := heap_prefix (Nat.le_trans fit.1 fresh.size.1) hit
      refine ⟨?_, fun lib => ((fresh.bytes q).mp lib).2 all⟩
      rcases fresh.outOf q all with lib | ⟨x, mx, block⟩
      · exact now.within q lib
      · have mx : x ∈ r.gone := mx
        rw [gone] at mx
        rw [(held_mem mx).2] at block
        exact now.tidy.block_whole now.ours block
    refine one v t r z p goes new gone nz ⟨after.sp.trans now.sp, saved, x19, slots, box, far, ?_, now.len, ?_, ?_, ?_, tidy, within, ?_⟩ ?_ fresh.usable
      (fun q hit => ⟨k, (fresh.given p k).mpr (.inr ⟨rfl, rfl⟩), heap_prefix fresh.size.1 hit⟩) zV
    · intro i hi
      rw [zV]
      exact bytesNew _ (List.mem_singleton_self _) i xs[i] (filled_get hi)
    · have a := fresh.size
      have c := fit.1
      show p.toNat + xs.length ≤ 2^55
      omega
    · exact fun i hi => fresh.usable.read.normal i (Nat.lt_of_lt_of_le hi fit.1)
    · exact fun q hit => ⟨(from_ q hit).2, fun a => ground.clear q a (from_ q hit).1, fun a => ground.away q a (from_ q hit).1⟩
    · exact .inr (goes.ours_new now.tidy now.within due new)
    · rw [zg]; exact ans
end

section

variable {E : Env} {s t u v origin : State} {own : Own} {plan : AccessPlan} {h : History} {w : StateSnap} {b : Fields} {xs : List (BitVec 8)} {n p : BitVec 64} {m : header.Held}

/-! ## The blocks of the caller -/
theorem handed_same (x : header.Seen) (m : header.Held) : handedFrom header handedOver x m = blocks m := by
  have field : Joint.pointerIn header.blocks x.x m.blocks old = some (textOf m.blocks.1) := congrArg some (BitVec.setWidth_eq (textOf m.blocks.1))
  have num : Handed.numberOf header.blocks m.blocks ⟨.reg 0, 16, 8⟩ = some (capOf m.blocks.1).toNat := rfl
  show Handed.From.block (Handed.numberOf header.blocks m.blocks) ({ pointer := old, size := { each := some (1, .field ⟨.reg 0, 16, 8⟩) } } : Handed.From) (Joint.pointerIn header.blocks x.x m.blocks old) ++ [] = _
  rw [field, List.append_nil]
  by_cases zero : textOf m.blocks.1 = 0#64
  · simp [Handed.From.block, blocks, zero]
  · simp [Handed.From.block, blocks, zero, Handed.Amount.of, Handed.eachOf, Handed.moreOf, Handed.Count.of, num, Handed.startOf_zero]

theorem no_blocks {c : Call} (zero : c.number = 0) (new : c.dealt.new = []) (gone : c.dealt.gone = []) :
    header.news [c] = [] ∧ header.still (blocks m) [c] = blocks m ∧ (header.gone (blocks m) [c]).map (·.1) = [] := by
  have a : header.assumed[c.number]? = some grow := by rw [zero]; rfl
  have e1 : c.new grow.outside = [] := new
  have e2 : c.gone grow.outside = [] := gone
  refine ⟨?_, ?_, ?_⟩
  · simp [Header.news, a, e1]
  · simp [Header.still, Header.took, a, e2]
  · simp [Header.gone, Header.took, a, e2]
theorem all_gone {h : History} {more : List (BitVec 64)} (took : header.took h = more ++ held m.blocks.1) :
    header.still (blocks m) h = [] ∧ (header.gone (blocks m) h).map (·.1) = held m.blocks.1 := by
  unfold Header.still Header.gone
  rw [took]
  by_cases zero : textOf m.blocks.1 = 0#64
  · simp [blocks, held, zero]
  · simp [blocks, held, zero]
theorem one_block {c d : Call} (zero : c.number = 0) (zero' : d.number = 0) (new : c.dealt.new = [(p, 64)]) (gone : c.dealt.gone = held m.blocks.1) (new' : d.dealt.new = []) (gone' : d.dealt.gone = []) :
    header.news [d, c] = [(p, 64)] ∧ header.took [d, c] = [] ++ held m.blocks.1 := by
  have a : header.assumed[c.number]? = some grow := by rw [zero]; rfl
  have a' : header.assumed[d.number]? = some grow := by rw [zero']; rfl
  have e1 : c.new grow.outside = [(p, 64)] := new
  have e2 : c.gone grow.outside = held m.blocks.1 := gone
  have e3 : d.new grow.outside = [] := new'
  have e4 : d.gone grow.outside = [] := gone'
  constructor
  · simp [Header.news, a, a', e1, e3, e4]
  · simp [Header.took, a, a', e2, e4]
theorem two_blocks {c d : Call} {q : BitVec 64} (zero : c.number = 0) (zero' : d.number = 0) (new : c.dealt.new = [(p, 64)]) (gone : c.dealt.gone = held m.blocks.1) (new' : d.dealt.new = [(q, 128)]) (gone' : d.dealt.gone = [p]) :
    header.news [d, c] = [(q, 128)] ∧ header.took [d, c] = [p] ++ held m.blocks.1 := by
  have a : header.assumed[c.number]? = some grow := by rw [zero]; rfl
  have a' : header.assumed[d.number]? = some grow := by rw [zero']; rfl
  have e1 : c.new grow.outside = [(p, 64)] := new
  have e2 : c.gone grow.outside = held m.blocks.1 := gone
  have e3 : d.new grow.outside = [(q, 128)] := new'
  have e4 : d.gone grow.outside = [p] := gone'
  constructor
  · simp [Header.news, a, a', e1, e3, e4]
  · simp [Header.took, a, a', e2, e4]

/-! ## The end -/
theorem no_of_apart {p q x : BitVec 64} {n k : Nat} (small : n ≤ 2 ^ 55) (h : Versions.Apart p n q k) (a : Claim.bytes p n x) (b : Claim.bytes q k x) : False := by
  obtain ⟨i, hi, rfl⟩ := a
  obtain ⟨j, hj, e⟩ := b
  have := h j hj
  rw [← e, BitVec.add_comm p, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at this
  omega
theorem holdsBut_of {base errnoAt : BitVec 64} {V : Bytes} {l : header.Left} (x : l.Holds base errnoAt s V m) (gone : List (BitVec 64 × Nat)) : l.HoldsBut base errnoAt s V m gone := by
  cases gone with
  | nil => exact x
  | cons => exact ⟨V, fun _ _ => rfl, x⟩
theorem box_after {V : Bytes} (x : Holds3 V (at_ s) b) : WrittenBlock s (box .update) V b := by
  refine ⟨x, ⟨fun _ _ => .inl rfl, fun _ _ => .inl rfl, fun _ _ => .inl rfl, trivial⟩, fun _ j hj no => absurd ?_ no⟩
  by_cases a : j < 8
  · exact ⟨_, List.mem_cons_self, Nat.zero_le _, a⟩
  by_cases c : j < 16
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, Nat.le_of_not_lt a, c⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), Nat.le_of_not_lt c, hj⟩

theorem finish {f z : StateSnap} {g : Vector (BitVec 64) 31} {r : BitVec 32} {fresh : List Fresh} {gone : List (BitVec 64)}
    (l : Layout.Placed plan E image.enlargePC listing width) (good : E.Safe) (det : CodeDet E.code) (low : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret) (ground : Ground own E s)
    (now : Between own s h origin z b xs) (zV : z.V = memory origin)
    (fg : f.g = restored g s) (same : ∀ j (hj : j < 31), 20 ≤ j → j < 29 → g[j] = s.regs.gpr[j]) (f0 : g[0].setWidth 32 = r) (fsp : f.sp = s.regs.SP_EL0) (fV : f.V = z.V)
    (val : ∀ x, value x m (.returns ⟨r, (), ⟨(b, ()), ((), ()), (), (), (), ()⟩, fresh⟩ [] gone))
    (news : fresh.map (fun f => (f.at_, f.bytes.length)) = header.news h) (lost : gone = (header.gone (blocks m) h).map (·.1))
    (inside : ∀ f ∈ fresh, Usable origin f.at_ f.bytes.length ∧ (∀ i < f.bytes.length, (z.V (f.at_ + BitVec.ofNat 64 i)).isSome = true) ∧ ∀ (i : Nat) (x : BitVec 8), f.bytes[i]? = some (some x) → z.V (f.at_ + BitVec.ofNat 64 i) = some x)
    (kept : StaysFor own.leaves s origin → StaysFor (own.leavesWith (header.still (blocks m) h)) s origin)
    (others : ∀ q, KitMem.Untagged q → (memory s q).isSome = true → own.whole q → InBlocks (header.still (blocks m) h) q → z.V q = memory s q) :
    HeapRest plan E (touch s m) (calls s own) own (fun h t => (header.vectors.any = true → Simd.Enabled t) ∧ (true = true → header.Follows 0 own E value s m h) ∧ ∃ e, value (header.seen s (header.replies own h)) m e ∧ (true = true → header.Arrives 0 E s t e) ∧
      header.Holds 0 s own m 4128 (header.allAreas 0 s () 4128 m ++ header.errnoArea own) (blocks m) h t e) s origin h (site image 14) f := by
  obtain ⟨g0, regs⟩ := restored_regs same
  refine HeapRest.finish good det (Layout.checkedRet l (i := 14) (by decide +kernel)) low (by rw [fg]; exact (regs 30 (by decide) (by decide)).trans link) ?_
  intro endState stop floats stays snap
  classical
  let V : Bytes := fun q => if KitMem.Untagged q then z.V q else memory s q
  have at_low {q : BitVec 64} (lo : KitMem.Untagged q) : V q = z.V q := ite_eq_left lo
  have view (q : BitVec 64) (lo : KitMem.Untagged q) : memory endState q = z.V q := (snap.2.2.2.2 q lo).trans (congrFun fV q)
  refine ⟨nofun, fun _ => follows_none rfl .., _, val _, fun _ => ⟨stop, floats⟩, restored g s, V, ⟨?_, ?_, ?_⟩, ?_, ?_, rfl, ?_, nofun, trivial, trivial, ?_, ?_⟩
  · rw [news]
  · rw [lost]
  · intro f mf
    obtain ⟨use, there, bytes⟩ := inside f mf
    refine ⟨Walks.usable snap.1 use fun i hi => ?_, fun i x hx => ?_⟩
    · rw [view _ (Library.untagged_at use.read.low hi)]
      exact there i hi
    · have hi : i < f.bytes.length := (List.getElem?_eq_some_iff.mp hx).1
      rw [at_low (Library.untagged_at use.read.low hi)]
      exact bytes i x hx
  · exact ⟨(kept stays).trans (.ofWalks snap.1), snap.2.1.trans fg, snap.2.2.1.trans fsp, trivial, fun q lo => (view q lo).trans (at_low lo).symm⟩
  · intro j hj ge ne
    exact regs j hj (by have : 18 ≤ j := ge; omega)
  · have : (restored g s)[0].setWidth 32 = r := by rw [g0]; exact f0
    exact this
  · intro q has outside no
    by_cases lo : KitMem.Untagged q
    · rw [at_low lo]
      by_cases wh : own.whole q
      · exact others q lo has wh (no rfl wh)
      · exact now.far q lo has wh (fun stk => outside _ (List.mem_append_left _ List.mem_cons_self) rfl stk)
          (fun hit => outside (⟨true, at_ s, 24⟩ : Area) (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl hit)
    · exact ite_eq_right lo
  · refine holdsBut_of ?_ _
    have boxed : Holds3 V (at_ s) b := by
      refine holds_move (fun q hit => ?_) now.box
      by_cases lo : KitMem.Untagged q
      · exact at_low lo
      · obtain ⟨i, hi, rfl⟩ := hit
        exact absurd (Library.untagged_at ground.write.low hi) lo
    exact ⟨⟨box_after boxed, trivial⟩, ⟨trivial, trivial⟩, trivial, trivial, trivial, trivial⟩
end

section

variable {E : Env} {s t u v origin : State} {own : Own} {plan : AccessPlan} {h : History} {w z : StateSnap} {b : Fields} {xs : List (BitVec 8)} {n p : BitVec 64} {m : header.Held}

theorem noFar (only : OnlyThese plan [code]) : NoFar plan (calls s own) := by
  intro f mf x row
  obtain rfl := List.mem_singleton.mp mf
  obtain ⟨c, mc, i, hi, e⟩ := only _ _ row
  obtain rfl := List.mem_singleton.mp mc
  have outside : ∀ i : Fin code.text.count, (0x10000240#64) ≠ Layout.pc code.pc code.text i := by
    decide +kernel
  exact outside ⟨i, hi⟩ e
theorem filled_inv {k i : Nat} {x : BitVec 8} (e : (filled xs k)[i]? = some (some x)) : ∃ hi : i < xs.length, x = xs[i] := by
  unfold filled at e
  by_cases hi : i < xs.length
  · rw [List.getElem?_append_left (by simpa using hi)] at e
    exact ⟨hi, by simpa [hi] using e.symm⟩
  · rw [List.getElem?_append_right (by simpa using hi), List.getElem?_replicate] at e
    split at e <;> simp at e

/-- What the caller gives, in the words of the proof. -/
structure Start (own : Own) (E : Env) (s : State) (m : header.Held) : Prop where
  ground : Ground own E s
  now : Between own s [] s (entryOut s) m.blocks.1 (m.arrays.1.take (lenOf m.blocks.1).toNat)
  short : (m.arrays.1.take (lenOf m.blocks.1).toNat).length ≤ 64
  whole : ∀ q, InBlocks (blocks m) q → own.whole q
  given : ∀ q, InBlocks (blocks m) q → own.Block [] (textOf m.blocks.1) q
  boxed : ∀ h q, Claim.bytes (at_ s) 24 q → touch s m h q

theorem start_of (bg : BlockGiven (box .update) E s m.blocks.1) (ag : ArrayGiven (whole .read) E s m.arrays.1) (room : allowed (header.seen s) m) (heap : HeapGiven own E (blocks m)) (st : own.Starts (blocks m))
    (away : AwayOr own 4128 s (blocks m) (header.allAreas 0 s () 4128 m)) (meet : ApartAll [] (header.allAreas 0 s () 4128 m ++ header.errnoArea own)) (stack : StackGiven (32 + 4096) E s) : Start own E s m := by
  have boxed : Holds3 (memory s) (at_ s) m.blocks.1 := (bg.read (.inr rfl)).2.1
  have words := holds_words.mp boxed
  have nz : arg 64 s 0 ≠ 0 := bg.some
  have text : Place.address s old = textOf m.blocks.1 := by
    show (if arg 64 s 0 = 0 then 0 else number (memory s) (arg 64 s 0 + BitVec.ofNat 64 0) 8) = _
    rw [ite_eq_right nz]
    exact number_of_view words.1
  have count : m.arrays.1.length = (capOf m.blocks.1).toNat := by
    have := ag.count
    change (if arg 64 s 0 = 0 then 0 else (number (memory s) (arg 64 s 0 + BitVec.ofNat 64 16) 8).toNat) = _ at this
    rw [ite_eq_right nz, number_of_view words.2.2] at this
    exact this.symm
  have low : (textOf m.blocks.1).toNat + m.arrays.1.length ≤ 2^55 := by
    have := ag.low
    change (Place.address s old).toNat + 1 * m.arrays.1.length ≤ 2^55 at this
    rwa [text, Nat.one_mul] at this
  obtain ⟨read, bytes⟩ := ag.read (.inl rfl)
  change Access.ReadGrant s (Place.address s old) (1 * m.arrays.1.length) at read
  change StoreLoop.Words (memory s) (Place.address s old) 1 m.arrays.1 at bytes
  rw [text, Nat.one_mul] at read
  rw [text] at bytes
  have bytes := text_words.mp bytes
  have three : header.allAreas 0 s () 4128 m = [⟨true, below s 4128, 4128⟩, ⟨true, at_ s, 24⟩, ⟨false, textOf m.blocks.1, m.arrays.1.length⟩] := by
    show [(⟨true, below s 4128, 4128⟩ : Area), ⟨true, at_ s, 24⟩, ⟨false, Place.address s old, 1 * m.arrays.1.length⟩] = _
    rw [text, Nat.one_mul]
  have meet : ApartAll [] [(⟨true, below s 4128, 4128⟩ : Area), ⟨true, at_ s, 24⟩, ⟨false, textOf m.blocks.1, m.arrays.1.length⟩] := by
    rw [← three]
    exact (List.append_nil (header.allAreas 0 s () 4128 m)) ▸ meet
  have p01 (q : BitVec 64) (a : Claim.bytes (below s 4128) 4128 q) (c : Claim.bytes (at_ s) 24 q) : False := by
    rcases meet 0 1 (by simp) (by simp) (by decide) with ⟨e, _⟩ | e | ⟨e, _⟩ | e
    · cases e
    · exact no_of_apart (show (4128 : Nat) ≤ 2^55 by decide) e a c
    · cases e
    · cases e
  have p02 (q : BitVec 64) (a : Claim.bytes (below s 4128) 4128 q) (c : Claim.bytes (textOf m.blocks.1) m.arrays.1.length q) : False := by
    rcases meet 0 2 (by simp) (by simp) (by decide) with ⟨e, _⟩ | e | ⟨e, _⟩ | e
    · cases e
    · exact no_of_apart (show (4128 : Nat) ≤ 2^55 by decide) e a c
    · cases e
    · cases e
  have p12 (q : BitVec 64) (a : Claim.bytes (at_ s) 24 q) (c : Claim.bytes (textOf m.blocks.1) m.arrays.1.length q) : False := by
    rcases meet 1 2 (by simp) (by simp) (by decide) with ⟨e, _⟩ | e | ⟨e, _⟩ | e
    · cases e
    · exact no_of_apart (show (24 : Nat) ≤ 2^55 by decide) e a c
    · cases e
    · cases e
  have acc := heap.accounted st
  have whole (q : BitVec 64) (hit : InBlocks (blocks m) q) : own.whole q := by
    obtain ⟨b, mb, x⟩ := hit
    obtain ⟨j, le, _, _, all⟩ := acc.given b mb
    exact all _ (heap_prefix le x)
  have member {b : BitVec 64 × Nat} (mb : b ∈ blocks m) : b = (textOf m.blocks.1, m.arrays.1.length) := by
    unfold blocks at mb
    split at mb
    · cases mb
    · rw [List.mem_singleton.mp mb, count]
  have inText (q : BitVec 64) (hit : InBlocks (blocks m) q) : Claim.bytes (textOf m.blocks.1) m.arrays.1.length q := by
    obtain ⟨b, mb, x⟩ := hit
    rw [member mb] at x
    exact x
  have given (q : BitVec 64) (hit : InBlocks (blocks m) q) : own.Block [] (textOf m.blocks.1) q := by
    obtain ⟨b, mb, x⟩ := hit
    obtain ⟨j, le, _, g, _⟩ := acc.given b mb
    have e := member mb
    rw [show b.1 = textOf m.blocks.1 by rw [e]] at g x
    exact ⟨j, g, heap_prefix le x⟩
  have split {q : BitVec 64} (mem : InAreas (header.allAreas 0 s () 4128 m) q) := away.split mem
  have ground : Ground own E s := by
    refine ⟨fun q hit => ?_, fun q hit => ?_, fun q a c => p01 q c a, bg.some, bg.aligned, bg.write nofun, stack⟩
    · rcases split ⟨_, List.mem_cons_self, hit⟩ with a | a
      · exact a
      · exact (p02 q hit (inText q a)).elim
    · rcases split ⟨(⟨true, at_ s, 24⟩ : Area), by rw [three]; exact List.mem_cons_of_mem _ List.mem_cons_self, hit⟩ with a | a
      · exact a
      · exact (p12 q hit (inText q a)).elim
  have effect := (entry_memory s).2
  have view (q : BitVec 64) (no : ¬ Library.Stack (32 + 4096) s q) : (entryOut s).V q = memory s q := Library.outside_frame (room := 4096) effect q no
  have fits : (lenOf m.blocks.1).toNat ≤ m.arrays.1.length := count ▸ room.1
  have length : (m.arrays.1.take (lenOf m.blocks.1).toNat).length = (lenOf m.blocks.1).toNat := by
    rw [List.length_take]
    exact Nat.min_eq_left fits
  have regs := entry_regs s
  refine ⟨ground, ⟨stack_at s, regs.2.2.2, regs.2.2.1, (entry_memory s).1, holds_move (fun q hit => view q (ground.apart q hit)) boxed, fun q _ _ _ out _ => view q out, ?_, length, ?_, ?_, ?_, heap.tidy, st.within, ?_⟩, ?_, whole, given, ?_⟩
  · intro i hi
    have hi' : i < m.arrays.1.length := by rw [length] at hi; omega
    rw [view _ fun a => p02 _ a ⟨i, hi', rfl⟩, bytes i hi', List.getElem_take]
  · rw [length]; omega
  · intro i hi
    exact read.normal i (by rw [length] at hi; omega)
  · intro q hit
    have hit : Claim.bytes (textOf m.blocks.1) m.arrays.1.length q := heap_prefix (by rw [length]; exact fits) hit
    refine ⟨fun lib => ?_, fun a => p02 q a hit, fun a => p12 q a hit⟩
    rcases split ⟨(⟨false, textOf m.blocks.1, m.arrays.1.length⟩ : Area), by rw [three]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), hit⟩ with a | a
    · exact a (st.within q lib)
    · obtain ⟨j, g, x⟩ := given q a
      exact heap.tidy.out _ _ g q x lib
  · by_cases zero : textOf m.blocks.1 = 0#64
    · exact .inl zero
    · refine .inr (acc.ours (n := (capOf m.blocks.1).toNat) ?_)
      unfold blocks
      rw [ite_eq_right zero]
      exact List.mem_cons_self
  · rw [length]; exact room.2
  · intro h q hit
    refine .inl ⟨⟨(⟨true, at_ s, 24⟩ : Area), List.mem_append_left _ (by rw [three]; exact List.mem_cons_of_mem _ List.mem_cons_self), hit⟩, fun a => p12 q hit (inText q a)⟩

theorem stack_scope (from_ : Start own E s m) (h : History) {p : BitVec 64} {n a : Nat} (span : CertiFFI.Card.Interrupt.SpanAt (InFootX (frameBase s) 32) p n a) : CertiFFI.Card.Interrupt.SpanAt (touch s m h) p n a := by
  refine ⟨span.low, span.aligned, ?_⟩
  intro i hi
  have hit := Library.frame_stack (s := s) (F := 32) (room := 4096) (span.covers i hi)
  exact .inl ⟨⟨⟨true, below s 4128, 4128⟩, List.mem_append_left _ List.mem_cons_self, hit⟩, fun a => from_.ground.clear _ hit (from_.whole _ a)⟩

section Ways
variable {Done : History → State → Prop} (l : Layout.Placed plan E image.enlargePC listing width) (good : E.Safe) (det : CodeDet E.code) (apart : NoFar plan (calls s own)) (from_ : Start own E s m) (now : Between own s h origin z b xs)
include l good det apart from_ now
/-- The first call gave nothing: to the return. -/
theorem close1 (zero : z.g[0].setWidth 32 = 0#32)
    (rest : HeapRest plan E (touch s m) (calls s own) own Done s origin h (site image 14) (path1.out image z s.regs.gpr[19] s.regs.gpr[29] s.regs.gpr[30])) :
    HeapRest plan E (touch s m) (calls s own) own Done s origin h (site image 6) z := by
  have grant := Library.StackGiven.frame from_.ground.stack (by decide) (by decide)
  refine HeapRest.grant grant (fun q b => from_.ground.clear q (Library.frame_stack b)) fun grant' => ?_
  have sp : z.sp = frameBase s + BitVec.ofNat 64 0 := now.sp.trans (BitVec.add_zero _).symm
  have loc : baseOf (path1.after6 image z).g (path1.after6 image z).sp 31 + BitVec.ofInt 64 16 = frameBase s + BitVec.ofNat 64 16 := FrameSlots.move sp (by decide +kernel)
  have a := FrameSlots.grantAt grant' 16 8 8 (by decide) (by decide) (by decide) loc
  have c := FrameSlots.grantAt grant' 0 16 8 (by decide) (by decide) (by decide) sp
  exact HeapRest.path apart (path1.body (img := image) l good det origin _ z s.regs.gpr[19] s.regs.gpr[29] s.regs.gpr[30]
    ((CompareValue.cbzW z.g 0 (by decide) rfl).trans (decide_eq_true zero)) (stack_scope from_ h a.1) (FrameSlots.readWord grant' (by decide) loc now.slots.x19)
    (FrameSlots.aligned grant' 0 (by decide) sp) (stack_scope from_ h c.1) (FrameSlots.aligned grant' 0 (by decide) sp) (FrameSlots.readPair grant' (by decide) sp now.slots.fp now.slots.lr)) rest
/-- Behind the second call: to the return. -/
theorem close3 (rest : HeapRest plan E (touch s m) (calls s own) own Done s origin h (site image 14) (path3.out image z s.regs.gpr[19] s.regs.gpr[29] s.regs.gpr[30])) :
    HeapRest plan E (touch s m) (calls s own) own Done s origin h (site image 10) z := by
  have grant := Library.StackGiven.frame from_.ground.stack (by decide) (by decide)
  refine HeapRest.grant grant (fun q b => from_.ground.clear q (Library.frame_stack b)) fun grant' => ?_
  have sp : z.sp = frameBase s + BitVec.ofNat 64 0 := now.sp.trans (BitVec.add_zero _).symm
  have loc : baseOf (path3.after11 image z).g (path3.after11 image z).sp 31 + BitVec.ofInt 64 16 = frameBase s + BitVec.ofNat 64 16 := FrameSlots.move sp (by decide +kernel)
  have a := FrameSlots.grantAt grant' 16 8 8 (by decide) (by decide) (by decide) loc
  have c := FrameSlots.grantAt grant' 0 16 8 (by decide) (by decide) (by decide) sp
  exact HeapRest.path apart (path3.body (img := image) l good det origin _ z s.regs.gpr[19] s.regs.gpr[29] s.regs.gpr[30]
    (stack_scope from_ h a.1) (FrameSlots.readWord grant' (by decide) loc now.slots.x19)
    (FrameSlots.aligned grant' 0 (by decide) sp) (stack_scope from_ h c.1) (FrameSlots.aligned grant' 0 (by decide) sp) (FrameSlots.readPair grant' (by decide) sp now.slots.fp now.slots.lr)) rest
end Ways
theorem top_again (now : Between own s h origin z b xs) : z.sp + BitVec.ofInt 64 32 = s.regs.SP_EL0 := by
  rw [now.sp]
  exact BitVec.sub_add_cancel _ _
theorem flagged_low {x : BitVec 64} {r : BitVec 32} (e : x.setWidth 32 = r) (two : r = 0#32 ∨ r = 1#32) : (flagged x).setWidth 32 = r := by
  unfold flagged
  rw [e]
  rcases two with rfl | rfl <;> rfl

theorem works_written : WorksJoint header models 0 allowed (fun _ _ => 4128) none value (fun _ m => blocks m) := by
  refine ⟨nofun, ?_⟩
  intro plan E s l good det start own hid m hs prem
  obtain ⟨_, ⟨assume, _⟩, _, ⟨_, _, _, _, _, given, supply, _⟩, room, lent, meet, library, away, init, _⟩ := prem
  obtain ⟨heap, only⟩ := init rfl
  have stack : StackGiven (32 + 4096) E s := lent (show (4128 : Nat) ≠ 0 by decide)
  have from_ : Start own E s m := start_of given.1 supply.1 room heap (library rfl).2 (away rfl) meet stack
  have ask : GrowHolds own E s m := assume
  have there : ∃ word, E.code 0x10000240 word := (ask (show (0x10000240 : BitVec 64) ≠ 0#64 by decide)).1
  have grant := Library.StackGiven.frame stack (by decide) (by decide)
  have apart := noFar (own := own) (s := s) only
  have ground := from_.ground
  have a0 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) (loc0 s)
  have a3 := FrameSlots.grantAt grant 16 8 8 (by decide) (by decide) (by decide) (loc3 s)
  have regs := entry_regs s
  intro n ours all _ low link
  refine HeapRest.start (own := own) (scope := touch s m) (fars := calls s own) start (startSnap s) ?_
  refine HeapRest.path apart (path0.body (img := image) l good det s _ (initial s) (stack_scope from_ [] a0.1) (FrameSlots.aligned grant 2 (by decide) (FrameSlots.top _ 32)) a0.2
    (stack_scope from_ [] a3.1) a3.2 (FrameSlots.aligned grant 0 (by decide) (loc0 s))) ?_
  have site5 := Library.Site.of (library := [0x10000240]) (target := 0x10000240) (i := 5) l good (by decide +kernel) there List.mem_cons_self stack (stack_at s) (by decide) (by decide) (by decide)
  refine grow_call (offset := 0x10000154) good det ask site5 (by decide) (by decide +kernel) ground (from_.boxed []) from_.now regs.1 regs.2.1 ⟨from_.short, by decide⟩ ?_ ?_
  · -- No memory at the first call: nothing has changed.
    intro v t r z goes new gone now zero stays block zV
    obtain ⟨news, still, lost⟩ := no_blocks (m := m) (c := ⟨0, v, t, r⟩) rfl new gone
    refine close1 l good det apart from_ now zero ?_
    refine finish l good det low link ground now zV (last_g z) now.saved zero (show z.sp + BitVec.ofInt 64 32 = _ from top_again now) rfl (fun _ => .inl rfl) news.symm lost.symm nofun (fun _ => ?_) (fun q lo has wh hit => ?_)
    · rw [still]
      refine stays.weaken fun q hit => ?_
      have out : own.leaves q ∨ InBlocks (blocks m) q := by
        revert hit
        cases blocks m with
        | nil => exact .inl
        | cons => exact id
      rcases out with (no | err) | hit
      · exact .inl fun lib => no (from_.now.within q lib)
      · exact .inr err
      · obtain ⟨j, g, x⟩ := from_.given q hit
        exact .inl (from_.now.tidy.out _ _ g q x)
    · rw [still] at hit
      have same : (entryOut s).V q = memory s q := Library.outside_frame (room := 4096) (entry_memory s).2 q fun a => ground.clear q a wh
      exact (block q lo (from_.given q hit) (by rw [same]; exact has)).trans same
  -- The first call gave a block.
  intro v t r z p goes new gone nz now one use owned zV
  refine HeapRest.path apart (path2.body (img := image) l good det t _ z ((CompareValue.cbzW z.g 0 (by decide) rfl).trans (decide_eq_false (show ¬ z.g[0].setWidth 32 = 0#32 by rw [one]; decide)))) ?_
  have again := again_regs z
  have now' : Between own s [⟨0, v, t, r⟩] t (path2.out image z) (fields p (lenOf m.blocks.1) 64#64) (m.arrays.1.take (lenOf m.blocks.1).toNat) :=
    ⟨now.sp, fun j hj lo hi => (again.2.2 j hj (by omega)).trans (now.saved j hj lo hi), (again.2.2 19 (by decide) (by decide)).trans now.x19, now.slots, now.box, now.far, now.text, now.len, now.low, now.normal, now.mine, now.tidy, now.within, now.ours⟩
  have site9 := Library.Site.of (library := [0x10000240]) (target := 0x10000240) (i := 9) l good (by decide +kernel) there List.mem_cons_self stack now'.sp (by decide) (by decide) (by decide)
  have mine : held (fields p (lenOf m.blocks.1) 64#64) = [p] := ite_eq_right nz
  refine grow_call (offset := 0x10000164) good det ask site9 (by decide) (by decide +kernel) ground (from_.boxed _) now' (again.1.trans now.x19) again.2.1 ⟨Nat.le_trans from_.short (by decide), by decide⟩ ?_ ?_
  · -- No memory at the second: the block of the first stays.
    intro v2 t2 r2 z2 goes2 new2 gone2 now2 zero stays block zV2
    obtain ⟨news, took⟩ := one_block (m := m) (c := ⟨0, v, t, r⟩) (d := ⟨0, v2, t2, r2⟩) rfl rfl new gone new2 gone2
    obtain ⟨still, lost⟩ := all_gone took
    have size : (filled (m.arrays.1.take (lenOf m.blocks.1).toNat) 64).length = 64 := filled_length from_.short
    refine close3 l good det apart from_ now2 ?_
    have g0 : (z2.g.setIfInBounds 0 (flagged z2.g[0]))[0].setWidth 32 = 0#32 := by
      rw [Vector.getElem_setIfInBounds_self (by decide)]
      exact flagged_low zero (.inl rfl)
    have bytes (i : Nat) (hi : i < 64) : (z2.V (p + BitVec.ofNat 64 i)).isSome = true := by
      have before : (z.V (p + BitVec.ofNat 64 i)).isSome = true := by
        rw [zV]
        exact use.read.present i hi
      have same := block _ (Library.untagged_at use.read.low hi) (owned _ ⟨i, hi, rfl⟩) before
      rw [same]
      exact before
    refine finish l good det low link ground now2 zV2 (last_g' z2) (fun j hj lo hi => ?_) g0 (show z2.sp + BitVec.ofInt 64 32 = _ from top_again now2) rfl (fun _ => .inr (.inl ⟨p, nz, rfl⟩)) ?_ lost.symm ?_ (fun x => by rw [still]; exact x) (fun q _ _ _ hit => ?_)
    · rw [Vector.getElem_setIfInBounds_ne hj (by omega)]
      exact now2.saved j hj lo hi
    · rw [news]
      show [(p, (filled (m.arrays.1.take (lenOf m.blocks.1).toNat) 64).length)] = _
      rw [size]
    · intro f mf
      obtain rfl := List.mem_singleton.mp mf
      show Usable t2 p (filled _ 64).length ∧ (∀ i < (filled _ 64).length, _) ∧ _
      rw [size]
      refine ⟨StaysFor.usable (stays.weaken fun q hit => ?_) use fun i hi => ?_, bytes, fun i x e => ?_⟩
      · obtain ⟨k, g, a⟩ := owned q hit
        exact .inl (now.tidy.out _ _ g q a)
      · rw [← zV2]
        exact bytes i hi
      · obtain ⟨hi, rfl⟩ := filled_inv e
        exact now2.text i hi
    · rw [still] at hit
      obtain ⟨_, mb, _⟩ := hit
      cases mb
  · -- The second gave one, too.
    intro v2 t2 r2 z2 p2 goes2 new2 gone2 nz2 now2 one2 use2 _ zV2
    obtain ⟨news, took⟩ := two_blocks (m := m) (c := ⟨0, v, t, r⟩) (d := ⟨0, v2, t2, r2⟩) rfl rfl new gone new2 (gone2.trans mine)
    obtain ⟨still, lost⟩ := all_gone took
    have size : (filled (m.arrays.1.take (lenOf m.blocks.1).toNat) 128).length = 128 := filled_length (Nat.le_trans from_.short (by decide))
    refine close3 l good det apart from_ now2 ?_
    have g0 : (z2.g.setIfInBounds 0 (flagged z2.g[0]))[0].setWidth 32 = 1#32 := by
      rw [Vector.getElem_setIfInBounds_self (by decide)]
      exact flagged_low one2 (.inr rfl)
    refine finish l good det low link ground now2 zV2 (last_g' z2) (fun j hj lo hi => ?_) g0 (show z2.sp + BitVec.ofInt 64 32 = _ from top_again now2) rfl (fun _ => .inr (.inr ⟨p2, nz2, rfl⟩)) ?_ lost.symm ?_ (fun x => by rw [still]; exact x) (fun q _ _ _ hit => ?_)
    · rw [Vector.getElem_setIfInBounds_ne hj (by omega)]
      exact now2.saved j hj lo hi
    · rw [news]
      show [(p2, (filled (m.arrays.1.take (lenOf m.blocks.1).toNat) 128).length)] = _
      rw [size]
    · intro f mf
      obtain rfl := List.mem_singleton.mp mf
      show Usable t2 p2 (filled _ 128).length ∧ (∀ i < (filled _ 128).length, _) ∧ _
      rw [size]
      refine ⟨use2, fun i hi => ?_, fun i x e => ?_⟩
      · rw [zV2]
        exact use2.read.present i hi
      · obtain ⟨hi, rfl⟩ := filled_inv e
        exact now2.text i hi
    · rw [still] at hit
      obtain ⟨_, mb, _⟩ := hit
      cases mb

/-- The theorem, with the blocks that the caller hands over in the form that `check` reads. -/
theorem works : WorksJoint header models 0 allowed (fun _ _ => 4128) none value (handedFrom header handedOver) := by
  rw [show handedFrom header handedOver = fun _ m => blocks m from funext fun x => funext fun m => handed_same x m]
  exact works_written
end
end OpenDoor.enlarge
end
