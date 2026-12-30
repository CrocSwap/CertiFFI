/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.LibraryHeap
import CertiFFI.Card.Entry.CallSafety.JointHeapJump
import CertiFFI.Card.Entry.CallSafety.CompareValue
import CertiFFI.Card.Entry.CallSafety.TransferOps
import CertiFFI.Card.Entry.CallSafety.WorksWrite
import CertiFFI.Card.Entry.CallSafety.AnywhereConstants
import CertiFFI.Card.Entry.CallSafety.JointHeapVariable
import OpenDoor.cell.Paths
import OpenDoor.cell
/-! Our own example: `int *cell(int v) { int *p = do_malloc(4); if (p) *p = v; return p; }`, where `do_malloc` is a variable of the program that holds the address of the allocator. CONDITIONAL on `malloc`: assumed, not proved, is that the function whose address stands there does what C says of `malloc`. -/
noncomputable section
namespace OpenDoor.cell
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option autoImplicit false

/-! ## The header, and what the function gives back -/
/-- The variable: 8 bytes, the address of a function. `cell` only reads it. -/
def hook : Variable := ⟨"do_malloc", 0x20000, 8, [⟨0, 8, 1, []⟩], false⟩
/-- What stands behind the variable: a function that does what C says of `malloc`. 4608 bytes of stack are the author's number. -/
def malloc : Assumption := { entry := .behindVar 0x20000, room := 4608, calls := [0x24c], outside := .system (.gives (.reg 0)), says := .library .malloc }
abbrev header : Header := { code, vars := [hook], inputs := [⟨0, 0, 32, []⟩], assumed := [malloc], free18 := true, kept := 18, answer := .bits 0 0 64 }
/-- The address in the variable when `cell` is called. -/
def pointer (m : header.Held) : BitVec 64 := m.vars.1.1[0]
def left : header.Left := ⟨(), (), ((), ()), (), (), ()⟩
/-- The four bytes of a number, the lowest first. -/
def four (v : BitVec 32) : List (BitVec 8) := [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8]
/-- NULL, and nothing is left behind; or the address of a new block of 4 bytes that is the caller's, with `v` in it. The last part of `.returns` names EVERY new block that is left at the end. -/
def value (x : header.Seen) (_ : header.Held) (e : End header) : Prop :=
  e = .returns ⟨0#64, (), left, []⟩ ∨ ∃ p : BitVec 64, p ≠ 0#64 ∧ e = .returns ⟨p, (), left, [⟨p, (four ((x.x 0).setWidth 32)).map some⟩]⟩
/-- Somebody has set the variable. -/
def allowed (_ : header.Seen) (m : header.Held) : Prop := pointer m ≠ 0#64
theorem header_sound : header.sound 4640 = true := by decide +kernel

/-! ## The proof -/
open IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Interrupt
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open KitMem (InFootX)
open Steps.cell
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
variable {base : BitVec 64} {E : Env} {s t : State} {m : header.Held} {own : Own} {plan : AccessPlan} {w z : StateSnap}

theorem site_ (base : BitVec 64) (i : Nat) : site (image base) i = base + BitVec.ofNat 64 (0x230 + 4 * i) := pc_moved rfl
abbrev target (base : BitVec 64) (s : State) : BitVec 64 := malloc.entry.start base s
abbrev calls (base : BitVec 64) (s : State) (own : Own) := [malloc.far base own s]
abbrev touch (base : BitVec 64) (s : State) (m : header.Held) := header.scope (header.allAreas base s () 4640 m ++ header.errnoArea own) []
abbrev frameBase (s : State) := s.regs.SP_EL0 - BitVec.ofNat 64 32
abbrev before (base : BitVec 64) (s : State) (m : header.Held) := path0.out (image base) (initial s) (pointer m)
abbrev arg32 (s : State) : BitVec 64 := (s.regs.gpr[0].setWidth 32).setWidth 64

/-! ### Registers up to the call -/
theorem pc_shift (base addr : BitVec 64) (t : Listing.Text) (i : Nat) : Layout.pc (base + addr) t i = base + Layout.pc addr t i := by
  simp only [Layout.pc, BitVec.add_assoc]
theorem start_toNat {v : Variable} (low : base.toNat + v.at_ + v.size ≤ 2^55) : (v.start base).toNat = base.toNat + v.at_ := by
  rw [Variable.start, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : v.at_ < 2^64), Nat.mod_eq_of_lt (by omega)]
theorem lowBack (k : BitVec 32) : (k.setWidth 64).extractLsb' 0 32 = k := by
  apply BitVec.eq_of_toNat_eq
  have := k.isLt
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, Nat.shiftRight_zero]
  omega
theorem copyW (g : Vector (BitVec 64) 31) (rm rd : BitVec 5) (hm : rm.toNat < 31) :
    (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands ⟨0, 0, rm, 0, 31, rd⟩) (KitL1.onGpr g)).1 =
      BitVec.setWidth 64 (BitVec.setWidth 32 g[rm.toNat]) := by
  change BitVec.setWidth 64 (0#32 ||| (KitL1.rd32G rm g <<< (0 : Nat))) = _
  rw [BitVec.shiftLeft_zero, BitVec.zero_or, WordResult.read g rm hm]
  rfl
theorem load_at (page : base.toNat % 4096 = 0) (t : StateSnap) :
    baseOf (path0.after2 (image base) t).g (path0.after2 (image base) t).sp 1 + BitVec.ofInt 64 0 = base + 0x20000#64 := by
  have p : site (image base) 1 = base + BitVec.ofNat 64 0x234 := site_ base 1
  have e : (path0.after2 (image base) t).g[1] = KitL1.addrRelU true (AddressRelative.Adrp.operands ⟨0, 8, 1⟩) (snapRegs (site (image base) 1) (path0.after0 (image base) t).g (path0.after0 (image base) t).sp 0#4) := by
    unfold path0.after2 path0.after1
    exact (Vector.getElem_setIfInBounds_ne _ (by decide)).trans (Vector.getElem_setIfInBounds_self (by decide))
  show (path0.after2 (image base) t).g[1] + BitVec.ofInt 64 0 = _
  rw [e, p]
  exact adrp_off_moved page _ _ 0x234 _ 0 (by decide +kernel)
theorem regs_before (base : BitVec 64) (s : State) (m : header.Held) :
    (before base s m).g[0] = 4#64 ∧ (before base s m).g[1] = pointer m ∧ (before base s m).g[19] = arg32 s ∧
    ∀ j (hj : j < 31), 20 ≤ j → j < 29 → (before base s m).g[j] = s.regs.gpr[j] := by
  let img := image base
  let a4 := path0.after4 img (initial s) (pointer m)
  have e2 : ∃ a b, (path0.after2 img (initial s)).g = (s.regs.gpr.setIfInBounds 1 a).setIfInBounds 29 b := ⟨_, _, rfl⟩
  obtain ⟨a, b, e2⟩ := e2
  have e4 : a4.g = ((s.regs.gpr.setIfInBounds 1 a).setIfInBounds 29 b).setIfInBounds 1 (pointer m) := by
    show (path0.after2 img (initial s)).g.setIfInBounds 1 _ = _
    rw [e2, Transfer.loadX]
  have x0 : a4.g[0] = s.regs.gpr[0] := by simp [e4]
  have e5 : (path0.after5 img (initial s) (pointer m)).g = a4.g.setIfInBounds 19 (arg32 s) :=
    congrArg (a4.g.setIfInBounds 19 ·) ((copyW a4.g 0 19 (by decide)).trans (congrArg (fun v : BitVec 64 => (v.setWidth 32).setWidth 64) x0))
  have four_ : KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 4, 0⟩ : MoveWide.Fields) (path0.after5 img (initial s) (pointer m)).g = 4#64 := by
    change KitL1.moveWideG .MoveWideOp_Z ⟨1, 0, 4, 0⟩ (Vector.replicate 31 0) = 4#64
    decide +kernel
  have e6 : (before base s m).g = (path0.after5 img (initial s) (pointer m)).g.setIfInBounds 0 4#64 :=
    congrArg ((path0.after5 img (initial s) (pointer m)).g.setIfInBounds 0 ·) four_
  rw [e6, e5, e4]
  refine ⟨by simp, by simp, by simp, ?_⟩
  intro j hj lo hi
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]

/-! ### The frame -/
theorem loc0 (s : State) : (initial s).sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩ = frameBase s + BitVec.ofNat 64 0 :=
  FrameSlots.move (FrameSlots.top _ 32) (by decide +kernel)
theorem loc4 (base : BitVec 64) (s : State) (d : BitVec 64) :
    baseOf (path0.after3 (image base) (initial s) d).g (path0.after3 (image base) (initial s) d).sp 31 + BitVec.ofInt 64 16 = frameBase s + BitVec.ofNat 64 16 :=
  FrameSlots.move (loc0 s) (by decide +kernel)
theorem stack_at (base : BitVec 64) (s : State) (m : header.Held) : (before base s m).sp = frameBase s := (loc0 s).trans (BitVec.add_zero _)
structure Slots (s : State) (V : Bytes) : Prop where
  fp : Saved.Spill V (frameBase s + BitVec.ofNat 64 0) 8 s.regs.gpr[29]
  lr : Saved.Spill V (frameBase s + BitVec.ofNat 64 8) 8 s.regs.gpr[30]
  x19 : Saved.Spill V (frameBase s + BitVec.ofNat 64 16) 8 s.regs.gpr[19]
theorem Slots.transport {V W : Bytes} (sl : Slots s V) (eq : ∀ q, Library.Stack 4640 s q → W q = V q) : Slots s W := by
  have carry {k : Nat} {x : BitVec 64} (fit : k + 8 ≤ 32) (old : Saved.Spill V (frameBase s + BitVec.ofNat 64 k) 8 x) :
      Saved.Spill W (frameBase s + BitVec.ofNat 64 k) 8 x := by
    intro i hi
    refine (eq _ (Library.frame_stack (F := 32) (room := 4608) ?_)).trans (old i hi)
    exact ⟨k + i, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩
  exact ⟨carry (by decide) sl.fp, carry (by decide) sl.lr, carry (by decide) sl.x19⟩
theorem first_store (base : BitVec 64) (s : State) :
    (Saved.Spill (path0.after2 (image base) (initial s)).V (frameBase s + BitVec.ofNat 64 0) 8 s.regs.gpr[29] ∧
      Saved.Spill (path0.after2 (image base) (initial s)).V (frameBase s + BitVec.ofNat 64 8) 8 s.regs.gpr[30]) ∧
    Versions.Effect (memory s) (path0.after2 (image base) (initial s)).V (frameBase s) 32 := by
  have v : (path0.after2 (image base) (initial s)).V =
      patch (initial s).V ((initial s).sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩) 16
        (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 29 (KitL1.onGpr (initial s).g))
          (IsaWitness.Forms.Impl.LdstKit.storeData 64 30 (KitL1.onGpr (initial s).g))).extractLsb' (8 * j) 8) := rfl
  rw [v]
  exact ⟨FrameSlots.storePair (V := (initial s).V) ((Versions.storeReg (initial s).g 29 (by decide)).trans rfl) ((Versions.storeReg (initial s).g 30 (by decide)).trans rfl) (loc0 s),
    FrameSlots.effect (fun _ _ => rfl) (by decide) (by decide) (loc0 s) _⟩
theorem memory_before (base : BitVec 64) (s : State) (m : header.Held) :
    Slots s (before base s m).V ∧ Versions.Effect (memory s) (before base s m).V (frameBase s) 32 := by
  obtain ⟨⟨fp, lr⟩, e⟩ := first_store base s
  let a3 := path0.after3 (image base) (initial s) (pointer m)
  have x19 : a3.g[19] = s.regs.gpr[19] := by
    have e2 : ∃ a b c, a3.g = ((s.regs.gpr.setIfInBounds 1 a).setIfInBounds 29 b).setIfInBounds 1 c := ⟨_, _, _, rfl⟩
    obtain ⟨a, b, c, e2⟩ := e2
    simp [e2]
  have v : (before base s m).V = patch (path0.after2 (image base) (initial s)).V (baseOf a3.g a3.sp 31 + BitVec.ofInt 64 16) 8
      (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 19 (KitL1.onGpr a3.g))).extractLsb' (8 * j) 8) := rfl
  rw [v]
  exact ⟨⟨FrameSlots.carry fp (by decide) (by decide) (loc4 base s _) _, FrameSlots.carry lr (by decide) (by decide) (loc4 base s _) _,
    FrameSlots.storeWord ((Versions.storeReg _ 19 (by decide)).trans x19) (loc4 base s _)⟩, FrameSlots.effect e (by decide) (by decide) (loc4 base s _) _⟩

/-- Instruction 7, `blr x1`: the address in x1 is the one in the variable, and 4608 bytes of stack are left. -/
theorem callSite (l : Loaded (image base) plan E) (stack : StackGiven (32 + 4608) E s) (aim : target base s = pointer m) :
    Through.Site E [target base s] s (site (image base) 7) (target base s) 1 4608 (before base s m) := by
  have room : 4640 ≤ s.regs.SP_EL0.toNat := stack.room
  have level := stack.aligned
  have height := stack_at base s m
  refine ⟨l.code 7 (by decide), by decide, (regs_before base s m).2.1.trans aim.symm, List.mem_singleton_self _, l.resume (i := 7) (by decide), ?_, ?_, ?_⟩
  · have g := stack.bytes.slice 0 4608 (by decide)
    have e : below s (32 + 4608) + BitVec.ofNat 64 (16 * 0) = (before base s m).sp - BitVec.ofNat 64 4608 := by
      rw [height]
      unfold below frameBase
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    rwa [e] at g
  · rw [height]
    simp only [frameBase, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · rw [height]
    simp only [frameBase, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega

def Clear (own : Own) (s : State) := ∀ q, Library.Stack 4640 s q → ¬ own.whole q
def OutsideFrame (own : Own) (s : State) (V : Bytes) : Prop :=
  ∀ q, KitMem.Untagged q → (memory s q).isSome = true → ¬ own.whole q → ¬ Library.Stack 4640 s q → V q = memory s q
structure SavedFrame (own : Own) (s : State) (w : StateSnap) : Prop where
  sp : w.sp = frameBase s
  saved : ∀ j (hj : j < 31), 20 ≤ j → j < 29 → w.g[j] = s.regs.gpr[j]
  slots : Slots s w.V
  far : OutsideFrame own s w.V
theorem SavedFrame.afterCall {out : StateSnap} {changes : BitVec 64 → Prop} (frame : SavedFrame own s out) (after : AfterHeap 4608 out changes w)
    (clear : Clear own s) (grant : ByteBudget E s (frameBase s) 32) (lib : ∀ q, changes q → own.whole q) : SavedFrame own s w :=
  have off : ∀ q, changes q → ¬ InFootX (frameBase s) 32 q := fun q ch inside => clear q (Library.frame_stack (F := 32) (room := 4608) inside) (lib q ch)
  ⟨after.sp.trans frame.sp, fun j hj lo hi => (after.saved j hj (by omega) (by omega)).trans (frame.saved j hj lo hi),
   ⟨after.slot frame.sp grant (by decide) off (by decide) frame.slots.fp, after.slot frame.sp grant (by decide) off (by decide) frame.slots.lr,
    after.slot frame.sp grant (by decide) off (by decide) frame.slots.x19⟩, after.far frame.sp lib frame.far⟩
theorem stack_scope (h : History) {p : BitVec 64} {n a : Nat} (span : SpanAt (InFootX (frameBase s) 32) p n a) : SpanAt (touch (own := own) base s m h) p n a := by
  refine ⟨span.low, span.aligned, fun i hi => ?_⟩
  exact .inl ⟨⟨⟨true, below s 4640, 4640⟩, List.mem_append_left _ List.mem_cons_self, Library.frame_stack (s := s) (F := 32) (room := 4608) (span.covers i hi)⟩, nofun⟩

/-! ### The end, for both ways -/
def finalMem (s : State) (z : StateSnap) : Bytes := fun q => @ite _ (KitMem.Untagged q) (Classical.propDecidable _) (z.V q) (memory s q)
theorem finalMem_untagged {q : BitVec 64} (lo : KitMem.Untagged q) : finalMem s z q = z.V q := by simp only [finalMem, ite_eq_left lo]
theorem finalMem_tagged {q : BitVec 64} (hi : ¬ KitMem.Untagged q) : finalMem s z q = memory s q := by simp only [finalMem, ite_eq_right hi]
abbrev Done (base : BitVec 64) (s : State) (m : header.Held) (own : Own) (E : Env) (h : History) (t : State) : Prop :=
  (header.vectors.any = true → Simd.Enabled t) ∧ (true = true → header.Follows base own E value s m h) ∧
    ∃ e, value (header.seen s (header.replies own h)) m e ∧ (true = true → header.Arrives base E s t e) ∧
      header.Holds base s own m 4640 (header.allAreas base s () 4640 m ++ header.errnoArea own) [] h t e
structure Restored (s : State) (z : StateSnap) (res : BitVec 64) : Prop where
  result : z.g[0] = res
  saved : ∀ j (hj : j < 31), 19 ≤ j → z.g[j] = s.regs.gpr[j]
  sp : z.sp = s.regs.SP_EL0
theorem finish {origin : State} {h : History} {res : BitVec 64} {fresh : List Fresh} (l : Loaded (image base) plan E) (good : E.Safe) (det : CodeDet E.code)
    (low : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret) (back : Restored s z res) (far : OutsideFrame own s z.V)
    (valOk : value (header.seen s (header.replies own h)) m (.returns ⟨res, (), left, fresh⟩))
    (tellsOk : ∀ t : State, Walks (seeReset origin) (seeReset t) → (∀ q, KitMem.Untagged q → memory t q = z.V q) → header.Tells [] h t (finalMem s z) fresh []) :
    HeapRest plan E (touch (own := own) base s m) (calls base s own) own (Done base s m own E) s origin h (site (image base) 12) z := by
  refine HeapRest.finish good det (Layout.checkedRet l (i := 12) (by decide +kernel)) low ((back.saved 30 (by decide) (by decide)).trans link) ?_
  intro endState stop floats stays snap
  refine ⟨nofun, fun _ => follows_none rfl .., _, valOk, fun _ => ⟨stop, floats⟩, z.g, finalMem s z, tellsOk endState snap.1 snap.2.2.2.2, ?_, ?_, by simp [AllPoint], ?_, nofun, trivial, trivial, ?_, ?_⟩
  · exact ⟨stays.trans (.ofWalks snap.1), snap.2.1, snap.2.2.1.trans back.sp, trivial, fun q lo => (snap.2.2.2.2 q lo).trans (finalMem_untagged lo).symm⟩
  · intro j hj ge ne
    exact back.saved j hj (by have : (18 : Nat) ≤ j := ge; have : j ≠ 18 := ne; omega)
  · show reg 64 z.g 0 = res
    simp only [reg]
    exact back.result
  · intro q has outside no
    by_cases lo : KitMem.Untagged q
    · rw [finalMem_untagged lo]
      exact far q lo has (fun whole => by obtain ⟨_, mb, _⟩ := no rfl whole; cases mb)
        (fun stk => outside _ (List.mem_append_left _ List.mem_cons_self) rfl stk)
    · exact finalMem_tagged lo
  · exact ⟨trivial, trivial, ⟨trivial, trivial⟩, trivial, trivial, trivial⟩

abbrev nullOut (base : BitVec 64) (s : State) (w : StateSnap) := path1.out (image base) w s.regs.gpr[19] s.regs.gpr[29] s.regs.gpr[30]
abbrev fullOut (base : BitVec 64) (s : State) (w : StateSnap) := path2.out (image base) w s.regs.gpr[19] s.regs.gpr[29] s.regs.gpr[30]
theorem restored (frame : SavedFrame own s w) {out : StateSnap} {res : BitVec 64} (g : out.g = ((w.g.setIfInBounds 19 s.regs.gpr[19]).setIfInBounds 29 s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30])
    (sp : out.sp = w.sp + BitVec.ofInt 64 32) (res_ : w.g[0] = res) : Restored s out res := by
  refine ⟨by rw [g]; simpa using res_, ?_, ?_⟩
  · intro j hj lo
    rw [g]
    by_cases h19 : j = 19; · subst j; simp
    by_cases h29 : j = 29; · subst j; simp
    by_cases h30 : j = 30; · subst j; simp
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact frame.saved j hj (by omega) (by omega)
  · rw [sp, frame.sp]
    exact BitVec.sub_add_cancel _ _
theorem nullBack (frame : SavedFrame own s w) (zero : w.g[0] = 0#64) : Restored s (nullOut base s w) 0#64 :=
  restored frame (by show ((w.g.setIfInBounds 19 _).setIfInBounds 29 _).setIfInBounds 30 _ = _; rw [Transfer.loadX]) rfl zero
theorem fullBack {p : BitVec 64} (frame : SavedFrame own s w) (x0 : w.g[0] = p) : Restored s (fullOut base s w) p :=
  restored frame (by show ((w.g.setIfInBounds 19 _).setIfInBounds 29 _).setIfInBounds 30 _ = _; rw [Transfer.loadX]) rfl x0

/-! ### The store into the new block -/
theorem offPatch {V : Bytes} {p q : BitVec 64} {n : Nat} {f : Nat → BitVec 8} (no : ¬ Claim.bytes p n q) : patch V p n f q = V q := by
  apply ite_eq_right
  intro lt
  exact no ⟨_, lt, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
theorem stored {p : BitVec 64} (x0 : w.g[0] = p) (x19 : w.g[19] = arg32 s) :
    (path2.after9 (image base) w).V = patch w.V p 4 (fun j => (s.regs.gpr[0].setWidth 32).extractLsb' (8 * j) 8) := by
  have e : baseOf w.g w.sp 0 + BitVec.ofInt 64 0 = p := (BitVec.add_zero _).trans x0
  change patch w.V (baseOf w.g w.sp 0 + BitVec.ofInt 64 0) 4 (fun j => (Sail.BitVec.castWidth (m := 4 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 32 19 (KitL1.onGpr w.g))).extractLsb' (8 * j) 8) = _
  rw [e, WriteGen.data_w w.g 19 (by decide) x19, lowBack]
theorem four_at (v : BitVec 32) (i : Nat) (hi : i < 4) : (four v)[i]? = some (v.extractLsb' (8 * i) 8) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl

/-! ### The whole function -/
theorem works : ∀ c : Unit, Load.All .anywhere fun base => WorksJoint header ((fun _ => ((), ())) c) base allowed (fun _ _ => 4640) none ((fun _ => value) c) := by
  intro _ base page low54
  refine ⟨nofun, ?_⟩
  intro plan E s l good det start own hid m hs prem
  have l : Loaded (image base) plan E := l
  obtain ⟨_, ⟨askMalloc, _⟩, _, ⟨_, _, _, _, _, _, _, _, ⟨var, _⟩, _⟩, okAllowed, lent, apart, library, away, init⟩ := prem
  have set_ : pointer m ≠ 0#64 := okAllowed
  obtain ⟨⟨heap, only⟩, _⟩ : (HeapGiven own E [] ∧ OnlyThese plan [code base]) ∧ True := ⟨init.1 rfl, trivial⟩
  have st : own.Starts [] := (library rfl).2
  have awayFrom : AwayFrom own (header.allAreas base s () 4640 m) := away rfl
  have clear : Clear own s := fun q hit => awayFrom _ List.mem_cons_self q hit
  have stack : StackGiven (32 + 4608) E s := lent (show (4640 : Nat) ≠ 0 by decide)
  have grant : ByteBudget E s (frameBase s) 32 := Library.StackGiven.frame stack (by decide) (by decide)
  have room : 4640 ≤ s.regs.SP_EL0.toNat := stack.room
  have level := stack.aligned
  -- The variable: it holds `pointer m`, it lies outside the stack, and the load of instruction 3 may read it.
  have start_ : hook.start base = base + 0x20000#64 := rfl
  have view : Versions.wordView (memory s) (hook.start base) 8 (pointer m) := by
    have v := var.read.2.1 0 (by decide)
    rwa [show hook.start base + BitVec.ofNat 64 (0 + 8 * 0) = hook.start base from BitVec.add_zero _] at v
  have aim : target base s = pointer m := number_of_view view
  have varLow : (hook.start base).toNat = base.toNat + 0x20000 := start_toNat var.low
  have varFar : ∀ q, Claim.bytes (hook.start base) 8 q → ¬ Library.Stack 4640 s q := by
    rintro q ⟨i, hi, rfl⟩ ⟨j, hj, e⟩
    rcases apart 0 1 (Nat.succ_pos _) (Nat.succ_lt_succ (Nat.succ_pos _)) (by decide) with h | h | h | h
    · exact absurd (show true = false from h.1) (by decide)
    · have n : 4640 ≤ (hook.start base + BitVec.ofNat 64 i - below s 4640).toNat := h i hi
      rw [e, below, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at n
      omega
    · exact absurd h.1 (by simp)
    · exact absurd h (by simp)
  have varAway : ∀ q, Claim.bytes (hook.start base) 8 q → ¬ own.whole q := awayFrom ⟨false, hook.start base, 8⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
  have span3 : SpanAt (touch (own := own) base s m []) (base + 0x20000#64) 8 8 := by
    refine ⟨by rw [← start_, varLow]; omega, by rw [← start_, varLow]; omega, fun i hi => .inl ⟨⟨⟨false, hook.start base, 8⟩, List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), i, hi, rfl⟩, nofun⟩⟩
  have read3 : ReadOK s (path0.after2 (image base) (initial s)).V (base + 0x20000#64) 8 (pointer m) := by
    refine ⟨fun j hj => ?_, var.read.1.normal, by rw [← start_, varLow]; omega⟩
    exact (Library.outside_frame (room := 4608) (first_store base s).2 _ (varFar _ ⟨j, hj, rfl⟩)).trans (view j hj)
  obtain ⟨there, notOurs, call⟩ := askMalloc (show target base s ≠ 0#64 by rw [aim]; exact set_)
  have apartFar : NoFar plan (calls base s own) := by
    refine .of only (fun f mem => ?_) fun f mem => ?_
    · cases List.mem_singleton.mp mem
      change (Layout.pc (base + 0x230#64) listing 0).toNat + 4 * 13 ≤ 2^64
      rw [pc_shift, show Layout.pc 0x230#64 listing 0 = 0x230#64 from by decide +kernel, BitVec.toNat_add]
      change (base.toNat + 0x230) % 2^64 + 4 * 13 ≤ 2^64
      omega
    · cases List.mem_singleton.mp mem
      exact notOurs rfl
  have a0 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) (loc0 s)
  have a4 := FrameSlots.grantAt grant 16 8 8 (by decide) (by decide) (by decide) (loc4 base s (pointer m))
  intro n ours all _ low link
  -- Instructions 0 to 6
  refine HeapRest.start (own := own) (scope := touch (own := own) base s m) (fars := calls base s own) start (startSnap s) ?_
  refine HeapRest.path apartFar (path0.body (img := image base) l good det s _ (initial s) (pointer m)
    (stack_scope [] a0.1) (FrameSlots.aligned grant 2 (by decide) (FrameSlots.top _ 32)) a0.2
    (by rw [load_at page]; exact span3) (by rw [load_at page]; exact read3)
    (stack_scope [] a4.1) a4.2 (FrameSlots.aligned grant 0 (by decide) (loc0 s))) ?_
  obtain ⟨g0, g1, g19, gs⟩ := regs_before base s m
  have frame0 : SavedFrame own s (before base s m) :=
    ⟨stack_at base s m, gs, (memory_before base s m).1, fun q _ _ _ => Library.outside_frame (room := 4608) (memory_before base s m).2 q⟩
  -- Instruction 7: the call through the variable
  have site7 := callSite l stack aim
  have pc7 : site (image base) 7 = base + BitVec.ofNat 64 0x24c := site_ base 7
  refine HeapRest.mallocThrough (k := 0) (e := .behindVar 0x20000) (f := malloc.far base own s) (c := malloc.contract () header.caller base own [])
    good det site7 there rfl rfl rfl rfl rfl rfl (by rw [pc7]; exact List.mem_singleton_self _)
    (fun q lq => clear q (Library.lent_in frame0.sp lq)) heap.tidy st.within
    (Says.IsWith.ofAssumption (a := malloc) () header.caller base own [])
    (fun v came owed c ch => by
      rw [pc7] at came
      let b := call .call 0x24c (by decide) [] v came owed c (fun _ => ch)
      exact ⟨b.1, fun t r ret => (b.2 t r ret).1⟩)
    g0 ?_ ?_
  · -- NULL
    intro v d r w _ zero retZero _ after stays
    rw [show site (image base) 7 + 4#64 = site (image base) 8 by rw [site_, site_, BitVec.add_assoc]; rfl]
    have frame : SavedFrame own s w := frame0.afterCall after clear grant st.within
    have grant' : ByteBudget E d (frameBase s) 32 := stays.budget grant fun q b => .inl fun lib => clear q (Library.frame_stack (F := 32) (room := 4608) b) (st.within q lib)
    have sp0 : w.sp = frameBase s + BitVec.ofNat 64 0 := frame.sp.trans (BitVec.add_zero _).symm
    have p16 : w.sp + BitVec.ofInt 64 16 = frameBase s + BitVec.ofNat 64 16 := FrameSlots.move sp0 (by decide +kernel)
    have b16 := FrameSlots.grantAt grant' 16 8 8 (by decide) (by decide) (by decide) p16
    have b0 := FrameSlots.grantAt grant' 0 16 8 (by decide) (by decide) (by decide) sp0
    have al := FrameSlots.aligned grant' 0 (by decide) sp0
    refine HeapRest.path apartFar (path1.body (img := image base) l good det d _ w _ _ _
      ((CompareValue.cbzX (g := w.g) (r := 0#5) (by decide) zero).trans (by decide))
      (stack_scope _ b16.1) (FrameSlots.readWord grant' (by decide) p16 frame.slots.x19) al
      (stack_scope _ b0.1) al (FrameSlots.readPair grant' (by decide) sp0 frame.slots.fp frame.slots.lr)) ?_
    refine finish l good det low link (nullBack frame zero) frame.far (.inl rfl) ?_
    intro endState _ _
    unfold Header.Tells
    rw [show header.allocates = true by rfl]
    have news : header.news [⟨0, v, d, r⟩] = [] := by simp [Header.news, malloc, Call.new, Call.gone, Outside.handsOut, Outside.takesBack, retZero]
    exact ⟨by rw [news]; exact .refl _, .refl _, nofun⟩
  · -- A new block
    intro v d r w k av x0 wd fresh after stays
    rw [show site (image base) 7 + 4#64 = site (image base) 8 by rw [site_, site_, BitVec.add_assoc]; rfl]
    let p : BitVec 64 := arg 64 d 0
    let h : History := [⟨0, v, d, r⟩]
    have fresh : own.New h (own.bytes []) (own.given []) d p 4 k := fresh
    have frame : SavedFrame own s w := frame0.afterCall after clear grant st.within
    have x19 : w.g[19] = arg32 s := (after.saved 19 (by decide) (by decide) (by decide)).trans g19
    have grant' : ByteBudget E d (frameBase s) 32 := stays.budget grant fun q b => .inl fun lib => clear q (Library.frame_stack (F := 32) (room := 4608) b) (st.within q lib)
    have pWhole : ∀ q, Claim.bytes p 4 q → own.whole q := fun q b => st.within q (fresh.outOf q (heap_prefix fresh.size.1 b))
    have news : header.news h = [(p, 4)] := by
      have sz : Size.of v (.reg 0) = 4 := by show (arg 64 v 0).toNat = 4; rw [av]; rfl
      simp [h, Header.news, malloc, Call.new, Call.gone, Outside.handsOut, Outside.takesBack, show arg 64 d 0 ≠ 0#64 from fresh.some, sz, p]
    have sp0 : w.sp = frameBase s + BitVec.ofNat 64 0 := frame.sp.trans (BitVec.add_zero _).symm
    have p16 : w.sp + BitVec.ofInt 64 16 = frameBase s + BitVec.ofNat 64 16 := FrameSlots.move sp0 (by decide +kernel)
    have b16 := FrameSlots.grantAt grant' 16 8 8 (by decide) (by decide) (by decide) p16
    have b0 := FrameSlots.grantAt grant' 0 16 8 (by decide) (by decide) (by decide) sp0
    have al := FrameSlots.aligned grant' 0 (by decide) sp0
    have at_ : baseOf w.g w.sp 0 + BitVec.ofInt 64 0 = p := (BitVec.add_zero _).trans x0
    have mem9 := stored (base := base) x0 x19
    have slots9 : Slots s (path2.after9 (image base) w).V := by
      rw [mem9]; exact frame.slots.transport fun q stk => offPatch fun b => clear q stk (pWhole q b)
    have write9 : WriteNormalOK E d p 4 :=
      (show Access.WriteGrant E d p 4 from ⟨⟨fresh.usable.read.low, fresh.usable.read.normal⟩, fresh.usable.write, fun q ⟨j, hj, tag⟩ => by
        obtain ⟨y, hy, eq⟩ := heap.reach _ (pWhole _ ⟨j, hj, rfl⟩)
        exact ⟨y, hy, tag.trans eq⟩⟩).writeNormalOK
    have span9 : SpanAt (touch (own := own) base s m h) p 4 4 :=
      ⟨fresh.usable.read.low, fresh.aligned 4 (by decide) (by decide), fun i hi => .inr ⟨(p, 4), by rw [Header.mine, news]; exact List.mem_cons_self .., i, hi, rfl⟩⟩
    refine HeapRest.path apartFar (path2.body (img := image base) l good det d _ w _ _ _
      ((CompareValue.cbzX (g := w.g) (r := 0#5) (by decide) x0).trans (decide_eq_false fresh.some))
      (by show SpanAt _ (baseOf w.g w.sp 0 + BitVec.ofInt 64 0) 4 4; rw [at_]; exact span9)
      (by show WriteNormalOK E d (baseOf w.g w.sp 0 + BitVec.ofInt 64 0) 4; rw [at_]; exact write9)
      (stack_scope _ b16.1) (FrameSlots.readWord grant' (by decide) p16 slots9.x19) al
      (stack_scope _ b0.1) al (FrameSlots.readPair grant' (by decide) sp0 slots9.fp slots9.lr)) ?_
    have endV : (fullOut base s w).V = patch w.V p 4 (fun j => (s.regs.gpr[0].setWidth 32).extractLsb' (8 * j) 8) := mem9
    have put : ∀ i < 4, (fullOut base s w).V (p + BitVec.ofNat 64 i) = some ((s.regs.gpr[0].setWidth 32).extractLsb' (8 * i) 8) := by
      intro i hi; rw [endV]; exact Versions.View.ofPatch w.V p 4 _ (by decide) i hi
    have far : OutsideFrame own s (fullOut base s w).V := by
      intro q lo has no off
      rw [endV]; exact (offPatch fun b => no (pWhole q b)).trans (frame.far q lo has no off)
    have a0' : (header.seen s (header.replies own h)).x 0 = s.regs.gpr[0] := arg_64 s 0 (by decide)
    refine finish l good det low link (fullBack frame x0) far (.inr ⟨p, fresh.some, rfl⟩) ?_
    intro endState walkEnd memEnd
    unfold Header.Tells
    rw [show header.allocates = true by rfl]
    refine ⟨by show List.Perm _ (header.news h); rw [news]; exact .refl _, .refl _, ?_⟩
    intro f mf
    obtain rfl := List.mem_singleton.mp mf
    refine ⟨?_, ?_⟩
    · refine Walks.usable walkEnd (n := 4) fresh.usable ?_
      intro i hi
      rw [memEnd _ (heap_low fresh.usable.read.low hi), put i hi]; rfl
    · intro i b hb
      have hi : i < 4 := by
        have := (List.getElem?_eq_some_iff.mp hb).1
        simpa [four] using this
      rw [List.getElem?_map, a0', four_at _ i hi] at hb
      cases hb
      rw [finalMem_untagged (heap_low fresh.usable.read.low hi)]
      exact put i hi
end OpenDoor.cell
end
