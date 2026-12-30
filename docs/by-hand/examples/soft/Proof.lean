/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
import OpenDoor.soft
import CertiFFI.Card.Entry.CallSafety.JointSystemRules
import CertiFFI.Card.Entry.CallSafety.JointBranch
import OpenDoor.soft.Paths
/-! # `int soft(int fd)`, 18 instructions at 0x840 of our own program `soft` (soft.c), with the joint claim. CONDITIONAL on `step` and `__errno_location`: assumed, not proved.
It calls `step(fd)` once and returns what that returned. If `step` failed with `errno` 13, `errno` is 1 afterwards; any other `errno` stays as `step` left it.
ASSUMED: `step` (it makes the system call fsync) answers 0 and leaves `errno` alone, or answers -1 and `errno` is 1 to 4095; `__errno_location` gives the address of `errno`, by the library's contract. -/
noncomputable section
namespace OpenDoor.soft
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option autoImplicit false

/-- An `int` in w0. -/
abbrev int : Answer := .bits 0 0 32
/-- `int step(int fd)`. `library`: Linux and it may change the C library's own memory. `errno`: `models` below says what `errno` is afterwards. -/
def stepping : Described := { library := true, errno := true, inputs := [⟨0, 0, 32, []⟩], answer := int, allowed := fun _ _ => True }
def step : Assumption := { entry := .at_ 0x7f0, room := 32, calls := [0x84c], outside := .system .none, says := .described stepping }
def location : Assumption := { entry := .at_ 0x7e0, room := 0, calls := [0x868, 0x878], says := .library .errnoLocation }

abbrev header : Header := { code, inputs := [⟨0, 0, 32, []⟩], assumed := [step, location], listed := [0], errno := true, free18 := true, kept := 18, answer := int }

/-- What `step` may answer: 0 with `errno` as before, or -1 with an error number from 1 to 4095. -/
def models : Models header.assumed :=
  (fun _ m out => out.fresh = [] ∧ ((out.result = 0#32 ∧ out.left.errno = m.errno) ∨ (out.result = -1#32 ∧ 1 ≤ BitVec.toNat (w := 32) out.left.errno ∧ BitVec.toNat (w := 32) out.left.errno ≤ 4095)), (), ())

/-- THE MODEL. First exactly one call `step(fd)`, with `errno` still as at the start. Then the end. It answered 0: the result is 0, and `errno` is as at the start.
It answered -1: the result is -1, and `errno` is what `step` left, but 1 where that was 13. -/
def value (c : header.Seen) (m : header.Held) : End header :=
  match c.replies with
  | [] => .asks ⟨0, show 0 < 2 by decide⟩ ([((c.x 0).setWidth 32).toNat], (), ⟨(), (), (), m.errno, (), (), ()⟩)
  | r :: _ =>
    if r.x0.setWidth 32 = 0#32 then .returns ⟨0#32, (), ⟨(), (), (), m.errno, (), ()⟩, []⟩
    else .returns ⟨-1#32, (), ⟨(), (), (), (if r.errno = some 13#32 then 1#32 else r.errno.getD 0#32 : BitVec 32), (), ()⟩, []⟩

/-- THE STATEMENT, for every load address, every `fd` and every `errno` at the start. Stack: 32 bytes of its own and the 32 of `step`. -/
def Statement : Prop :=
  CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => models) [] [] (fun _ _ => True) (fun _ _ => 64) 64 none (fun _ => exactly value)

theorem sound : header.sound 64 = true := by decide +kernel

/-! ## The proof -/
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry.CallSafety.Claim.Library (Behind)
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open KitMem (InFootX)
open Steps.soft CertiFFI.Card.Interrupt
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

/-! The prologue saves x19, x29 and x30. SavedFrame tracks these slots, SP,
registers x20 through x28 and memory outside the stack and the library. -/
section
variable {E : Env} {s : State} {m : header.Held} {own : Own} {plan : AccessPlan}
  {b : BitVec 64} {img : Image} {w : StateSnap} {h : History}

abbrev areasOf (s : State) (own : Own) : List Area :=
  [⟨true, below s 64, 64⟩, ⟨true, own.errno, 4⟩]
abbrev scopeOf (s : State) (own : Own) := InAreas (areasOf s own)
abbrev targets (b : BitVec 64) (s : State) (own : Own) :=
  [step.far b own s, location.far b own s]
abbrev frameBase (s : State) := s.regs.SP_EL0 - BitVec.ofNat 64 32
abbrev entryOut (img : Image) (s : State) := path0.out img (initial s)

theorem entry_regs (img : Image) (s : State) (j : Nat) (hj : j < 31) (ne : j ≠ 29) :
    (entryOut img s).g[j] = s.regs.gpr[j] := by
  change (s.regs.gpr.setIfInBounds 29 _)[j] = _
  simp [Ne.symm ne]

theorem loc0 (s : State) :
    (initial s).sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩ =
      frameBase s + BitVec.ofNat 64 0 :=
  FrameSlots.move (FrameSlots.top _ 32) (by decide +kernel)

theorem stack_at (s : State) (img : Image) : (entryOut img s).sp = frameBase s :=
  (loc0 s).trans (BitVec.add_zero _)

theorem loc2 (s : State) (img : Image) :
    baseOf (path0.after1 img (initial s)).g (path0.after1 img (initial s)).sp 31 +
      BitVec.ofInt 64 16 = frameBase s + BitVec.ofNat 64 16 :=
  FrameSlots.move (loc0 s) (by decide +kernel)

structure Slots (s : State) (V : Bytes) : Prop where
  fp : Saved.Spill V (frameBase s + BitVec.ofNat 64 0) 8 s.regs.gpr[29]
  lr : Saved.Spill V (frameBase s + BitVec.ofNat 64 8) 8 s.regs.gpr[30]
  x19 : Saved.Spill V (frameBase s + BitVec.ofNat 64 16) 8 s.regs.gpr[19]

theorem entry_memory (s : State) (img : Image) :
    Slots s (entryOut img s).V ∧ Versions.Effect (memory s) (entryOut img s).V (frameBase s) 32 := by
  have saved := FrameSlots.storePair (V := (initial s).V)
    ((Versions.storeReg (initial s).g 29 (by decide)).trans rfl)
    ((Versions.storeReg (initial s).g 30 (by decide)).trans rfl) (loc0 s)
  have view : (entryOut img s).V = patch (path0.after1 img (initial s)).V
      (baseOf (path0.after1 img (initial s)).g (path0.after1 img (initial s)).sp 31 +
        BitVec.ofInt 64 16) 8
      (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData
        64 19 (KitL1.onGpr (path0.after1 img (initial s)).g))).extractLsb' (8 * j) 8) := rfl
  rw [view]
  refine ⟨⟨FrameSlots.carry saved.1 (by decide) (by decide) (loc2 s img) _,
    FrameSlots.carry saved.2 (by decide) (by decide) (loc2 s img) _,
    FrameSlots.storeWord ((Versions.storeReg _ 19 (by decide)).trans (entry_regs img s 19 (by decide) (by decide))) (loc2 s img)⟩, ?_⟩
  refine FrameSlots.effect ?_ (by decide) (by decide) (loc2 s img) _
  have v : (path0.after1 img (initial s)).V =
      patch (initial s).V ((initial s).sp + LoadStore.StpPre.offset ⟨1,124,30,31,29⟩) 16
        (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 29 (KitL1.onGpr (initial s).g))
          (IsaWitness.Forms.Impl.LdstKit.storeData 64 30 (KitL1.onGpr (initial s).g))).extractLsb' (8 * j) 8) := rfl
  rw [v]
  exact FrameSlots.effect (fun _ _ => rfl) (by decide) (by decide) (loc0 s) _

def OutsideFrame (own : Own) (s : State) (V : Bytes) : Prop :=
  ∀ q, KitMem.Untagged q → (memory s q).isSome = true → ¬ own.whole q →
    ¬ Library.Stack (32 + 32) s q → V q = memory s q

structure SavedFrame (own : Own) (s : State) (w : StateSnap) : Prop where
  sp : w.sp = frameBase s
  saved : ∀ j (hj : j < 31), 20 ≤ j → j < 29 → w.g[j] = s.regs.gpr[j]
  slots : Slots s w.V
  far : OutsideFrame own s w.V

def Clear (own : Own) (s : State) := ∀ q, Library.Stack (32 + 32) s q → ¬ own.whole q

theorem saved_entry (own : Own) (s : State) (img : Image) :
    SavedFrame own s (entryOut img s) :=
  ⟨stack_at s img, fun j hj _ hi => entry_regs img s j hj (by omega), (entry_memory s img).1,
    fun q _ _ _ => Library.outside_frame (room := 32) (entry_memory s img).2 q⟩

theorem stack_scope {p : BitVec 64} {n a : Nat}
    (span : SpanAt (InFootX (frameBase s) 32) p n a) :
    SpanAt (scopeOf s own) p n a :=
  ⟨span.low, span.aligned, fun i hi =>
    ⟨_, List.mem_cons_self, Library.frame_stack (F := 32) (room := 32) (span.covers i hi)⟩⟩

theorem SavedFrame.after {room : Nat} {out : StateSnap} {changes : BitVec 64 → Prop}
    (a : SavedFrame own s out) (grant : ByteBudget E s (frameBase s) 32)
    (clear : Clear own s) (sz : room = 0 ∨ room = 32)
    (lib : ∀ q, changes q → own.whole q)
    (after : AfterHeap room out changes w) : SavedFrame own s w := by
  have safe : ∀ q, changes q → ¬ InFootX (frameBase s) 32 q :=
    fun q ch inside => clear _ (Library.frame_stack inside) (lib q ch)
  have small : 32 + room ≤ 2^55 := by omega
  refine ⟨after.sp.trans a.sp, fun j hj lo hi =>
    (after.saved j hj (by omega) (by omega)).trans (a.saved j hj lo hi),
    ⟨after.slot a.sp grant small safe (by decide) a.slots.fp,
     after.slot a.sp grant small safe (by decide) a.slots.lr,
     after.slot a.sp grant small safe (by decide) a.slots.x19⟩, ?_⟩
  intro q low has no far
  have old := a.far q low has no far
  refine (after.same q low (by rwa [old]) (fun ch => no (lib q ch)) ?_).trans old
  intro lent
  rcases sz with rfl | rfl
  · obtain ⟨i, hi, _⟩ := lent
    omega
  · exact far (Library.lent_in a.sp lent)
end

/-! Register copies, branch tests and call destinations for the generated paths. -/
section
variable {E : Env} {s : State} {m : header.Held} {own : Own} {plan : AccessPlan}
  {b : BitVec 64} {img : Image} {w : StateSnap} {h : History}

theorem copied (img : Image) (w : StateSnap) :
    (path1.out img w).g = w.g.setIfInBounds 19 ((w.g[0].setWidth 32).setWidth 64) := by
  unfold path1.out path1.after5 path1.after4
  rw [Joint.copyW _ _ _ (by decide)]
  rfl

theorem branch (img : Image) (w : StateSnap) :
    (!cbzIsZero 0 0 (path1.after4 img w).g) = decide (w.g[0].setWidth 32 ≠ 0#32) := by
  have x : (path1.after4 img w).g[0] = w.g[0] := by
    change (path1.out img w).g[0] = _
    rw [copied]
    simp
  have hx := CompareValue.cbzW _ 0 (by decide) x
  change (!cbzIsZero 0#1 0 (path1.after4 img w).g) = _
  rw [hx]
  simp

theorem cmp (img : Image) (w : StateSnap) (d : BitVec 32) :
    ∃ fl, (path3.after12 img w d).fl = some fl ∧ condHolds 1 fl = decide (d ≠ 13#32) := by
  have x : (path3.after11 img w d).g[0].setWidth 32 = d := by
    unfold path3.after11
    rw [Transfer.loadW _ (by decide)]
    simp
  refine ⟨FlagValue.arithmetic true ((path3.after11 img w d).g[0].setWidth 32) 13#32, rfl, ?_⟩
  rw [x]
  exact CompareValue.sub_ne (by decide) _ _

theorem pcEq (b : BitVec 64) (i : Nat) : site (image b) i = b + BitVec.ofNat 64 (0x840 + 4 * i) := by
  simp only [site, image, Layout.pc, BitVec.add_assoc, BitVec.ofNat_add]
  rw [show Steps.soft.listing.entry = 0#64 by rfl, BitVec.zero_add]
  rfl
theorem next (img : Image) (i : Nat) : site img i + 4#64 = site img (i+1) := by
  simp [site, Layout.pc, BitVec.add_assoc, Nat.mul_add, BitVec.ofNat_add]

theorem callOk (b : BitVec 64) (i d : Nat)
    (ok : Layout.callOK 0x840 listing i (BitVec.ofNat 64 d) = true) :
    Layout.callOK (image b).softPC listing i (b + BitVec.ofNat 64 d) = true := by
  unfold Layout.callOK at *
  cases eq : listing.op i <;> simp [eq] at ok ⊢
  exact ⟨ok.1, by simp [Table.destination, Layout.pc, image, BitVec.add_assoc] at ok ⊢; rw [ok.2]⟩
end

/-! The entry snapshot supplies the old errno. A reply supplies the next word.
The store through x0 must leave every saved stack slot intact. -/
section
variable {E : Env} {s : State} {m : header.Held} {own : Own} {plan : AccessPlan}
  {b : BitVec 64} {img : Image} {w : StateSnap} {h : History}

abbrev WordAt (own : Own) (V : Bytes) (d : BitVec 32) :=
  Versions.wordView V own.errno 4 d

structure Permissions (E : Env) (s : State) (own : Own) : Prop where
  span : SpanAt (scopeOf s own) own.errno 4 4
  read : Access.ReadGrant s own.errno 4
  write : Access.WriteGrant E s own.errno 4
  inside : ∀ q, InFootX own.errno 4 q → own.whole q

variable {d : BitVec 32} {t : State}

/-- The four bytes remain accessible. The return contract supplies their new value. -/
theorem errnoRead {V : Bytes} {d : BitVec 32}
    (g : Access.ReadGrant s own.errno 4) (st : StaysFor own.leaves s t)
    (view : Versions.wordView V own.errno 4 d) : ReadOK t V own.errno 4 d :=
  ⟨view, fun i hi => st.normal _ (.inr ⟨i,hi,rfl⟩) (g.normal i hi), g.low⟩

theorem errnoWrite
    (g : Access.WriteGrant E s own.errno 4) (st : StaysFor own.leaves s t) :
    WriteNormalOK E t own.errno 4 :=
  ⟨⟨st.write _ _ (fun i hi => .inr ⟨i,hi,rfl⟩) g.writeNormalOK.access, g.inW⟩,
    fun i hi => st.normal _ (.inr ⟨i,hi,rfl⟩) (g.normal i hi)⟩

theorem permissions (g : ErrnoGiven own [] E s true d) (st : own.Starts []) :
    Permissions E s own := by
  obtain ⟨_, l, a, mem, rd, wr, _⟩ := g
  refine ⟨⟨l, a, fun i hi => ⟨⟨true,own.errno,4⟩, by simp [areasOf], i, hi, rfl⟩⟩, rd, wr, ?_⟩
  rintro _ ⟨i, hi, rfl⟩
  exact (st _).mpr (mem i hi)

theorem replyErr (view : WordAt own (memory t) d) :
    errnoIn true own t = some d := by
  unfold errnoIn
  dsimp only
  rw [ite_eq_left (by
    apply List.all_eq_true.mpr
    intro i hi
    rw [view i (List.mem_range.mp hi)]
    rfl), number_of_view view]

theorem beforeStep {v : State} {target pc : BitVec 64}
    (ev : PathCall.Entry E target pc s (entryOut img s) v)
    (g : ErrnoGiven own [] E s true d) (st : own.Starts []) (clear : Clear own s) :
    ErrnoGiven own [] E v true d := by
  have p := permissions g st
  have stays : StaysFor own.leaves s v := .ofWalks ev.snap.1
  have old : WordAt own (memory s) d := g.2.2.2.2.2.2
  have new : WordAt own (memory v) d := by
    apply Versions.wordView.carry old
    intro i hi
    exact (ev.snap.2.2.2.2 _ (heap_low p.read.low hi)).trans
      (Library.outside_frame (room := 32) (entry_memory s img).2 _
        (fun x => clear _ x (p.inside _ ⟨i,hi,rfl⟩)))
  have norm : Access.Normal v own.errno 4 :=
    ⟨p.read.low, fun i hi => stays.normal _ (.inr ⟨i,hi,rfl⟩) (p.read.normal i hi)⟩
  refine ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.1,⟨norm, ?_⟩,⟨norm, ?_, p.write.inW⟩, new⟩
  · intro i hi
    change (memory v _).isSome = true
    rw [new i hi]
    rfl
  · intro i hi
    apply stays.write _ _ _ (p.write.byte i hi)
    intro j hj
    have : j = 0 := by omega
    subst j
    rw [BitVec.add_zero]
    exact .inr ⟨i,hi,rfl⟩

theorem address (a : w.g[0] = own.errno) :
    baseOf w.g w.sp 0 + BitVec.ofInt 64 0 = own.errno :=
  (BitVec.add_zero w.g[0]).trans a

theorem storeAddr (img : Image) (a : w.g[0] = own.errno) :
    baseOf (path5.after15 img w).g (path5.after15 img w).sp 0 + BitVec.ofInt 64 0 = own.errno := by
  apply address (w := path5.after15 img w)
  change (w.g.setIfInBounds 1 _)[0] = _
  simpa using a

theorem storeOne (img : Image) (a : w.g[0] = own.errno) :
    WordAt own (path5.after17 img w).V 1#32 ∧
    Versions.Effect w.V (path5.after17 img w).V own.errno 4 := by
  have data : IsaWitness.Forms.Impl.LdstKit.storeData 32 1 (KitL1.onGpr (path5.after15 img w).g) = 1#32 := by
    simp [IsaWitness.Forms.Impl.LdstKit.storeData, KitL1.onGpr, path5.after15]
    simp [KitL1.moveWideG, MoveWide.moveResult]
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    decide +kernel
  unfold path5.after17 path5.after16
  rw [storeAddr img a, data]
  exact ⟨Versions.wordView.ofPatch w.V own.errno 4 1#32 (by decide), Versions.Effect.ofPatch w.V own.errno 4 (fun j => (1#32).extractLsb' (8 * j) 8)⟩

theorem SavedFrame.patchErr {z : StateSnap} (saved : SavedFrame own s w)
    (p : Permissions E s own) (clear : Clear own s)
    (sp : z.sp = w.sp) (regs : ∀ j (hj : j < 31), 19 ≤ j → z.g[j] = w.g[j])
    (eff : Versions.Effect w.V z.V own.errno 4) : SavedFrame own s z := by
  have same (q : BitVec 64) (no : ¬ own.whole q) : z.V q = w.V q := by
    apply eff
    apply Nat.le_of_not_gt
    intro h
    refine no (p.inside _ ⟨(q - own.errno).toNat, by omega, ?_⟩)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have slot (j : Nat) (fit : j + 8 ≤ 32) (x : BitVec 64)
      (old : Saved.Spill w.V (frameBase s + BitVec.ofNat 64 j) 8 x) :
      Saved.Spill z.V (frameBase s + BitVec.ofNat 64 j) 8 x := by
    intro i hi
    refine (same _ (clear _ (Library.frame_stack (F := 32) (room := 32) ?_))).trans (old i hi)
    exact ⟨j + i, by omega, by rw [BitVec.ofNat_add, BitVec.add_assoc]⟩
  exact ⟨sp.trans saved.sp, fun j hj lo hi => (regs j hj (by omega)).trans (saved.saved j hj lo hi),
    ⟨slot 0 (by decide) _ saved.slots.fp, slot 8 (by decide) _ saved.slots.lr,
      slot 16 (by decide) _ saved.slots.x19⟩,
    fun q low has no far => (same q no).trans (saved.far q low has no far)⟩
end

/-! The three paths share a return sequence. `predicted`: what the model says after the calls so far. The history still records the quiet calls. -/
section
variable {E : Env} {s : State} {m : header.Held} {own : Own} {plan : AccessPlan}
  {b : BitVec 64} {img : Image} {w : StateSnap} {h : History}

def answer (r d : BitVec 32) : End header :=
  .returns ⟨r, (), ⟨(), (), (), d, (), ()⟩, []⟩

abbrev followed (b : BitVec 64) (own : Own) (E : Env) (s : State) (m : header.Held) :=
  header.Follows b own E (exactly value) s m

def predicted (b : BitVec 64) (own : Own) (E : Env) (s : State) (m : header.Held)
    (h : History) (r d : BitVec 32) : Prop :=
  followed b own E s m h ∧ value (header.seen s (header.replies own h)) m = answer r d

def doneAt (b : BitVec 64) (own : Own) (E : Env) (s : State) (m : header.Held)
    (full : Bool) (h : History) (t : State) : Prop :=
  (full = true → followed b own E s m h) ∧ ∃ e, exactly value (header.seen s (header.replies own h)) m e ∧
    (full = true → header.Arrives b E s t e) ∧ header.Holds b s own m 64 (areasOf s own) [] h t e

abbrev rest (b : BitVec 64) (plan : AccessPlan) (own : Own) (E : Env) (s : State) (m : header.Held) :=
  HeapRest plan E (fun _ => scopeOf s own) (targets b s own) own (doneAt b own E s m true) s

structure RunFacts (b : BitVec 64) (plan : AccessPlan) (own : Own) (E : Env) (s : State) : Prop where
  loaded : Steps.soft.Loaded (image b) plan E
  good : E.Safe
  det : CodeDet E.code
  stack : StackGiven (32 + 32) E s
  clear : Clear own s
  perm : Permissions E s own
  low : E.ret.toNat < 2^55
  link : s.regs.gpr[30] = E.ret
  steady : own.Steady
  starts : own.Starts []
  locationOK : location.Holds () header.caller b own E s [code b] (targets b s own)
    (fun _ => scopeOf s own) 1
  nz : b + BitVec.ofNat 64 0x7e0 ≠ 0#64

theorem RunFacts.frame (f : RunFacts b plan own E s) : ByteBudget E s (frameBase s) 32 :=
  Library.StackGiven.frame f.stack (by decide) (by decide)

abbrev lastRegs (s : State) (w : StateSnap) :=
  ((((w.g.setIfInBounds 0 ((w.g[19].setWidth 32).setWidth 64)).setIfInBounds 19 s.regs.gpr[19]).setIfInBounds
    29 s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30])

def lastSnap (s : State) (w : StateSnap) : StateSnap :=
  ⟨lastRegs s w, w.sp + BitVec.ofInt 64 32, w.fl, w.V⟩

theorem restored (a : SavedFrame own s w) :
    ∀ j (hj : j < 31), 19 ≤ j → (lastRegs s w)[j] = s.regs.gpr[j] := by
  intro j hj lo
  unfold lastRegs
  by_cases x : j = 19
  · subst j; simp
  by_cases y : j = 29
  · subst j; simp
  by_cases z : j = 30
  · subst j; simp
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  exact a.saved j hj (by omega) (by omega)

variable {r d : BitVec 32} {t : State}
theorem finish (f : RunFacts b plan own E s)
    (a : SavedFrame own s w) (view : WordAt own w.V d) (x : w.g[19].setWidth 32 = r)
    (model : predicted b own E s m h r d) :
    rest b plan own E s m t h (site (image b) 9) (lastSnap s w) := by
  refine HeapRest.finish f.good f.det (Layout.checkedRet f.loaded (i := 9) (by decide +kernel))
    f.low ((restored a 30 (by decide) (by decide)).trans f.link) ?_
  intro u stop floats stays snap
  classical
  let V : Bytes := fun q => if KitMem.Untagged q then w.V q else memory s q
  refine ⟨fun _ => model.1, answer r d, model.2.symm, fun _ => ⟨stop,floats⟩,
    lastRegs s w, V, rfl, ?_, ?_, by simp [AllPoint], ?_, nofun, trivial, trivial, ?_,
    trivial, trivial, trivial, ?_, trivial, trivial⟩
  · refine ⟨stays.trans (.ofWalks snap.1), snap.2.1, snap.2.2.1.trans ?_, trivial, ?_⟩
    · change w.sp + BitVec.ofInt 64 32 = _
      rw [a.sp]
      exact BitVec.sub_add_cancel _ _
    · intro q lo
      exact (snap.2.2.2.2 q lo).trans (ite_eq_left lo).symm
  · intro j hj ge ne
    apply restored a j hj
    have : 18 ≤ j := ge
    have : j ≠ 18 := ne
    omega
  · change (lastRegs s w)[0].setWidth 32 = r
    simp [lastRegs, x]
  · intro q has outside no
    by_cases lo : KitMem.Untagged q
    · rw [show V q = w.V q from ite_eq_left lo]
      exact a.far q lo has (fun whole => by obtain ⟨_, mb, _⟩ := no rfl whole; cases mb)
        (outside _ List.mem_cons_self rfl)
    · exact ite_eq_right lo
  · exact Versions.wordView.carry view (fun i hi => ite_eq_left (heap_low f.perm.read.low hi))
end

/-! All three paths restore the frame. Only the path through instruction 16 writes errno. -/
section
variable {E : Env} {s : State} {m : header.Held} {own : Own} {plan : AccessPlan}
  {b : BitVec 64} {img : Image} {w : StateSnap} {h : History}
variable {r d : BitVec 32} {t : State}

theorem tailPath {start : StateSnap} {i n : Nat}
    (f : RunFacts b plan own E s) (a : SavedFrame own s w)
    (view : WordAt own w.V d) (x : w.g[19].setWidth 32 = r)
    (model : predicted b own E s m h r d)
    (body :
      SpanAt (scopeOf s own) (w.sp + BitVec.ofInt 64 16) 8 8 →
      ReadOK t w.V (w.sp + BitVec.ofInt 64 16) 8 s.regs.gpr[19] →
      stackOK w.sp 31 → SpanAt (scopeOf s own) w.sp 16 8 →
      ReadOK t w.V w.sp 16 (SvebM1b.pair16 s.regs.gpr[29] s.regs.gpr[30]) →
      RecordedContractN plan E (scopeOf s own) n (site (image b) i) (site (image b) 9)
        (atSnap t start) (atSnap t (lastSnap s w))) :
    rest b plan own E s m t h (site (image b) i) start := by
  refine HeapRest.grant f.frame (fun q hit => f.clear q (Library.frame_stack hit)) ?_
  intro grant
  have sp : w.sp = frameBase s + BitVec.ofNat 64 0 := a.sp.trans (BitVec.add_zero _).symm
  have loc : w.sp + BitVec.ofInt 64 16 = frameBase s + BitVec.ofNat 64 16 :=
    FrameSlots.move sp (by decide +kernel)
  have a7 := FrameSlots.grantAt grant 16 8 8 (by decide) (by decide) (by decide) loc
  have a8 := FrameSlots.grantAt grant 0 16 8 (by decide) (by decide) (by decide) sp
  exact heapRest_own rfl (body (stack_scope a7.1)
    (FrameSlots.readWord grant (by decide) loc a.slots.x19)
    (FrameSlots.aligned grant 0 (by decide) sp) (stack_scope a8.1)
    (FrameSlots.readPair grant (by decide) sp a.slots.fp a.slots.lr)) (finish f a view x model)

theorem copiedFrame (img : Image) (a : SavedFrame own s w) :
    SavedFrame own s (path1.out img w) ∧
    (path1.out img w).g[19].setWidth 32 = w.g[0].setWidth 32 := by
  refine ⟨⟨a.sp, ?_, a.slots, a.far⟩, ?_⟩
  · intro j hj lo hi
    rw [copied]
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact a.saved j hj lo hi
  · rw [copied]
    simp

theorem cmpFrame (img : Image) (a : SavedFrame own s w) (d : BitVec 32) :
    SavedFrame own s (path4.out img w d) ∧
    (path4.out img w d).g[19] = w.g[19] := by
  have eq (j : Nat) (hj : j < 31) (lo : 19 ≤ j) :
      (path4.out img w d).g[j] = w.g[j] := by
    change ((w.g.setIfInBounds 0 _).setIfInBounds 31 _)[j] = _
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  exact ⟨⟨a.sp, fun j hj lo hi => (eq j hj (by omega)).trans (a.saved j hj lo hi), a.slots, a.far⟩,
    eq 19 (by decide) (by decide)⟩

theorem success (f : RunFacts b plan own E s) (a : SavedFrame own s w)
    (view : WordAt own w.V d) (x : w.g[0].setWidth 32 = 0#32)
    (model : predicted b own E s m h 0#32 d) :
    rest b plan own E s m t h (site (image b) 4) w := by
  obtain ⟨frame, res⟩ := copiedFrame (image b) a
  refine tailPath (n := 5) f frame view (res.trans x) model ?_
  intro a7 r7 al a8 r8
  have guard5 := branch (image b) w
  rw [x] at guard5
  have pathRun := path2.body f.loaded f.good f.det t (scopeOf s own) w s.regs.gpr[19]
    s.regs.gpr[29] s.regs.gpr[30] guard5 a7 r7 al a8 al r8
  unfold path2.out path2.after8 path2.after7 path2.after6 at pathRun
  rw [Transfer.loadX, Joint.copyW _ _ _ (by decide)] at pathRun
  exact pathRun

theorem different (f : RunFacts b plan own E s) (a : SavedFrame own s w)
    (view : WordAt own w.V d) (x : w.g[19].setWidth 32 = r) (addr : w.g[0] = own.errno)
    (ne : d ≠ 13#32) (model : predicted b own E s m h r d) :
    rest b plan own E s m t h (site (image b) 11) w := by
  refine heapRest_stays ?_
  intro st
  obtain ⟨frame, res⟩ := cmpFrame (image b) a d
  refine tailPath (n := 6) f frame view (by rw [res]; exact x) model ?_
  intro a7 r7 al a8 r8
  obtain ⟨fl, flags, guard13⟩ := cmp (image b) w d
  have pathRun := path3.body f.loaded f.good f.det t (scopeOf s own) w d s.regs.gpr[19]
    s.regs.gpr[29] s.regs.gpr[30] (by rw [address addr]; exact f.perm.span)
    (by rw [address addr]; exact errnoRead f.perm.read st view)
    ⟨fl, flags, guard13.trans (decide_eq_true ne)⟩ a7 r7 al a8 al r8
  unfold path3.out path3.after8 path3.after7 path3.after6 at pathRun
  rw [Transfer.loadX, Joint.copyW _ _ _ (by decide)] at pathRun
  exact pathRun

theorem replace13 (f : RunFacts b plan own E s) (a : SavedFrame own s w)
    (x : w.g[19].setWidth 32 = r) (addr : w.g[0] = own.errno)
    (model : predicted b own E s m h r 1#32) :
    rest b plan own E s m t h (site (image b) 15) w := by
  refine heapRest_stays ?_
  intro st
  obtain ⟨view, eff⟩ := storeOne (image b) addr
  have regs (j : Nat) (hj : j < 31) (lo : 19 ≤ j) : (path5.after17 (image b) w).g[j] = w.g[j] := by
    change (w.g.setIfInBounds 1 _)[j] = _
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  have frame := a.patchErr (z := path5.after17 (image b) w) f.perm f.clear rfl regs eff
  refine tailPath (n := 6) f frame view (by rw [regs 19 (by decide) (by decide)]; exact x) model ?_
  intro a7 r7 al a8 r8
  have pathRun := path5.body f.loaded f.good f.det t (scopeOf s own) w s.regs.gpr[19]
    s.regs.gpr[29] s.regs.gpr[30] (by rw [storeAddr _ addr]; exact f.perm.span)
    (by rw [storeAddr _ addr]; exact errnoWrite f.perm.write st) a7 r7 al a8 al r8
  unfold path5.out path5.after8 path5.after7 path5.after6 at pathRun
  rw [Transfer.loadX, Joint.copyW _ _ _ (by decide)] at pathRun
  exact pathRun
end

/-! The two calls to the address helper are quiet. Both preserve errno and x19.
Neither contributes a listed reply. -/
section
variable {E : Env} {s : State} {m : header.Held} {own : Own} {plan : AccessPlan}
  {b : BitVec 64} {img : Image} {w : StateSnap} {h : History}

variable {r d y : BitVec 32} {t : State}

theorem predicted.more (v u : State) (model : predicted b own E s m h r y) :
    predicted b own E s m (⟨1,v,u,.none⟩ :: h) r y := by
  refine ⟨⟨model.1, ?_⟩, ?_⟩
  · intro mem
    exact absurd mem (show 1 ∉ [0] by decide)
  · change value (header.seen s (repliesOf header.assumed true own [0] (⟨1,v,u,.none⟩ :: h))) m = _
    rw [replies_other (by change 1 ∉ [0]; decide)]
    exact model.2

theorem locate {i : Nat} (f : RunFacts b plan own E s)
    (ok : Layout.callOK 0x840 Steps.soft.listing i (BitVec.ofNat 64 0x7e0) = true)
    (place : 0x840 + 4 * i ∈ location.calls)
    (a : SavedFrame own s w) (view : WordAt own w.V d) (x : w.g[19].setWidth 32 = r)
    (model : predicted b own E s m h r y)
    (after : ∀ (u : State) (z : StateSnap) (hs : History), SavedFrame own s z →
      WordAt own z.V d → z.g[19].setWidth 32 = r → z.g[0] = own.errno →
      predicted b own E s m hs r y → rest b plan own E s m u hs (site (image b) (i+1)) z) :
    rest b plan own E s m t h (site (image b) i) w := by
  have small : StackGiven (32 + 0) E s :=
    ⟨f.frame, Nat.le_trans (by decide) f.stack.room, f.stack.low, f.stack.aligned⟩
  have loc := f.locationOK f.nz
  have callSite := Library.Site.of (library := [b + BitVec.ofNat 64 0x7e0]) (out := w)
    f.loaded f.good (callOk b i 0x7e0 ok) loc.1 List.mem_cons_self small a.sp
    (by decide) (by decide) (by decide)
  refine heapRest_call_quiet (k := 1) (distance := 0x7e0) (f := location.far b own s)
    (c := location.contract () header.caller b own h) f.good f.det callSite rfl rfl rfl rfl rfl ?_
    f.steady f.starts ?_ ?_ (fun _ _ => ⟨trivial, trivial⟩) ?_
  · rw [pcEq]
    exact List.mem_map.mpr ⟨_,place,rfl⟩
  · rintro _ ⟨j,hj,_⟩
    omega
  · intro v comes owed due
    rw [pcEq] at comes
    exact (loc.2.2 .call _ place h v comes owed due nofun).1
  · intro v u z _ gives g _ back
    have ch : ∀ q, (location.contract () header.caller b own h).Changes v q →
        own.whole q ∧ ¬ InFootX own.errno 4 q := by
      rintro q (⟨lib,no⟩ | taken)
      · exact ⟨(own.steady f.steady f.starts h q).mp lib, no⟩
      · cases taken
    have frame := a.after f.frame f.clear (.inl rfl) (fun q c => (ch q c).1) back
    rw [next]
    refine after u z _ frame (Versions.wordView.carry view ?_) ?_ ?_ (model.more v u)
    · intro j hj
      refine back.same _ (heap_low f.perm.read.low hj) (by rw [view j hj]; rfl)
        (fun c => (ch _ c).2 ⟨j,hj,rfl⟩) ?_
      rintro ⟨k,hk,_⟩
      omega
    · rw [back.saved 19 (by decide) (by decide) (by decide)]
      exact x
    · rw [g]
      exact gives.1.1

theorem failure (f : RunFacts b plan own E s) (a : SavedFrame own s w)
    (view : WordAt own w.V d) (x : w.g[0].setWidth 32 = -1#32)
    (model : predicted b own E s m h (-1#32) (if d = 13#32 then 1#32 else d)) :
    rest b plan own E s m t h (site (image b) 4) w := by
  obtain ⟨frame, res⟩ := copiedFrame (image b) a
  have guard5 := branch (image b) w
  rw [x] at guard5
  refine heapRest_own rfl (path1.body f.loaded f.good f.det t _ w guard5) ?_
  refine locate (i := 10) f (by decide +kernel) (by decide) frame view (res.trans x) model ?_
  intro u z hs saved word result' addr pred
  by_cases eq : d = 13#32
  · subst d
    refine heapRest_stays ?_
    intro stays
    obtain ⟨fl, flags, guard13⟩ := cmp (image b) z 13#32
    refine heapRest_own rfl (path4.body f.loaded f.good f.det u _ z 13#32
      (by rw [address addr]; exact f.perm.span)
      (by rw [address addr]; exact errnoRead f.perm.read stays word) ⟨fl, flags, guard13⟩) ?_
    obtain ⟨frame', res'⟩ := cmpFrame (image b) saved 13#32
    refine locate (i := 14) f (by decide +kernel) (by decide) frame' word
      (by rw [res']; exact result') pred ?_
    intro u' z' hs' saved' _ result'' addr' pred'
    exact replace13 f saved' result'' addr' pred'
  · rw [ite_eq_right eq] at pred
    exact different f saved word result' addr eq pred
end

/-! At the call, check the argument, the stack and the original errno.
On return, use the word promised by the descriptor to interpret the reply. -/
section
variable {E : Env} {s : State} {m : header.Held} {own : Own} {plan : AccessPlan}
  {b : BitVec 64} {img : Image} {w : StateSnap} {h : History}

abbrev stepContract (b : BitVec 64) (own : Own) :=
  stepping.contract models.1 true b own []

variable {v t : State} {d : BitVec 32}
theorem found (b : BitVec 64) (m : header.Held) (g : ErrnoGiven own [] E v true m.errno) :
    stepping.Finds b own [] E v m :=
  ⟨trivial, trivial, trivial, trivial, g, trivial⟩

theorem stepDue (b : BitVec 64) (m : header.Held) (g : ErrnoGiven own [] E v true m.errno)
    (away : ∀ q, Library.Stack 32 v q → ¬ own.bytes [] q) :
    (stepContract b own).Owes 32 E v := by
  refine ⟨?_, nofun, m, found b m g, ?_, ?_⟩
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact Or.inl rfl
  · intro i j hi hj lt
    change j < 1 at hj
    omega
  · intro _ a ha
    obtain rfl := List.mem_singleton.mp ha
    exact away

theorem firstCall
    (ev : PathCall.Entry E (b + BitVec.ofNat 64 0x7f0) (site (image b) 3) s (entryOut (image b) s) v)
    (g : ErrnoGiven own [] E v true m.errno) (t : State) :
    followed b own E s m [⟨0,v,t,.none⟩] := by
  refine ⟨trivial, fun _ => ⟨⟨0, by decide⟩, ([((header.seen s).x 0 |>.setWidth 32).toNat], (), m),
    rfl, rfl, ?_, rfl, m, found b m g, trivial, trivial, rfl, rfl, rfl⟩⟩
  have arg0 : v.regs.gpr[0] = s.regs.gpr[0] :=
    (ev.regs.regs 0 (by decide) (by decide)).trans (entry_regs _ _ 0 (by decide) (by decide))
  change [(s.regs.gpr[0].setWidth 32).toNat] = [(v.regs.gpr[0].setWidth 32).toNat]
  rw [arg0]

theorem afterStep (f : RunFacts b plan own E s)
    (a : SavedFrame own s w) (g : w.g = t.regs.gpr) (mem : w.V = memory t)
    (first : followed b own E s m [⟨0,v,t,.none⟩]) (word : WordAt own (memory t) d)
    (cases' : (t.regs.gpr[0].setWidth 32 = 0#32 ∧ d = m.errno) ∨
      t.regs.gpr[0].setWidth 32 = -1#32) :
    rest b plan own E s m t [⟨0,v,t,.none⟩] (site (image b) 4) w := by
  have view : WordAt own w.V d := mem ▸ word
  have eq : value (header.seen s (header.replies own [⟨0,v,t,.none⟩])) m =
      if t.regs.gpr[0].setWidth 32 = 0#32 then answer 0#32 m.errno else
      answer (-1#32) (if errnoIn true own t = some 13#32 then 1#32 else (errnoIn true own t).getD 0#32) := rfl
  rcases cases' with ⟨zero, same⟩ | fail
  · refine success f a view (by rw [g]; exact zero) ⟨first, ?_⟩
    rw [eq, ite_eq_left zero, same]
  · refine failure f a view (by rw [g]; exact fail) ⟨first, ?_⟩
    rw [eq, fail, ite_eq_right (by decide), replyErr word]
    simp

theorem callStep (f : RunFacts b plan own E s)
    (assume : step.Holds models.1 header.caller b own E s [code b] (targets b s own)
      (fun _ => scopeOf s own) 0)
    (nz : b + BitVec.ofNat 64 0x7f0 ≠ 0#64)
    (initialErr : ErrnoGiven own [] E s true m.errno) :
    rest b plan own E s m s [] (site (image b) 3) (entryOut (image b) s) := by
  have a := saved_entry own s (image b)
  have callSite := Library.Site.of (library := [b + BitVec.ofNat 64 0x7f0])
    (out := entryOut (image b) s) f.loaded f.good (callOk b 3 0x7f0 (by decide +kernel))
    (assume nz).1 List.mem_cons_self f.stack a.sp (by decide) (by decide) (by decide)
  refine heapRest_call_described (k := 0) (d := stepping) (model := models.1) (lib := true)
    (calls := [0x84c]) (callDist := 0x84c) (jumps := []) (inner := []) (keeps := []) (vectors := .kept)
    f.good f.det nz List.mem_cons_self (pcEq b 3) callSite assume rfl f.steady f.starts
    (fun q hit => f.clear q (Library.lent_in a.sp hit)) ?_ ?_
  · intro v ev
    refine stepDue b m (beforeStep ev initialErr f.starts f.clear) ?_
    intro q stk byte
    unfold Library.Stack at stk
    rw [ev.snap.2.2.1] at stk
    exact f.clear _ (Library.lent_in a.sp stk) ((f.starts q).mpr byte)
  · intro v t w ev gives _ g mem after
    have initial' := beforeStep ev initialErr f.starts f.clear
    have frame := a.after f.frame f.clear (.inr rfl) (fun q c =>
      (f.starts q).mpr (described_changes_readOnly (d := stepping) (model := models.1) (lib := true)
        (base := b) (v := v) (fun _ => nofun) (fun _ => nofun) (fun _ => nofun) c)) after
    obtain ⟨out, ⟨_, alt⟩, result', _, left⟩ := gives.2 E m (found b m initial')
    have word : WordAt own (memory t) out.left.errno := left.2.2.2.1
    rw [next]
    refine afterStep f frame g mem (firstCall ev initial' t) word ?_
    rcases alt with ⟨zero, same⟩ | ⟨fail, _⟩
    · exact .inl ⟨result'.trans zero, same⟩
    · exact .inr (result'.trans fail)
end

/-! The proof covers every page-aligned base below 2^54. The contracts of step
and the address helper are assumptions of WorksJoint. -/
section
variable {E : Env} {s : State} {m : header.Held} {own : Own} {plan : AccessPlan}
  {b : BitVec 64} {img : Image} {w : StateSnap} {h : History}

theorem targetNE {d : Nat} (low : b.toNat < 2^54) (pos : 0 < d) (small : d < 4096) :
    b + BitVec.ofNat 64 d ≠ 0#64 := by
  intro eq
  have e := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e
  omega

theorem works (base : BitVec 64) (_page : base.toNat % 4096 = 0) (low : base.toNat < 2^54) :
    WorksJoint header models base (fun _ _ => True) (fun _ _ => 64) none (exactly value) := by
  refine ⟨nofun, ?_⟩
  intro plan E s l good det start own hid m hs prem
  obtain ⟨_, ⟨assume, loc, _⟩, _, ⟨_, _, _, _, _, _, _, _, _, err, _⟩,
    _, lent, _, library, away, _⟩ := prem
  have stack : StackGiven (32 + 32) E s := lent (show (64 : Nat) ≠ 0 by decide)
  have clear : Clear own s := fun q hit => away rfl _ List.mem_cons_self q hit
  obtain ⟨steady, starts⟩ := library rfl
  have p := permissions err starts
  intro n ours all
  refine heapRest_ends (all := areasOf s own) (Good := doneAt base own E s m)
    (far := step.far base own s) (more := [location.far base own s]) own start (startSnap s) ?_
  intro ret link
  have f : RunFacts base plan own E s :=
    ⟨l, good, det, stack, clear, p, ret, link, steady rfl, starts, loc, targetNE low (by decide) (by decide)⟩
  have grant := f.frame
  have a0 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) (loc0 s)
  have a2 := FrameSlots.grantAt grant 16 8 8 (by decide) (by decide) (by decide) (loc2 s (image base))
  exact heapRest_own rfl (path0.body f.loaded good det s (scopeOf s own) (initial s)
    (stack_scope a0.1) (FrameSlots.aligned grant 2 (by decide) (FrameSlots.top _ 32))
    a0.2 (stack_scope a2.1) a2.2 (FrameSlots.aligned grant 0 (by decide) (loc0 s)))
    (callStep f assume (targetNE low (by decide) (by decide)) err)
end

end OpenDoor.soft
end
