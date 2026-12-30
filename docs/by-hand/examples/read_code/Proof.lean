/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Entry.CallSafety.LibraryDescribedCopy
import OpenDoor.read_code
import OpenDoor.read_code.Paths
import CertiFFI.Card.Entry.CallSafety.LibraryByHand
import CertiFFI.Card.Entry.CallSafety.JointClaimRules
import CertiFFI.Card.Entry.CallSafety.TransferOps
import CertiFFI.Card.Entry.CallSafety.MemoryValues
import CertiFFI.Card.Entry.CallSafety.AccessWindow
/-! `unsigned long read_code(const unsigned char *from, size_t n)`, 11 instructions of our own program (read_code.c): `n` bytes, at most 8, are copied by `memcpy` into a number that was 0, and the number is the result. gcc turns the call into `__memcpy_chk(&code, from, n, 8)`, for it knows the size of the target, but not that `n` fits.
CONDITIONAL on `__memcpy_chk`: assumed, not proved, by the description in LibraryDescribedCopy.lean. -/
noncomputable section
namespace OpenDoor.read_code
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open KitMem (InFootX Untagged)
open CertiFFI.Card.Interrupt (SpanAt)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open Steps.read_code

/-! ## The statement -/
/-- The message: x1 bytes at x0, only read. -/
abbrev message : ArrayArg := ⟨1, .reg 0, .reg 1, .read⟩
/-- `__memcpy_chk`. 256 bytes of stack are the author's number. -/
abbrev copy : Assumption := { entry := .at_ 0x1000ba00, room := 256, calls := [0x1000080c], says := .described Library.C.memcpyChkSays }
abbrev header : Header := { code := fun _ => code, arrays := [message], assumed := [copy], free18 := true, kept := 18, answer := .bits 0 0 64 }
def models : Models header.assumed := (Library.C.memcpyChkModel, ())
/-- The caller owes a pointer that is not NULL, and at most 8 bytes. -/
def allowed (x : header.Seen) (_ : header.Held) : Prop := x.x 0 ≠ 0#64 ∧ (x.x 1).toNat ≤ 8
/-- The number whose bytes are those of the message, the first one lowest; the bytes behind the message are 0. -/
def number_ (xs : List (BitVec (1 * 8))) : BitVec 64 := Versions.pack (fun i => xs[i]?.getD 0) 8
def value (_ : header.Seen) (m : header.Held) : End header := .returns ⟨number_ m.arrays.1, (), ⟨(), ((), ()), (), (), (), ()⟩, []⟩
theorem sound : header.sound 288 = true := rfl

/-! ## The proof -/
/-- `ys`: what stood in the target; `xs`: the source. -/
def input (ys xs : List (BitVec (1 * 8))) : Held [] Library.C.memcpyChkSays.arrays [] false [] := ⟨(), (ys, xs, ()), (), (), (), (), ()⟩
abbrev contract (own : Own) := copy.contract Library.C.memcpyChkModel header.caller 0 own []
theorem writeAt {E : Env} {s v : State} {target pc p : BitVec 64} {z : StateSnap} {n : Nat} (ent : PathCall.Entry E target pc s z v)
    (g : Access.WriteGrant E s p n) : Access.WriteGrant E v p n :=
  ⟨⟨g.low, fun j hj => ent.regs.walks.normal (g.normal j hj)⟩, fun j hj => (g.byte j hj).carry ent.regs.walks, g.inW⟩
theorem byte_of {V : Bytes} {p : BitVec 64} {xs : List (BitVec (1 * 8))} (h : StoreLoop.Words V p 1 xs) (k : Nat) (hk : k < xs.length) : V (p + BitVec.ofNat 64 k) = some (xs[k]?.getD 0) := by
  have h := h k hk 0 (by decide)
  rw [Nat.one_mul, BitVec.add_zero] at h
  rw [h]
  exact congrArg some (BitVec.eq_of_getLsbD_eq fun i hi => by simp [hi])
theorem words_of {V : Bytes} {p : BitVec 64} {xs : List (BitVec (1 * 8))} (h : ∀ k < xs.length, V (p + BitVec.ofNat 64 k) = some (xs[k]?.getD 0)) : StoreLoop.Words V p 1 xs := by
  intro k hk j hj
  obtain rfl : j = 0 := by omega
  rw [Nat.one_mul, BitVec.add_zero, h k hk]
  exact congrArg some (BitVec.eq_of_getLsbD_eq fun i hi => by simp [hi])

/-- What the function finds at the call: x0 leads to the number on our stack, x1 to the message, x2 is its length, x3 is 8. -/
theorem finds {E : Env} {v : State} {own : Own} {to p : BitVec 64} {xs : List (BitVec (1 * 8))} (x0 : arg 64 v 0 = to) (x1 : arg 64 v 1 = p) (x2 : (arg 64 v 2).toNat = xs.length) (x3 : arg 64 v 3 = 8#64)
    (nn : to ≠ 0#64) (np : p ≠ 0#64) (fit : xs.length ≤ 8) (g : Access.WriteGrant E v to xs.length) (r : Access.ReadGrant v p xs.length) (words : StoreLoop.Words (memory v) p 1 xs) :
    Library.C.memcpyChkSays.Finds 0 own [] E v (input (List.replicate xs.length 0) xs) := by
  refine ⟨trivial, ⟨⟨?_, ?_, Nat.mod_one _, ?_, ?_⟩, ⟨x2, ?_, Nat.mod_one _, ?_, fun h => absurd rfl h⟩, trivial⟩, trivial, trivial, trivial, ?_, ?_, ?_, ?_⟩
  · show (arg 64 v 2).toNat = (List.replicate xs.length (0 : BitVec (1 * 8))).length
    rw [x2, List.length_replicate]
  · show (arg 64 v 0).toNat + 1 * (List.replicate xs.length (0 : BitVec (1 * 8))).length ≤ 2^55
    rw [x0, List.length_replicate, Nat.one_mul]; exact g.low
  · rintro (h | h) <;> cases h
  · intro _
    show Access.WriteGrant E v (arg 64 v 0) (1 * (List.replicate xs.length (0 : BitVec (1 * 8))).length)
    rw [x0, List.length_replicate, Nat.one_mul]; exact g
  · show (arg 64 v 1).toNat + 1 * xs.length ≤ 2^55
    rw [x1, Nat.one_mul]; exact r.low
  · intro _
    show Access.ReadGrant v (arg 64 v 1) (1 * xs.length) ∧ StoreLoop.Words (memory v) (arg 64 v 1) 1 xs
    rw [x1, Nat.one_mul]; exact ⟨r, words⟩
  · show arg 64 v 0 ≠ 0#64
    rw [x0]; exact nn
  · show arg 64 v 1 ≠ 0#64
    rw [x1]; exact np
  · show (arg 64 v 2).toNat ≤ (arg 64 v 3).toNat
    rw [x2, x3]; exact fit
  · exact List.length_replicate

/-- All that the call can change: the first `n` bytes of the number, and the library's own memory. -/
theorem changed {v : State} {own : Own} {to : BitVec 64} {n : Nat} (x0 : arg 64 v 0 = to) (x2 : (arg 64 v 2).toNat = n) (starts : own.Starts []) (q : BitVec 64)
    (ch : (contract own).Changes v q) : own.whole q ∨ Claim.bytes to n q := by
  rcases ch with (⟨_, h⟩ | ⟨_, m, found, a, mem, wr, hit⟩) | h
  · exact .inl ((starts q).mpr h)
  · right
    rcases List.mem_cons.mp mem with rfl | mem
    · have len : (arg 64 v 2).toNat = m.arrays.1.length := found.2.1.1.count
      change Claim.bytes (arg 64 v 0) (1 * m.arrays.1.length) q at hit
      rw [Nat.one_mul, ← len, x2, x0] at hit
      exact hit
    · cases List.mem_singleton.mp mem
      cases wr
  · cases h

theorem eight (g : Vector (BitVec 64) 31) : KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 8, 3⟩ : MoveWide.Fields) g = 8#64 := by
  change KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 8, 3⟩ : MoveWide.Fields) (Vector.replicate 31 0) = _
  decide +kernel

theorem works : WorksJoint header models 0 allowed (fun _ _ => 288) none (exactly value) := by
  refine ⟨nofun, ?_⟩
  intro plan E s l good det start own hid m hs prem
  have l : Steps.read_code.Loaded image plan E := l
  obtain ⟨_, ⟨assume1, _⟩, _, giv, may, lent, sep, library, away, _⟩ := prem
  obtain ⟨_, starts⟩ := library rfl
  have data : ArrayGiven message E s m.arrays.1 := giv.2.2.2.2.2.2.1.1
  generalize xsE : m.arrays.1 = xs at data
  have count : (arg 64 s 1).toNat = xs.length := data.count
  have stack : StackGiven (32 + 256) E s := lent (show (288 : Nat) ≠ 0 by decide)
  have grant := Library.StackGiven.frame stack (by decide) (by decide)
  have small := Library.StackGiven.small stack
  let p : BitVec 64 := s.regs.gpr[0]
  have ptr : arg 64 s 0 = p := arg_64 s 0 (by decide)
  have len1 : s.regs.gpr[1].toNat = xs.length := (congrArg BitVec.toNat (arg_64 s 1 (by decide))).symm.trans count
  have np : p ≠ 0#64 := by rw [← ptr]; exact may.1
  have fit : xs.length ≤ 8 := by rw [← count]; exact may.2
  obtain ⟨reads, words⟩ : Access.ReadGrant s p xs.length ∧ StoreLoop.Words (memory s) p 1 xs := by
    have g : Access.ReadGrant s (arg 64 s 0) (1 * xs.length) ∧ StoreLoop.Words (memory s) (arg 64 s 0) 1 xs := data.read (.inl rfl)
    rw [ptr, Nat.one_mul] at g; exact g
  have stackArea : (⟨true, below s 288, 288⟩ : Area) ∈ header.allAreas 0 s hid 288 m := List.mem_cons_self ..
  have dataArea : (⟨false, p, xs.length⟩ : Area) ∈ header.allAreas 0 s hid 288 m := by
    have h : (⟨false, arg 64 s 0, 1 * m.arrays.1.length⟩ : Area) ∈ header.allAreas 0 s hid 288 m := List.Mem.tail _ (List.Mem.head _)
    rw [xsE, ptr, Nat.one_mul] at h; exact h
  have apart : Versions.Apart (below s 288) 288 p xs.length := by
    change ApartAll [] [⟨true, below s 288, 288⟩, ⟨false, arg 64 s 0, 1 * m.arrays.1.length⟩] at sep
    rw [xsE, ptr, Nat.one_mul] at sep
    rcases sep 0 1 (by simp) (by simp) (by decide) with h | h | h
    · cases h.1
    · exact h
    · simp at h
  let low_ : BitVec 64 := s.regs.SP_EL0 - BitVec.ofNat 64 32
  have base_ : below s 288 + BitVec.ofNat 64 256 = low_ := by
    show s.regs.SP_EL0 - BitVec.ofNat 64 288 + BitVec.ofNat 64 256 = s.regs.SP_EL0 - BitVec.ofNat 64 32
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  -- the message lies outside of our stack
  have clear : ∀ k < xs.length, ¬ Library.Stack 288 s (p + BitVec.ofNat 64 k) := by
    rintro i hi ⟨j, hj, eq⟩
    have bad := apart i hi
    rw [eq, below, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at bad
    omega
  have wide : ∀ {b : BitVec 64} {n a : Nat}, SpanAt (InFootX (s.regs.SP_EL0 - BitVec.ofNat 64 32) 32) b n a →
      SpanAt (InAreas (header.allAreas 0 s hid 288 m ++ header.errnoArea own)) b n a := fun h =>
    ⟨h.low, h.aligned, fun i hi => ⟨_, List.mem_append_left _ stackArea, Library.frame_stack (F := 32) (room := 256) (h.covers i hi)⟩⟩
  refine Rest.ends (far := Assumption.far 0 own s copy) (more := []) start (startSnap s) fun low link => ?_
  -- stp x29, x30, [sp, #-32]!; mov x2, x1; mov x3, #8; mov x29, sp; mov x1, x0; add x0, sp, #24; str xzr, [sp, #24]
  have sp0 : (initial s).sp = low_ + BitVec.ofNat 64 32 := FrameSlots.top _ _
  have loc0 : (initial s).sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩ = low_ + BitVec.ofNat 64 0 := FrameSlots.move sp0 (by decide +kernel)
  have acc0 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) loc0
  have sp5 : (path0.after5 image (initial s)).sp = low_ + BitVec.ofNat 64 0 := loc0
  have loc6 : baseOf (path0.after5 image (initial s)).g (path0.after5 image (initial s)).sp 31 + BitVec.ofInt 64 24 = low_ + BitVec.ofNat 64 24 := FrameSlots.move sp5 (by decide +kernel)
  have acc6 := FrameSlots.grantAt grant 24 8 8 (by decide) (by decide) (by decide) loc6
  refine Rest.own (path0.body (img := image) l good det s _ (initial s) (wide acc0.1) (FrameSlots.aligned grant 2 (by decide) sp0) acc0.2 (wide acc6.1) acc6.2 (FrameSlots.aligned grant 0 (by decide) sp5)) ?_
  let a : StateSnap := path0.out image (initial s)
  have regsA : ∀ j (hj : j < 31), 4 ≤ j → j ≠ 29 → a.g[j] = s.regs.gpr[j] := by
    intro j hj lo n29
    change (((((s.regs.gpr.setIfInBounds 2 _).setIfInBounds 3 _).setIfInBounds 29 _).setIfInBounds 1 _).setIfInBounds 0 _)[j] = _
    rw [Vector.getElem_setIfInBounds_ne _ (by omega), Vector.getElem_setIfInBounds_ne _ (by omega), Vector.getElem_setIfInBounds_ne _ (by omega), Vector.getElem_setIfInBounds_ne _ (by omega), Vector.getElem_setIfInBounds_ne _ (by omega)]
  have a0 : a.g[0] = low_ + BitVec.ofNat 64 24 := by
    change (((((s.regs.gpr.setIfInBounds 2 _).setIfInBounds 3 _).setIfInBounds 29 _).setIfInBounds 1 _).setIfInBounds 0 _)[0] = _
    rw [Vector.getElem_setIfInBounds_self]
    refine (Transfer.addSP _ _ _ 0 24).trans ?_
    exact congrArg (· + BitVec.setWidth 64 24#12) ((show _ = _ from loc0).trans (BitVec.add_zero _))
  have a1 : a.g[1] = p := by
    change (((((s.regs.gpr.setIfInBounds 2 _).setIfInBounds 3 _).setIfInBounds 29 _).setIfInBounds 1 _).setIfInBounds 0 _)[1] = _
    rw [Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_self]
    refine (Transfer.copyX _ 0 1 (by decide)).trans ?_
    change (((s.regs.gpr.setIfInBounds 2 _).setIfInBounds 3 _).setIfInBounds 29 _)[0] = _
    rw [Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_ne _ (by decide)]
  have a2 : a.g[2] = s.regs.gpr[1] := by
    change (((((s.regs.gpr.setIfInBounds 2 _).setIfInBounds 3 _).setIfInBounds 29 _).setIfInBounds 1 _).setIfInBounds 0 _)[2] = _
    rw [Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_self]
    exact Transfer.copyX _ 1 2 (by decide)
  have a3 : a.g[3] = 8#64 := by
    change (((((s.regs.gpr.setIfInBounds 2 _).setIfInBounds 3 _).setIfInBounds 29 _).setIfInBounds 1 _).setIfInBounds 0 _)[3] = _
    rw [Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_self]
    exact eight _
  have spA : a.sp = s.regs.SP_EL0 - BitVec.ofNat 64 32 := Eq.trans (show _ = _ from loc0) (BitVec.add_zero _)
  have pair := FrameSlots.storePair (V := (initial s).V) (Versions.storeReg (initial s).g 29 (by decide)) (Versions.storeReg (initial s).g 30 (by decide)) loc0
  have v5 : (path0.after5 image (initial s)).V = patch (initial s).V ((initial s).sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩) 16
      (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 29 (KitL1.onGpr (initial s).g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 30 (KitL1.onGpr (initial s).g))).extractLsb' (8 * j) 8) := rfl
  have v6 : a.V = patch (path0.after5 image (initial s)).V (baseOf (path0.after5 image (initial s)).g (path0.after5 image (initial s)).sp 31 + BitVec.ofInt 64 24) 8
      (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 31 (KitL1.onGpr (path0.after5 image (initial s)).g))).extractLsb' (8 * j) 8) := rfl
  have slot29 : Saved.Spill a.V (low_ + BitVec.ofNat 64 0) 8 s.regs.gpr[29] := by
    rw [v6, v5]; exact FrameSlots.carry (size := 8) pair.1 (by decide) (by decide) loc6 _
  have slot30 : Saved.Spill a.V (low_ + BitVec.ofNat 64 8) 8 s.regs.gpr[30] := by
    rw [v6, v5]; exact FrameSlots.carry (size := 8) pair.2 (by decide) (by decide) loc6 _
  have zero : Saved.Spill a.V (low_ + BitVec.ofNat 64 24) 8 (0 : BitVec 64) := by
    rw [v6]; exact FrameSlots.storeWord (stored_zero _).2.2 loc6
  have mem : Versions.Effect (memory s) a.V low_ 32 := by
    rw [v6, v5]; exact FrameSlots.effect (size := 8) (FrameSlots.effect (size := 16) (V := (initial s).V) (fun _ _ => rfl) (by decide) (by decide) loc0 _) (by decide) (by decide) loc6 _
  have far := Library.outside_frame (room := 256) mem
  let to : BitVec 64 := low_ + BitVec.ofNat 64 24
  have hold : Access.WriteGrant E s to 8 := (Access.WriteGrant.ofByteBudget grant).sub 24 8 (by decide)
  have toIs : to = below s 288 + BitVec.ofNat 64 280 := by
    show low_ + _ = _
    rw [← base_, BitVec.add_assoc, ← BitVec.ofNat_add]
  have highStack : 288 ≤ s.regs.SP_EL0.toNat := stack.room
  have topStack : s.regs.SP_EL0.toNat ≤ 2^55 := stack.low
  have nto : to ≠ 0#64 := by
    intro e
    have e := congrArg BitVec.toNat (toIs.symm.trans e)
    simp only [below, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at e
    omega
  -- bl __memcpy_chk
  have at7 : site image 7 = 0 + BitVec.ofNat 64 0x1000080c := by decide +kernel
  have at8 : 0 + BitVec.ofNat 64 0x1000080c + 4#64 = site image 8 := by decide +kernel
  obtain ⟨there, _, assume1⟩ := assume1 (show (0 + BitVec.ofNat 64 0x1000ba00 : BitVec 64) ≠ 0#64 by decide)
  have old1 := Library.Site.of (library := [0 + BitVec.ofNat 64 0x1000ba00]) (target := 0 + BitVec.ofNat 64 0x1000ba00) (i := 7) l good (by decide +kernel) there (List.mem_cons_self ..) stack spA (by decide) (by decide) (by decide)
  rw [show Layout.pc image.read_codePC Steps.read_code.listing 7 = 0 + BitVec.ofNat 64 0x1000080c from at7] at old1
  rw [at7]
  have args : ∀ v, PathCall.Entry E (0 + BitVec.ofNat 64 0x1000ba00) (0 + BitVec.ofNat 64 0x1000080c) s a v →
      arg 64 v 0 = to ∧ arg 64 v 1 = p ∧ (arg 64 v 2).toNat = xs.length ∧ arg 64 v 3 = 8#64 := fun v ent =>
    ⟨(arg_64 v 0 (by decide)).trans ((ent.regs.regs 0 (by decide) (by decide)).trans a0), (arg_64 v 1 (by decide)).trans ((ent.regs.regs 1 (by decide) (by decide)).trans a1),
      (congrArg BitVec.toNat ((arg_64 v 2 (by decide)).trans ((ent.regs.regs 2 (by decide) (by decide)).trans a2))).trans len1, (arg_64 v 3 (by decide)).trans ((ent.regs.regs 3 (by decide) (by decide)).trans a3)⟩
  have lowP : p.toNat + xs.length ≤ 2^55 := reads.low
  -- the message is still there when the function is entered
  have still : ∀ v, PathCall.Entry E (0 + BitVec.ofNat 64 0x1000ba00) (0 + BitVec.ofNat 64 0x1000080c) s a v → ∀ k < xs.length, memory v (p + BitVec.ofNat 64 k) = some (xs[k]?.getD 0) := fun v ent k hk =>
    (ent.snap.2.2.2.2 _ (Library.untagged_at lowP hk)).trans ((far _ (clear k hk)).trans (byte_of words k hk))
  have found : ∀ v, PathCall.Entry E (0 + BitVec.ofNat 64 0x1000ba00) (0 + BitVec.ofNat 64 0x1000080c) s a v →
      Library.C.memcpyChkSays.Finds 0 own [] E v (input (List.replicate xs.length 0) xs) := fun v ent => by
    obtain ⟨x0, x1, x2, x3⟩ := args v ent
    have g := (writeAt ent hold).sub 0 xs.length (by omega)
    rw [BitVec.add_zero] at g
    exact finds x0 x1 x2 x3 nto np fit g ⟨⟨lowP, fun j hj => ent.regs.walks.normal (reads.normal j hj)⟩, fun j hj => by rw [show Translate.el0ReadByte? (seeReset v) (p + BitVec.ofNat 64 j) = _ from still v ent j hj]; rfl⟩ (words_of (still v ent))
  refine Rest.call (k := 0) (c := contract own) (signs := false) (own := own) (distance := 0x1000ba00) good det
    (fun v came due pay => (assume1 .call 0x1000080c (List.mem_singleton.mpr rfl) [] v came due pay nofun).1)
    ⟨⟨_, rfl, rfl, rfl, rfl, List.mem_singleton.mpr rfl⟩, old1.row, old1.resume, old1.stack, old1.below, old1.level⟩
    (fun v ent => ?_) ?_
  · obtain ⟨x0, x1, x2, x3⟩ := args v ent
    have lower : below v 256 = below s 288 := by
      unfold below
      rw [ent.regs.sp, spA, BitVec.sub_sub]
      rfl
    have areas : (⟨true, below v 256, 256⟩ : Area) :: Library.C.memcpyChkSays.areas 0 v (input (List.replicate xs.length 0) xs) = [⟨true, below s 288, 256⟩, ⟨true, to, xs.length⟩, ⟨false, p, xs.length⟩] := by
      show [(⟨true, below v 256, 256⟩ : Area), ⟨true, arg 64 v 0, 1 * (List.replicate xs.length (0 : BitVec (1 * 8))).length⟩, ⟨false, arg 64 v 1, 1 * xs.length⟩] = _
      rw [lower, x0, x1, List.length_replicate, Nat.one_mul]
    refine ⟨⟨?_, nofun, _, found v ent, ?_, ?_⟩, trivial⟩
    · intro w mw
      cases List.mem_singleton.mp mw
      simp [RegBits.ok, Ranges.has]
    · show ApartAll [] ((⟨true, below v 256, 256⟩ : Area) :: Library.C.memcpyChkSays.areas 0 v (input (List.replicate xs.length 0) xs))
      rw [areas]
      intro i j _ hj lt
      have hj3 : j < 3 := hj
      have cases_ : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
      rcases cases_ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine .inr (.inl ?_)
      · show Versions.Apart (below s 288) 256 to xs.length
        intro k hk
        rw [toIs, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
        omega
      · show Versions.Apart (below s 288) 256 p xs.length
        exact fun k hk => Nat.le_trans (by decide) (apart k hk)
      · show Versions.Apart to xs.length p xs.length
        intro k hk
        have h := apart k hk
        rw [toIs]
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢
        omega
    · intro _ c mc q hit bad
      have whole := (starts q).mpr bad
      have mc : c ∈ (⟨true, below v 256, 256⟩ : Area) :: Library.C.memcpyChkSays.areas 0 v (input (List.replicate xs.length 0) xs) := mc
      rw [areas] at mc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mc
      rcases mc with rfl | rfl | rfl
      · obtain ⟨i, hi, e⟩ := hit
        exact away rfl _ stackArea q ⟨i, Nat.lt_of_lt_of_le hi (show (256 : Nat) ≤ 288 by decide), e⟩ whole
      · obtain ⟨i, hi, e⟩ := hit
        have hi : i < xs.length := hi
        exact away rfl _ stackArea q ⟨280 + i, show 280 + i < 288 by omega, by rw [e, BitVec.ofNat_add, ← BitVec.add_assoc]; exact congrArg (· + _) toIs⟩ whole
      · exact away rfl _ dataArea q hit whole
  intro v1 d1 w1 ent1 gives1 same1 view1 behind1
  rw [at8]
  obtain ⟨x0, x1, x2, x3⟩ := args v1 ent1
  -- in our frame the call changes the first bytes of the number, and nothing else
  have stays : ∀ k < 32, ¬ (24 ≤ k ∧ k < 24 + xs.length) → w1.V (low_ + BitVec.ofNat 64 k) = a.V (low_ + BitVec.ofNat 64 k) := by
    intro k hk no
    have frame : IsaWitness.Release.Export.Entry.CallSafety.Claim.Library.Frame 32 s (low_ + BitVec.ofNat 64 k) := ⟨k, hk, rfl⟩
    refine behind1.same _ (fun ch => ?_) (Library.frame_apart spA small frame)
    rcases changed x0 x2 starts _ ch with h | ⟨i, hi, e⟩
    · exact away rfl _ stackArea _ (Library.frame_stack (F := 32) (room := 256) frame) h
    · have e := congrArg BitVec.toNat e
      simp only [to, low_, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at e
      omega
  have back : ∀ {k : Nat} {x : BitVec 64}, k + 8 ≤ 24 → Saved.Spill a.V (low_ + BitVec.ofNat 64 k) 8 x → Saved.Spill w1.V (low_ + BitVec.ofNat 64 k) 8 x := by
    intro k x le slot i hi
    have h := slot i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h ⊢
    exact (stays (k + i) (by omega) (by omega)).trans h
  have result_ : Saved.Spill w1.V (low_ + BitVec.ofNat 64 24) 8 (number_ xs) := by
    intro i hi
    rw [show (number_ xs).extractLsb' (8 * i) 8 = xs[i]?.getD 0 from Versions.pack_byte _ hi]
    by_cases inside : i < xs.length
    · obtain ⟨out, eq, _, _, left⟩ := gives1.1.2 E _ (found v1 ent1)
      have words : StoreLoop.Words (memory d1) (arg 64 v1 0) 1 out.left.arrays.1 := left.2.1.1.2
      have e : out.left.arrays.1 = xs := eq.2.2
      rw [e, x0] at words
      exact (view1 _ (Library.untagged_at (n := 8) hold.low hi)).trans (byte_of words i inside)
    · have h := zero i hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h ⊢
      rw [stays (24 + i) (by omega) (by omega), h, List.getElem?_eq_none (by omega)]
      exact congrArg some (BitVec.extractLsb'_zero ..)
  -- ldr x0, [sp, #24]; ldp x29, x30, [sp], #32; ret
  have spW : w1.sp = low_ + BitVec.ofNat 64 0 := (behind1.sp.trans spA).trans (BitVec.add_zero _).symm
  have loc8 : baseOf w1.g w1.sp 31 + BitVec.ofInt 64 24 = low_ + BitVec.ofNat 64 24 := FrameSlots.move spW (by decide +kernel)
  have acc8 := FrameSlots.grantAt grant 24 8 8 (by decide) (by decide) (by decide) loc8
  have sp9 : (path1.after8 image w1 (number_ xs)).sp = low_ + BitVec.ofNat 64 0 := spW
  have acc9 := FrameSlots.grantAt grant 0 16 8 (by decide) (by decide) (by decide) sp9
  refine Rest.own (path1.body (img := image) l good det s _ w1 (number_ xs) s.regs.gpr[29] s.regs.gpr[30]
    (wide acc8.1) (FrameSlots.readWord grant (by decide) loc8 result_) (FrameSlots.aligned grant 0 (by decide) spW)
    (wide acc9.1) (FrameSlots.aligned grant 0 (by decide) sp9) (FrameSlots.readPair grant (by decide) sp9 (back (by decide) slot29) (back (by decide) slot30))) ?_
  let z : StateSnap := path1.out image w1 (number_ xs) s.regs.gpr[29] s.regs.gpr[30]
  have val : z.g = ((w1.g.setIfInBounds 0 (number_ xs)).setIfInBounds 29 s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30] := by
    change ((w1.g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (number_ xs)))).setIfInBounds 29 _).setIfInBounds 30 _ = _
    congr 3
  have spEnd : z.sp = s.regs.SP_EL0 := (FrameSlots.move sp9 (by decide +kernel)).trans (FrameSlots.top _ _).symm
  refine Rest.finish good det (Layout.checkedRet l (i := 10) (by decide +kernel)) low link (by show z.g[30] = _; rw [val]; simp) fun t stop floats snap => ?_
  refine ⟨fun _ => follows_none rfl .., _, rfl, fun _ => ⟨stop, floats⟩, _, _, rfl, ⟨snap.1, snap.2.1, snap.2.2.1.trans spEnd, trivial, snap.2.2.2.2⟩, ?_, by simp [AllPoint], ?_, nofun, trivial, trivial, ?_, trivial, ⟨trivial, trivial⟩, trivial, trivial, trivial, trivial⟩
  · intro j hj ge ne18
    have ge : (18 : Nat) ≤ j := ge
    have ge' : 19 ≤ j := by omega
    show z.g[j] = _
    rw [val]
    by_cases e30 : j = 30
    · subst e30; simp
    by_cases e29 : j = 29
    · subst e29; simp
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact (behind1.saved j hj ge' e30).trans (regsA j hj (by omega) e29)
  · show reg 64 z.g 0 = number_ m.arrays.1
    rw [val, xsE]; simp [reg]
  · intro q none notOwn
    have noS : ¬ Library.Stack 288 s q := fun h => none _ (List.mem_append_left _ stackArea) rfl h
    show w1.V q = _
    refine (behind1.same q (fun ch => ?_) fun h => noS (Library.lent_in (F := 32) spA h)).trans (far q noS)
    rcases changed x0 x2 starts q ch with h | ⟨i, hi, e⟩
    · exact notOwn h
    · exact noS ⟨280 + i, by omega, by rw [e, BitVec.ofNat_add, ← BitVec.add_assoc]; exact congrArg (· + _) toIs⟩
end OpenDoor.read_code
end
