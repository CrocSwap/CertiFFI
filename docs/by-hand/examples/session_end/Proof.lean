/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Entry.CallSafety.LibraryDescribedErase
import OpenDoor.session_end
import OpenDoor.session_end.Paths
import CertiFFI.Card.Entry.CallSafety.LibraryByHand
import CertiFFI.Card.Entry.CallSafety.JointClaimRules
import CertiFFI.Card.Entry.CallSafety.TransferOps
import CertiFFI.Card.Entry.CallSafety.JointBranch
import CertiFFI.Card.Entry.CallSafety.MemoryValues
import CertiFFI.Card.Entry.CallSafety.AccessWindow
/-! `void session_end(struct session *s)`, 11 instructions of our own program (wipe.c): the 32 bytes of the key are erased by `explicit_bzero`, and `open` is set to 0. gcc turns the call into `__explicit_bzero_chk(s->key, 32, 2^64 - 1)`, for it doesn't know how large the target is.
CONDITIONAL on `__explicit_bzero_chk`: assumed, not proved, by the description in LibraryDescribedErase.lean. -/
noncomputable section
namespace OpenDoor.session_end
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open KitMem (InFootX Untagged)
open CertiFFI.Card.Interrupt (SpanAt)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open Steps.session_end

/-! ## The statement -/
/-- The struct: five numbers of 8 bytes. The first four are the key, the last one is `open`. What stood there is not read. -/
abbrev session : ArrayArg := ⟨8, .reg 0, .fixed 5, .fill⟩
/-- `__explicit_bzero_chk`. 256 bytes of stack; the real one needed 16 in one run with 32 bytes (glibc 2.39). -/
abbrev erase : Assumption := { entry := .at_ 0x1000b980, room := 256, calls := [0x10000848], says := .described Library.C.explicitBzeroChkSays }
abbrev header : Header := { code := fun _ => code, arrays := [session], assumed := [erase], free18 := true, kept := 18, answer := .void }
def models : Models header.assumed := (Library.C.explicitBzeroChkModel, ())
/-- The caller owes a pointer that is not NULL. -/
def allowed (x : header.Seen) (_ : header.Held) : Prop := x.x 0 ≠ 0#64
/-- Afterwards all 40 bytes are 0: the key, and `open`. -/
def value (_ : header.Seen) (_ : header.Held) : End header := .returns ⟨(), (), ⟨(), (List.replicate 5 0#64, ()), (), (), (), ()⟩, []⟩
theorem sound : header.sound 288 = true := rfl

/-! ## The proof -/
def input (ys : List (BitVec (1 * 8))) : Held [] Library.C.explicitBzeroChkSays.arrays [] false [] := ⟨(), (ys, ()), (), (), (), (), ()⟩
abbrev contract (own : Own) := erase.contract Library.C.explicitBzeroChkModel header.caller 0 own []
theorem writeAt {E : Env} {s v : State} {target pc p : BitVec 64} {z : StateSnap} {n : Nat} (ent : PathCall.Entry E target pc s z v)
    (g : Access.WriteGrant E s p n) : Access.WriteGrant E v p n :=
  ⟨⟨g.low, fun j hj => ent.regs.walks.normal (g.normal j hj)⟩, fun j hj => (g.byte j hj).carry ent.regs.walks, g.inW⟩

/-- What the function finds at the call: x0 leads to the key, x1 is 32, x2 is 2^64 - 1. -/
theorem finds {E : Env} {v : State} {own : Own} {p : BitVec 64} (x0 : arg 64 v 0 = p) (x1 : arg 64 v 1 = 32#64) (x2 : arg 64 v 2 = 0xffffffffffffffff#64)
    (nn : p ≠ 0#64) (g : Access.WriteGrant E v p 32) : Library.C.explicitBzeroChkSays.Finds 0 own [] E v (input (List.replicate 32 0)) := by
  refine ⟨trivial, ⟨⟨?_, ?_, Nat.mod_one _, ?_, ?_⟩, trivial⟩, trivial, trivial, trivial, ?_, ?_⟩
  · show (arg 64 v 1).toNat = 32
    rw [x1]; rfl
  · show (arg 64 v 0).toNat + 1 * 32 ≤ 2^55
    rw [x0]; exact g.low
  · rintro (h | h) <;> cases h
  · intro _
    show Access.WriteGrant E v (arg 64 v 0) (1 * 32)
    rw [x0]; exact g
  · show arg 64 v 0 ≠ 0#64
    rw [x0]; exact nn
  · show (arg 64 v 1).toNat ≤ (arg 64 v 2).toNat
    rw [x1, x2]; decide

/-- All that the call can change: the key, and the library's own memory. -/
theorem changed {v : State} {own : Own} {p : BitVec 64} (x0 : arg 64 v 0 = p) (x1 : arg 64 v 1 = 32#64) (starts : own.Starts []) (q : BitVec 64)
    (ch : (contract own).Changes v q) : own.whole q ∨ Claim.bytes p 32 q := by
  rcases ch with (⟨_, h⟩ | ⟨_, m, found, a, mem, _, hit⟩) | h
  · exact .inl ((starts q).mpr h)
  · right
    cases List.mem_singleton.mp mem
    have n : (arg 64 v 1).toNat = m.arrays.1.length := found.2.1.1.count
    change Claim.bytes (arg 64 v 0) (1 * m.arrays.1.length) q at hit
    rw [Nat.one_mul, ← n, x1, x0] at hit
    exact hit
  · cases h

theorem wiped {V : Bytes} {p : BitVec 64} (h : StoreLoop.Words V p 1 (List.replicate 32 (0 : BitVec (1 * 8)))) (k : Nat) (hk : k < 32) : V (p + BitVec.ofNat 64 k) = some 0#8 := by
  have h := h k (by simpa using hk) 0 (by decide)
  rw [Nat.one_mul, BitVec.add_zero] at h
  rw [h]
  show some (BitVec.extractLsb' (8 * 0) 8 ((List.replicate 32 (0 : BitVec (1 * 8)))[k]?.getD 0)) = _
  rw [List.getElem?_replicate, ite_eq_left hk]
  rfl

theorem all_zero {V : Bytes} {p : BitVec 64} (h : ∀ k < 40, V (p + BitVec.ofNat 64 k) = some 0#8) : StoreLoop.Words V p 8 (List.replicate 5 (0 : BitVec (8 * 8))) := by
  intro i hi j hj
  have hi : i < 5 := by simpa using hi
  have e : p + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j = p + BitVec.ofNat 64 (8 * i + j) := by rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [e, h _ (by omega)]
  show some 0#8 = some (BitVec.extractLsb' (8 * j) 8 ((List.replicate 5 (0 : BitVec (8 * 8)))[i]?.getD 0))
  rw [List.getElem?_replicate, ite_eq_left hi]
  exact congrArg some (BitVec.extractLsb'_zero ..).symm
theorem count32 (g : Vector (BitVec 64) 31) : KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 32, 1⟩ : MoveWide.Fields) g = 32#64 := by
  change KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 32, 1⟩ : MoveWide.Fields) (Vector.replicate 31 0) = _
  decide +kernel
theorem most (g : Vector (BitVec 64) 31) : KitL1.moveWideG .MoveWideOp_N (⟨1, 0, 0, 2⟩ : MoveWide.Fields) g = 0xffffffffffffffff#64 := by
  change KitL1.moveWideG .MoveWideOp_N (⟨1, 0, 0, 2⟩ : MoveWide.Fields) (Vector.replicate 31 0) = _
  decide +kernel

theorem works : WorksJoint header models 0 allowed (fun _ _ => 288) none (exactly value) := by
  refine ⟨nofun, ?_⟩
  intro plan E s l good det start own hid m hs prem
  have l : Steps.session_end.Loaded image plan E := l
  obtain ⟨_, ⟨assume1, _⟩, _, giv, nonnull, lent, sep, library, away, _⟩ := prem
  obtain ⟨_, starts⟩ := library rfl
  have data : ArrayGiven session E s m.arrays.1 := giv.2.2.2.2.2.2.1.1
  have five : m.arrays.1.length = 5 := data.count
  have stack : StackGiven (32 + 256) E s := lent (show (288 : Nat) ≠ 0 by decide)
  have grant := Library.StackGiven.frame stack (by decide) (by decide)
  have small := Library.StackGiven.small stack
  let p : BitVec 64 := s.regs.gpr[0]
  have ptr : arg 64 s 0 = p := arg_64 s 0 (by decide)
  have nn : p ≠ 0#64 := by rw [← ptr]; exact nonnull
  have write : Access.WriteGrant E s p 40 := by
    have g : Access.WriteGrant E s (arg 64 s 0) (8 * m.arrays.1.length) := data.write (by decide)
    rw [five, ptr] at g; exact g
  have low40 : p.toNat + 40 ≤ 2^55 := write.low
  have level : p.toNat % 8 = 0 := by
    have a : (arg 64 s 0).toNat % 8 = 0 := data.aligned
    rwa [ptr] at a
  have stackArea : (⟨true, below s 288, 288⟩ : Area) ∈ header.allAreas 0 s hid 288 m := List.mem_cons_self ..
  have dataArea : (⟨true, p, 40⟩ : Area) ∈ header.allAreas 0 s hid 288 m := by
    have h : (⟨true, arg 64 s 0, 8 * m.arrays.1.length⟩ : Area) ∈ header.allAreas 0 s hid 288 m := List.Mem.tail _ (List.Mem.head _)
    rw [five, ptr] at h; exact h
  have apart : Versions.Apart (below s 288) 288 p 40 := by
    change ApartAll [] [⟨true, below s 288, 288⟩, ⟨true, arg 64 s 0, 8 * m.arrays.1.length⟩] at sep
    rw [five, ptr] at sep
    rcases sep 0 1 (by simp) (by simp) (by decide) with h | h | h
    · cases h.1
    · exact h
    · simp at h
  have clear : ∀ q, Claim.bytes p 40 q → ¬ Library.Stack 288 s q := by
    rintro _ ⟨i, hi, rfl⟩ ⟨j, hj, eq⟩
    have bad := apart i hi
    rw [eq, below, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at bad
    omega
  have wide : ∀ {b : BitVec 64} {n a : Nat}, SpanAt (InFootX (s.regs.SP_EL0 - BitVec.ofNat 64 32) 32) b n a →
      SpanAt (InAreas (header.allAreas 0 s hid 288 m ++ header.errnoArea own)) b n a := fun h =>
    ⟨h.low, h.aligned, fun i hi => ⟨_, List.mem_append_left _ stackArea, Library.frame_stack (F := 32) (room := 256) (h.covers i hi)⟩⟩
  refine Rest.ends (far := Assumption.far 0 own s erase) (more := []) start (startSnap s) fun low link => ?_
  -- stp x29, x30, [sp, #-32]!; mov x2, #-1; mov x1, #32; mov x29, sp; str x19, [sp, #16]; mov x19, x0
  have sp0 : (initial s).sp = (s.regs.SP_EL0 - BitVec.ofNat 64 32) + BitVec.ofNat 64 32 := FrameSlots.top _ _
  have loc0 : (initial s).sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩ = (s.regs.SP_EL0 - BitVec.ofNat 64 32) + BitVec.ofNat 64 0 := FrameSlots.move sp0 (by decide +kernel)
  have acc0 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) loc0
  have sp3 : (path0.after3 image (initial s)).sp = (s.regs.SP_EL0 - BitVec.ofNat 64 32) + BitVec.ofNat 64 0 := loc0
  have loc4 : baseOf (path0.after3 image (initial s)).g (path0.after3 image (initial s)).sp 31 + BitVec.ofInt 64 16 = (s.regs.SP_EL0 - BitVec.ofNat 64 32) + BitVec.ofNat 64 16 := FrameSlots.move sp3 (by decide +kernel)
  have acc4 := FrameSlots.grantAt grant 16 8 8 (by decide) (by decide) (by decide) loc4
  refine Rest.own (path0.body (img := image) l good det s _ (initial s) (wide acc0.1) (FrameSlots.aligned grant 2 (by decide) sp0) acc0.2 (wide acc4.1) acc4.2 (FrameSlots.aligned grant 0 (by decide) sp3)) ?_
  let a : StateSnap := path0.out image (initial s)
  have regsA : ∀ j (hj : j < 31), j ≠ 29 → j ≠ 2 → j ≠ 1 → j ≠ 19 → a.g[j] = s.regs.gpr[j] := by
    intro j hj n29 n2 n1 n19
    change ((((s.regs.gpr.setIfInBounds 2 _).setIfInBounds 1 _).setIfInBounds 29 _).setIfInBounds 19 _)[j] = _
    rw [Vector.getElem_setIfInBounds_ne _ (by omega), Vector.getElem_setIfInBounds_ne _ (by omega), Vector.getElem_setIfInBounds_ne _ (by omega), Vector.getElem_setIfInBounds_ne _ (by omega)]
  have a0 : a.g[0] = p := regsA 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have a1 : a.g[1] = 32#64 := by
    change ((((s.regs.gpr.setIfInBounds 2 _).setIfInBounds 1 _).setIfInBounds 29 _).setIfInBounds 19 _)[1] = _
    rw [Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_self]
    exact count32 _
  have a2 : a.g[2] = 0xffffffffffffffff#64 := by
    change ((((s.regs.gpr.setIfInBounds 2 _).setIfInBounds 1 _).setIfInBounds 29 _).setIfInBounds 19 _)[2] = _
    rw [Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_self]
    exact most _
  have a19 : a.g[19] = p := by
    change ((((s.regs.gpr.setIfInBounds 2 _).setIfInBounds 1 _).setIfInBounds 29 _).setIfInBounds 19 _)[19] = _
    rw [Vector.getElem_setIfInBounds_self]
    refine (Transfer.copyX _ 0 19 (by decide)).trans ?_
    change (((s.regs.gpr.setIfInBounds 2 _).setIfInBounds 1 _).setIfInBounds 29 _)[0] = _
    rw [Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_ne _ (by decide)]
  have spA : a.sp = s.regs.SP_EL0 - BitVec.ofNat 64 32 := Eq.trans (show _ = _ from loc0) (BitVec.add_zero _)
  have pair := FrameSlots.storePair (V := (initial s).V) (Versions.storeReg (initial s).g 29 (by decide)) (Versions.storeReg (initial s).g 30 (by decide)) loc0
  have keep19 : (path0.after3 image (initial s)).g[19] = s.regs.gpr[19] := by
    change (((s.regs.gpr.setIfInBounds 2 _).setIfInBounds 1 _).setIfInBounds 29 _)[19] = _
    rw [Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_ne _ (by decide)]
  have v3 : (path0.after3 image (initial s)).V = patch (initial s).V ((initial s).sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩) 16
      (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 29 (KitL1.onGpr (initial s).g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 30 (KitL1.onGpr (initial s).g))).extractLsb' (8 * j) 8) := rfl
  have v4 : a.V = patch (path0.after3 image (initial s)).V (baseOf (path0.after3 image (initial s)).g (path0.after3 image (initial s)).sp 31 + BitVec.ofInt 64 16) 8
      (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 19 (KitL1.onGpr (path0.after3 image (initial s)).g))).extractLsb' (8 * j) 8) := rfl
  have slot29 : Saved.Spill a.V ((s.regs.SP_EL0 - BitVec.ofNat 64 32) + BitVec.ofNat 64 0) 8 s.regs.gpr[29] := by
    rw [v4, v3]; exact FrameSlots.carry (size := 8) pair.1 (by decide) (by decide) loc4 _
  have slot30 : Saved.Spill a.V ((s.regs.SP_EL0 - BitVec.ofNat 64 32) + BitVec.ofNat 64 8) 8 s.regs.gpr[30] := by
    rw [v4, v3]; exact FrameSlots.carry (size := 8) pair.2 (by decide) (by decide) loc4 _
  have slot19 : Saved.Spill a.V ((s.regs.SP_EL0 - BitVec.ofNat 64 32) + BitVec.ofNat 64 16) 8 s.regs.gpr[19] := by
    rw [v4]; exact FrameSlots.storeWord ((Versions.storeReg (path0.after3 image (initial s)).g 19 (by decide)).trans keep19) loc4
  have mem : Versions.Effect (memory s) a.V (s.regs.SP_EL0 - BitVec.ofNat 64 32) 32 := by
    rw [v4, v3]; exact FrameSlots.effect (size := 8) (FrameSlots.effect (size := 16) (V := (initial s).V) (fun _ _ => rfl) (by decide) (by decide) loc0 _) (by decide) (by decide) loc4 _
  have far := Library.outside_frame (room := 256) mem
  -- bl __explicit_bzero_chk
  have at6 : site image 6 = 0 + BitVec.ofNat 64 0x10000848 := by decide +kernel
  have at7 : 0 + BitVec.ofNat 64 0x10000848 + 4#64 = site image 7 := by decide +kernel
  obtain ⟨there, _, assume1⟩ := assume1 (show (0 + BitVec.ofNat 64 0x1000b980 : BitVec 64) ≠ 0#64 by decide)
  have old1 := Library.Site.of (library := [0 + BitVec.ofNat 64 0x1000b980]) (target := 0 + BitVec.ofNat 64 0x1000b980) (i := 6) l good (by decide +kernel) there (List.mem_cons_self ..) stack spA (by decide) (by decide) (by decide)
  rw [show Layout.pc image.session_endPC Steps.session_end.listing 6 = 0 + BitVec.ofNat 64 0x10000848 from at6] at old1
  rw [at6]
  have args : ∀ v, PathCall.Entry E (0 + BitVec.ofNat 64 0x1000b980) (0 + BitVec.ofNat 64 0x10000848) s a v →
      arg 64 v 0 = p ∧ arg 64 v 1 = 32#64 ∧ arg 64 v 2 = 0xffffffffffffffff#64 := fun v ent =>
    ⟨(arg_64 v 0 (by decide)).trans ((ent.regs.regs 0 (by decide) (by decide)).trans a0), (arg_64 v 1 (by decide)).trans ((ent.regs.regs 1 (by decide) (by decide)).trans a1),
      (arg_64 v 2 (by decide)).trans ((ent.regs.regs 2 (by decide) (by decide)).trans a2)⟩
  have found : ∀ v, PathCall.Entry E (0 + BitVec.ofNat 64 0x1000b980) (0 + BitVec.ofNat 64 0x10000848) s a v →
      Library.C.explicitBzeroChkSays.Finds 0 own [] E v (input (List.replicate 32 0)) := fun v ent => by
    obtain ⟨x0, x1, x2⟩ := args v ent
    have g := writeAt ent (write.sub 0 32 (by decide))
    rw [BitVec.add_zero] at g
    exact finds x0 x1 x2 nn g
  have inside : ∀ {k n : Nat} {q : BitVec 64}, n ≤ 40 → Claim.bytes p n q → Claim.bytes p 40 q := fun h ⟨i, hi, e⟩ => ⟨i, by omega, e⟩
  refine Rest.call (k := 0) (c := contract own) (signs := false) (own := own) (distance := 0x1000b980) good det
    (fun v came due pay => (assume1 .call 0x10000848 (List.mem_singleton.mpr rfl) [] v came due pay nofun).1)
    ⟨⟨_, rfl, rfl, rfl, rfl, List.mem_singleton.mpr rfl⟩, old1.row, old1.resume, old1.stack, old1.below, old1.level⟩
    (fun v ent => ?_) ?_
  · obtain ⟨x0, x1, x2⟩ := args v ent
    have lower : below v 256 = below s 288 := by
      unfold below
      rw [ent.regs.sp, spA, BitVec.sub_sub]
      rfl
    refine ⟨⟨?_, nofun, _, found v ent, ?_, ?_⟩, trivial⟩
    · intro w mw
      cases List.mem_singleton.mp mw
      simp [RegBits.ok, Ranges.has]
    · intro i j _ hj lt
      have hj2 : j < 2 := hj
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
      refine .inr (.inl ?_)
      show Versions.Apart (below v 256) 256 (arg 64 v 0) (1 * 32)
      rw [lower, x0]
      exact fun i hi => Nat.le_trans (by decide) (apart i (by omega))
    · intro _ c mc q hit bad
      have whole := (starts q).mpr bad
      change c ∈ [(⟨true, below v 256, 256⟩ : Area), ⟨true, arg 64 v 0, 1 * 32⟩] at mc
      rw [lower, x0] at mc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mc
      rcases mc with rfl | rfl
      · obtain ⟨i, hi, e⟩ := hit
        exact away rfl _ stackArea q ⟨i, Nat.lt_of_lt_of_le hi (show (256 : Nat) ≤ 288 by decide), e⟩ whole
      · obtain ⟨i, hi, e⟩ := hit
        exact away rfl _ dataArea q ⟨i, Nat.lt_of_lt_of_le hi (show (1 * 32 : Nat) ≤ 40 by decide), e⟩ whole
  intro v1 d1 w1 ent1 gives1 same1 view1 behind1
  rw [at7]
  obtain ⟨x0, x1, x2⟩ := args v1 ent1
  have hits : ∀ q, (contract own).Changes v1 q → own.whole q ∨ Claim.bytes p 40 q := fun q ch =>
    (changed x0 x1 starts q ch).imp id fun ⟨i, hi, e⟩ => ⟨i, by omega, e⟩
  have outside : ∀ q, (contract own).Changes v1 q → ¬ IsaWitness.Release.Export.Entry.CallSafety.Claim.Library.Frame 32 s q := fun q ch onFrame => by
    have st : Library.Stack 288 s q := Library.frame_stack (F := 32) (room := 256) onFrame
    rcases hits q ch with h | h
    · exact away rfl _ stackArea q st h
    · exact clear q h st
  have back29 := behind1.slot spA small outside (by decide) slot29
  have back30 := behind1.slot spA small outside (by decide) slot30
  have back19 := behind1.slot spA small outside (by decide) slot19
  have key : ∀ k < 32, w1.V (p + BitVec.ofNat 64 k) = some 0#8 := by
    obtain ⟨out, eq, _, _, left⟩ := gives1.1.2 E _ (found v1 ent1)
    have words : StoreLoop.Words (memory d1) (arg 64 v1 0) 1 out.left.arrays.1 := left.2.1.1.2
    have e : out.left.arrays.1 = List.replicate 32 (0 : BitVec (1 * 8)) := eq.2
    rw [e, x0] at words
    intro k hk
    exact (view1 _ (Library.untagged_at (n := 40) low40 (by omega))).trans (wiped words k hk)
  -- str xzr, [x19, #32]; ldr x19, [sp, #16]; ldp x29, x30, [sp], #32; ret
  have w19 : w1.g[19] = p := (behind1.saved 19 (by decide) (by decide) (by decide)).trans a19
  have loc7 : baseOf w1.g w1.sp 19 + BitVec.ofInt 64 32 = p + BitVec.ofNat 64 32 := congrArg (· + BitVec.ofInt 64 32) w19
  have g7 : Access.WriteGrant E s (p + BitVec.ofNat 64 32) 8 := write.sub 32 8 (by decide)
  have span7 : SpanAt (InAreas (header.allAreas 0 s hid 288 m ++ header.errnoArea own)) (baseOf w1.g w1.sp 19 + BitVec.ofInt 64 32) 8 8 := by
    rw [loc7]
    refine ⟨g7.low, ?_, fun i hi => ⟨_, List.mem_append_left _ dataArea, 32 + i, by show 32 + i < 40; omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩⟩
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have spW : (path1.after7 image w1).sp = (s.regs.SP_EL0 - BitVec.ofNat 64 32) + BitVec.ofNat 64 0 := (behind1.sp.trans spA).trans (BitVec.add_zero _).symm
  have v7 : (path1.after7 image w1).V = patch w1.V (baseOf w1.g w1.sp 19 + BitVec.ofInt 64 32) 8
      (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 31 (KitL1.onGpr w1.g))).extractLsb' (8 * j) 8) := rfl
  have store7 : Versions.Effect w1.V (path1.after7 image w1).V (p + BitVec.ofNat 64 32) 8 := by
    rw [v7, loc7]; exact Versions.Effect.ofPatch _ _ _ _
  have off7 : ∀ q, ¬ Claim.bytes p 40 q → (path1.after7 image w1).V q = w1.V q := by
    intro q no
    refine store7 q (Nat.le_of_not_lt fun bad => no ⟨32 + (q - (p + BitVec.ofNat 64 32)).toNat, by omega, ?_⟩)
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← BitVec.add_assoc, BitVec.add_comm (p + _), BitVec.sub_add_cancel]
  have over : ∀ {k : Nat} {x : BitVec 64}, k + 8 ≤ 32 → Saved.Spill w1.V ((s.regs.SP_EL0 - BitVec.ofNat 64 32) + BitVec.ofNat 64 k) 8 x →
      Saved.Spill (path1.after7 image w1).V ((s.regs.SP_EL0 - BitVec.ofNat 64 32) + BitVec.ofNat 64 k) 8 x := by
    intro k x fit slot i hi
    refine (off7 _ fun h => clear _ h (Library.frame_stack (F := 32) (room := 256) ⟨k + i, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩)).trans (slot i hi)
  have loc8 : baseOf (path1.after7 image w1).g (path1.after7 image w1).sp 31 + BitVec.ofInt 64 16 = (s.regs.SP_EL0 - BitVec.ofNat 64 32) + BitVec.ofNat 64 16 := FrameSlots.move spW (by decide +kernel)
  have acc8 := FrameSlots.grantAt grant 16 8 8 (by decide) (by decide) (by decide) loc8
  have sp9 : (path1.after8 image w1 s.regs.gpr[19]).sp = (s.regs.SP_EL0 - BitVec.ofNat 64 32) + BitVec.ofNat 64 0 := spW
  have acc9 := FrameSlots.grantAt grant 0 16 8 (by decide) (by decide) (by decide) sp9
  refine Rest.own (path1.body (img := image) l good det s _ w1 s.regs.gpr[19] s.regs.gpr[29] s.regs.gpr[30] span7 (by rw [loc7]; exact g7.writeNormalOK)
    (wide acc8.1) (FrameSlots.readWord grant (by decide) loc8 (over (by decide) back19)) (FrameSlots.aligned grant 0 (by decide) spW)
    (wide acc9.1) (FrameSlots.aligned grant 0 (by decide) sp9) (FrameSlots.readPair grant (by decide) sp9 (over (by decide) back29) (over (by decide) back30))) ?_
  let z : StateSnap := path1.out image w1 s.regs.gpr[19] s.regs.gpr[29] s.regs.gpr[30]
  have val : z.g = ((w1.g.setIfInBounds 19 s.regs.gpr[19]).setIfInBounds 29 s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30] := by
    change ((w1.g.setIfInBounds 19 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth s.regs.gpr[19]))).setIfInBounds 29 _).setIfInBounds 30 _ = _
    congr 3
  have spEnd : z.sp = s.regs.SP_EL0 := (FrameSlots.move sp9 (by decide +kernel)).trans (FrameSlots.top _ _).symm
  refine Rest.finish good det (Layout.checkedRet l (i := 10) (by decide +kernel)) low link (by show z.g[30] = _; rw [val]; simp) fun t stop floats snap => ?_
  refine ⟨fun _ => follows_none rfl .., _, rfl, fun _ => ⟨stop, floats⟩, _, _, rfl, ⟨snap.1, snap.2.1, snap.2.2.1.trans spEnd, trivial, snap.2.2.2.2⟩, ?_, by simp [AllPoint], trivial, nofun, trivial, trivial, ?_, trivial, ⟨?_, trivial⟩, trivial, trivial, trivial, trivial⟩
  · intro j hj ge ne18
    have ge : (18 : Nat) ≤ j := ge
    have ge' : 19 ≤ j := by omega
    show z.g[j] = _
    rw [val]
    by_cases e30 : j = 30
    · subst e30; simp
    by_cases e29 : j = 29
    · subst e29; simp
    by_cases e19 : j = 19
    · subst e19; simp
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact (behind1.saved j hj ge' e30).trans (regsA j hj e29 (by omega) (by omega) e19)
  · intro q none notOwn
    have noS : ¬ Library.Stack 288 s q := fun h => none _ (List.mem_append_left _ stackArea) rfl h
    have noD : ¬ Claim.bytes p 40 q := fun h => none _ (List.mem_append_left _ dataArea) rfl h
    refine (off7 q noD).trans ((behind1.same q (fun ch => (hits q ch).elim notOwn noD) fun h => noS (Library.lent_in (F := 32) spA h)).trans (far q noS))
  · show (List.replicate 5 (0 : BitVec (8 * 8))).length = m.arrays.1.length ∧ StoreLoop.Words z.V (arg 64 s 0) 8 (List.replicate 5 0)
    refine ⟨five.symm, ?_⟩
    rw [ptr]
    refine all_zero fun k hk => ?_
    show (path1.after7 image w1).V _ = _
    by_cases small : k < 32
    · refine (store7 _ ?_).trans (key k small)
      have e := Versions.Apart.subranges (p := p) (n := 40) (q := p) (m := 40)
      rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    · rw [v7, loc7]
      have w := Versions.View.ofPatch w1.V (p + BitVec.ofNat 64 32) 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 31 (KitL1.onGpr w1.g))).extractLsb' (8 * j) 8) (by decide) (k - 32) (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 + (k - 32) = k by omega] at w
      refine w.trans (congrArg some ?_)
      rw [KitLoad.castWidth_same, (stored_zero _).2.2]
      simp
end OpenDoor.session_end
end
