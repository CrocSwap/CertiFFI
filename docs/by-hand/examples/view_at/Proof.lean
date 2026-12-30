/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.view_at
import OpenDoor.view_at.Paths
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Entry.CallSafety.LibraryRest
import CertiFFI.Card.Entry.CallSafety.TransferOps
import CertiFFI.Card.Entry.CallSafety.JointBranch
import CertiFFI.Card.Entry.CallSafety.MemoryValues
/-! `int view_at(const struct view *v, unsigned long i)`: byte i of the view, or -1. The bytes of the view begin at `base + begin`; both stand in the struct.
Nothing is said or asked of the memory between `base` and the first byte of the view. -/
noncomputable section
namespace OpenDoor.view_at
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open CertiFFI.Card.Interrupt (SpanAt)
open IsaWitness.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open Steps.view_at

/-! ## The statement -/
/-- The struct at x0: base, 8 bytes at 0; begin, 4 bytes at 8; size, 4 bytes at 12. Only read. -/
abbrev view : Block := ⟨.reg 0, 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 4, 1, []⟩, ⟨12, 4, 1, []⟩], .read, false, false⟩
/-- The bytes of the view: `.plus p q offset size` begins at the address `p`, here the one in `base`, plus the number of `size` = 4 bytes that stands
`offset` = 8 bytes behind `q` = x0, here `begin`. There are as many as `size` says, the 4 bytes at 12. Only read. -/
abbrev row : ArrayArg := ⟨1, .plus (.stored (.reg 0) 0) (.reg 0) 8 4, .stored (.reg 0) 12 4, .read⟩
abbrev header : Header := { code := code, blocks := [view], arrays := [row], inputs := [⟨1, 0, 64, []⟩], free18 := true, kept := 18, answer := .bits 0 0 32 }
/-- `base` is NULL at most if the view is empty. -/
def allowed (_ : header.Seen) (m : header.Held) : Prop := m.blocks.1.1[0] ≠ 0 ∨ m.arrays.1 = []
/-- Byte i, or -1 if there is none. -/
def value (x : header.Seen) (m : header.Held) : End header :=
  .returns ⟨if (x.x 1).toNat < m.arrays.1.length then (m.arrays.1.getD (x.x 1).toNat 0).setWidth 32 else BitVec.ofInt 32 (-1), (), ⟨((), ()), ((), ()), (), (), (), ()⟩, []⟩
theorem sound : header.sound 0 = true := by decide +kernel

/-! ## The proof -/
variable {base : BitVec 64} {s : State} {b : BitVec 64} {o n : BitVec 32} {d : BitVec 8}
theorem word (d : BitVec 32) : IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth d) = d.setWidth 64 := Transfer.loadW d (by decide)
theorem byte (d : BitVec 8) : IsaWitness.Forms.Impl.LdstKit.loadVal 8 32 false (Sail.BitVec.castWidth d) = d.setWidth 64 := Transfer.loadW d (by decide)
theorem cmp (g : Vector (BitVec 64) 31) : condHolds 9 (AddSubShift.result true true (⟨1, 0, 1, 0, 2, 31⟩ : AddSubShift.Fields) (KitL1.onGpr g)).2 = decide (g[2] ≤ g[1]) := by
  change condHolds 9#4 (FlagValue.arithmetic true (KitL1.rd64G 2 g) (KitL1.rd64G 1 g <<< (0 : Nat))) = _
  rw [BitVec.shiftLeft_zero, WordResult.read64 g 2 (by decide), WordResult.read64 g 1 (by decide), CompareValue.sub_ls (.inr rfl)]
  rfl
theorem regs0 : (path1.after0 (image base) (initial s) n).g = s.regs.gpr.setIfInBounds 2 (n.setWidth 64) := congrArg (fun x => s.regs.gpr.setIfInBounds 2 x) (word n)
theorem regs2 : (path1.after2 (image base) (initial s) n).g = s.regs.gpr.setIfInBounds 2 (n.setWidth 64) := by
  show (path1.after0 (image base) (initial s) n).g.setIfInBounds 31 _ = _
  rw [set31, regs0]
theorem regs4 : (path1.after4 (image base) (initial s) n b o).g = ((s.regs.gpr.setIfInBounds 2 (n.setWidth 64)).setIfInBounds 2 b).setIfInBounds 3 (o.setWidth 64) := by
  show ((path1.after2 (image base) (initial s) n).g.setIfInBounds 2 _).setIfInBounds 3 _ = _
  rw [regs2, Transfer.loadX, word]
theorem regs5 : (path1.after5 (image base) (initial s) n b o).g = (path1.after4 (image base) (initial s) n b o).g.setIfInBounds 0 (b + s.regs.gpr[1]) := by
  show (path1.after4 (image base) (initial s) n b o).g.setIfInBounds 0 (AddSubShift.result false false ⟨1, 0, 1, 0, 2, 0⟩ (KitL1.onGpr (path1.after4 (image base) (initial s) n b o).g)).1 = _
  rw [Scalar.addLslX _ 1 2 0 0 (by decide) (by decide), regs4]
  simp
theorem flags : condHolds 9 (AddSubShift.result true true (⟨1, 0, 1, 0, 2, 31⟩ : AddSubShift.Fields) (KitL1.onGpr (path1.after0 (image base) (initial s) n).g)).2 = decide (n.toNat ≤ s.regs.gpr[1].toNat) := by
  rw [cmp, regs0]
  have small := n.isLt
  simp [BitVec.le_def]
  omega
theorem minus (g : Vector (BitVec 64) 31) : KitL1.moveWideG .MoveWideOp_N (⟨0, 0, 0, 0⟩ : MoveWide.Fields) g = 0xffffffff#64 := by
  change KitL1.moveWideG .MoveWideOp_N (⟨0, 0, 0, 0⟩ : MoveWide.Fields) (Vector.replicate 31 0) = 0xffffffff#64
  decide +kernel
theorem answer : (path1.out (image base) (initial s) n b o d).g[0] = d.setWidth 64 := by
  show ((path1.after5 (image base) (initial s) n b o).g.setIfInBounds 0 _)[0] = _
  rw [Vector.getElem_setIfInBounds_self, byte]
theorem works : ∀ _ : Unit, Load.All .anywhere fun base => WorksJoint header () base allowed (fun _ _ => 0) none (exactly value) := by
  intro _ base page low54
  refine ⟨nofun, ?_⟩
  intro plan E s l good det start own hid m hs prem
  have l : Loaded (image base) plan E := l
  obtain ⟨_, _, _, ⟨_, _, _, _, _, blocks, rows, _⟩, may, _, apart, _⟩ := prem
  have given : BlockGiven view E s m.blocks.1 := blocks.1
  have bytes : ArrayGiven row E s m.arrays.1 := rows.1
  have at1 : (header.seen s).x 1 = s.regs.gpr[1] := arg_64 s 1 (by decide)
  let b : BitVec 64 := m.blocks.1.1[0]
  let o : BitVec 32 := m.blocks.1.2.1[0]
  let n : BitVec 32 := m.blocks.1.2.2.1[0]
  have fb : Versions.wordView (memory s) (view.base s + BitVec.ofNat 64 0) 8 b := (given.holds (.inl rfl)).1 0 (by decide)
  have fo : Versions.wordView (memory s) (view.base s + BitVec.ofNat 64 8) 4 o := (given.holds (.inl rfl)).2.1 0 (by decide)
  have fn : Versions.wordView (memory s) (view.base s + BitVec.ofNat 64 12) 4 n := (given.holds (.inl rfl)).2.2.1 0 (by decide)
  have count : n.toNat = m.arrays.1.length := bytes.count_field given fn
  have x0 : view.base s = s.regs.gpr[0] := arg_64 s 0 (by decide)
  have area0 : (⟨false, view.base s, 16⟩ : Area) ∈ header.allAreas base s hid 0 m := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have area1 : (⟨false, row.place.address s, 1 * m.arrays.1.length⟩ : Area) ∈ header.allAreas base s hid 0 m := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have wide : ∀ {p : BitVec 64} {n a : Nat}, SpanAt (InAreas (header.allAreas base s hid 0 m)) p n a → SpanAt (InAreas (header.allAreas base s hid 0 m ++ header.errnoArea own)) p n a :=
    fun h => ⟨h.low, h.aligned, fun j hj => by obtain ⟨x, hx, b⟩ := h.covers j hj; exact ⟨x, List.mem_append_left _ hx, b⟩⟩
  have at0 : baseOf (initial s).g (initial s).sp 0 + BitVec.ofInt 64 12 = view.base s + BitVec.ofNat 64 12 := by rw [x0]; rfl
  have span0 : SpanAt (InAreas (header.allAreas base s hid 0 m ++ header.errnoArea own)) (baseOf (initial s).g (initial s).sp 0 + BitVec.ofInt 64 12) 4 4 := by
    rw [at0]; exact wide (given.span area0 (by decide) (by decide) (by decide))
  have load0 : ReadOK s (memory s) (baseOf (initial s).g (initial s).sp 0 + BitVec.ofInt 64 12) 4 n := by rw [at0]; exact given.loadNow (.inl rfl) (by decide) fn
  by_cases inside : s.regs.gpr[1].toNat < m.arrays.1.length
  · -- There is a byte i.
    have there : b ≠ 0 := may.resolve_right fun none => by rw [none] at inside; exact absurd inside (Nat.not_lt_zero _)
    have begins : row.place.address s = b + BitVec.ofNat 64 o.toNat := Place.moved_address (given.pointer fb) there given.some fo bytes.low
    have keeps0 : ∀ {t : Vector (BitVec 64) 31}, t = s.regs.gpr.setIfInBounds 2 (n.setWidth 64) → t[0] = s.regs.gpr[0] := fun e => by rw [e]; simp
    have at3 : baseOf (path1.after2 (image base) (initial s) n).g (path1.after2 (image base) (initial s) n).sp 0 + BitVec.ofInt 64 0 = view.base s + BitVec.ofNat 64 0 := by
      rw [x0]; show (path1.after2 (image base) (initial s) n).g[0] + _ = _; rw [regs2]; simp
    have at4 : baseOf (path1.after3 (image base) (initial s) n b).g (path1.after3 (image base) (initial s) n b).sp 0 + BitVec.ofInt 64 8 = view.base s + BitVec.ofNat 64 8 := by
      rw [x0]; show ((path1.after2 (image base) (initial s) n).g.setIfInBounds 2 _)[0] + _ = _; rw [regs2]; simp
    have at6 : baseOf (path1.after5 (image base) (initial s) n b o).g (path1.after5 (image base) (initial s) n b o).sp 0 + KitL1.rd64G 3 (path1.after5 (image base) (initial s) n b o).g =
        row.place.address s + BitVec.ofNat 64 (1 * s.regs.gpr[1].toNat) := by
      rw [begins, WordResult.read64 _ 3 (by decide)]
      show (path1.after5 (image base) (initial s) n b o).g[0] + (path1.after5 (image base) (initial s) n b o).g[3] = _
      rw [regs5, regs4]
      simp [BitVec.add_assoc, BitVec.add_comm, BitVec.ofNat_toNat]
    let d : BitVec 8 := m.arrays.1.getD s.regs.gpr[1].toNat 0
    have fd : Versions.wordView (memory s) (row.place.address s + BitVec.ofNat 64 (1 * s.regs.gpr[1].toNat)) 1 d := (bytes.read (.inl rfl)).2 _ inside
    have span6 := bytes.span area1 inside
    have load6 := bytes.loadNow (.inl rfl) inside fd
    have goes : ∃ fl, (path1.after1 (image base) (initial s) n).fl = some fl ∧ condHolds 9 fl = false :=
      ⟨_, rfl, (flags (base := base)).trans (decide_eq_false (by rw [count]; omega))⟩
    have kept : ∀ j (hj : j < 31), 18 ≤ j → (path1.out (image base) (initial s) n b o d).g[j] = s.regs.gpr[j] := by
      intro j hj ge
      show ((path1.after5 (image base) (initial s) n b o).g.setIfInBounds 0 _)[j] = _
      rw [regs5, regs4]
      simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    obtain ⟨u, moved, cur, snap, log⟩ := path1.body l good det s _ (initial s) n b o d span0 load0 goes
      (by rw [at3]; exact wide (given.span area0 (by decide) (by decide) (by decide))) (by rw [at3]; exact given.loadNow (.inl rfl) (by decide) fb)
      (by rw [at4]; exact wide (given.span area0 (by decide) (by decide) (by decide))) (by rw [at4]; exact given.loadNow (.inl rfl) (by decide) fo)
      (by rw [at6]; exact wide span6) (by rw [at6]; exact load6) s start (startSnap s)
    refine ofRun l good det (i := 7) moved cur (by decide +kernel) snap log kept fun t snap => ?_
    refine ⟨nofun, _, rfl, nofun, _, _, rfl, ⟨snap.1, snap.2.1, snap.2.2.1, trivial, snap.2.2.2.2⟩, fun j hj ge _ => kept j hj ge, by simp [AllPoint], ?_, nofun, trivial, trivial, OthersUnchanged.start s _, ⟨.inl rfl, trivial⟩, ⟨trivial, trivial⟩, trivial, trivial, trivial, trivial⟩
    show reg 32 (path1.out (image base) (initial s) n b o d).g 0 = if ((header.seen s).x 1).toNat < _ then _ else _
    rw [at1, ite_eq_left inside, reg_low _ 0 (by decide) (by decide), answer]
    exact (low32 _).trans (BitVec.setWidth_setWidth_of_le d (by decide))
  · -- There is none.
    have goes : ∃ fl, (path0.after1 (image base) (initial s) n).fl = some fl ∧ condHolds 9 fl = true :=
      ⟨_, rfl, (flags (base := base)).trans (decide_eq_true (by rw [count]; omega))⟩
    have regs : (path0.out (image base) (initial s) n).g = (s.regs.gpr.setIfInBounds 2 (n.setWidth 64)).setIfInBounds 0 0xffffffff#64 := by
      show ((path1.after2 (image base) (initial s) n).g).setIfInBounds 0 _ = _
      rw [regs2, minus]
    have kept : ∀ j (hj : j < 31), 18 ≤ j → (path0.out (image base) (initial s) n).g[j] = s.regs.gpr[j] := by
      intro j hj ge
      rw [regs]
      simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    obtain ⟨u, moved, cur, snap, log⟩ := path0.body l good det s _ (initial s) n span0 load0 goes s start (startSnap s)
    refine ofRun l good det (i := 9) moved cur (by decide +kernel) snap log kept fun t snap => ?_
    refine ⟨nofun, _, rfl, nofun, _, _, rfl, ⟨snap.1, snap.2.1, snap.2.2.1, trivial, snap.2.2.2.2⟩, fun j hj ge _ => kept j hj ge, by simp [AllPoint], ?_, nofun, trivial, trivial, OthersUnchanged.start s _, ⟨.inl rfl, trivial⟩, ⟨trivial, trivial⟩, trivial, trivial, trivial, trivial⟩
    show reg 32 (path0.out (image base) (initial s) n).g 0 = if ((header.seen s).x 1).toNat < _ then _ else _
    rw [at1, ite_eq_right inside, reg_low _ 0 (by decide) (by decide), regs]
    simp
end OpenDoor.view_at
