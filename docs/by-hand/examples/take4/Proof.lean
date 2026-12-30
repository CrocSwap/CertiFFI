/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.take4
import OpenDoor.take4.Paths
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Entry.CallSafety.LibraryRest
import CertiFFI.Card.Entry.CallSafety.TransferOps
import CertiFFI.Card.Entry.CallSafety.JointBranch
import CertiFFI.Card.Entry.CallSafety.MemoryValues
import CertiFFI.Card.Entry.CallSafety.ArrayNumbers
/-! `unsigned take4(const unsigned char *p, unsigned long i, unsigned char *marks)`: the number in the four bytes from p + i on; marks[2], [3], [5] and [6]
become 0. p + i and marks may be any addresses: the load is named in `unalignedLoads`, the two stores in `unalignedStores`. -/
noncomputable section
namespace OpenDoor.take4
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
open Steps.take4

/-! ## The statement -/
/-- Eight bytes at x2, each a field of its own. They need no alignment. -/
abbrev marks : Block := ⟨.reg 2, 8, 1, [⟨0, 1, 8, []⟩], .update, false, false⟩
/-- The bytes at x0. The function is not told how many there are. -/
abbrev row : ArrayArg := ⟨1, .reg 0, .given, .read⟩
/-- `unalignedLoads`: instruction 0 of the function itself, `ldr w3, [x0, x1]`. `unalignedStores`: instructions 1 and 2, `strh wzr, [x2, #2]` and `sturh wzr, [x2, #5]`. -/
abbrev header : Header :=
  { code := code, blocks := [marks], arrays := [row], inputs := [⟨1, 0, 64, []⟩], free18 := true, kept := 18, answer := .bits 0 0 32, unalignedLoads := [(0, 0)], unalignedStores := [(0, 1), (0, 2)] }
/-- The four bytes are there. Nothing else is asked: every length is covered for which they are. -/
def allowed (x : header.Seen) (m : header.Held) : Prop := (x.x 1).toNat + 4 ≤ m.arrays.1.length
/-- Fields `i` and `i + 1` become 0. -/
def clear (i : Nat) (x : Contents marks.parts) : Contents marks.parts := (Vector.ofFn fun k => if k.val = i ∨ k.val = i + 1 then 0 else x.1[k], ())
/-- The number in the four bytes from place x1 on, lowest byte first; fields 2, 3, 5 and 6 are 0, and all others are as before. -/
def value (x : header.Seen) (m : header.Held) : End header :=
  .returns ⟨numberFrom m.arrays.1 (x.x 1).toNat 4, (), ⟨(clear 5 (clear 2 m.blocks.1), ()), ((), ()), (), (), (), ()⟩, []⟩
theorem sound : header.sound 0 = true := by decide +kernel
/-- The header names the load and the stores, and no other instruction states less than its full alignment. -/
theorem named : alignedBoth header.unalignedLoads header.unalignedStores header.coded header.arrays (code 0) [] = true := by decide +kernel

/-! ## The proof -/
variable {base : BitVec 64} {s : State} {d : BitVec 32}
theorem word (d : BitVec 32) : IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth d) = d.setWidth 64 := Transfer.loadW d (by decide)
theorem place0 : baseOf (initial s).g (initial s).sp 0 + regOffsetG 1 3 0 (initial s).g = row.place.address s + BitVec.ofNat 64 s.regs.gpr[1].toNat := by
  rw [show regOffsetG 1 3 0 (initial s).g = _ from index_offset (rm := 1) (k := 0) (v := s.regs.gpr[1]) (by decide) (by decide) rfl rfl, BitVec.shiftLeft_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  show s.regs.gpr[0] + _ = arg 64 s 0 + _
  rw [arg_64 s 0 (by decide)]
theorem regs0 : (path0.after0 (image base) (initial s) d).g = s.regs.gpr.setIfInBounds 3 (d.setWidth 64) := congrArg (fun x => s.regs.gpr.setIfInBounds 3 x) (word d)
theorem place1 : baseOf (path0.after0 (image base) (initial s) d).g (path0.after0 (image base) (initial s) d).sp 2 + BitVec.ofInt 64 2 = marks.base s + BitVec.ofNat 64 2 := by
  show (path0.after0 (image base) (initial s) d).g[2] + _ = arg 64 s 2 + _
  rw [regs0, arg_64 s 2 (by decide), Vector.getElem_setIfInBounds_ne (by decide) (by decide)]; rfl
theorem place2 : baseOf (path0.after1 (image base) (initial s) d).g (path0.after1 (image base) (initial s) d).sp 2 + BitVec.ofInt 64 5 = marks.base s + BitVec.ofNat 64 5 := by
  show (path0.after0 (image base) (initial s) d).g[2] + _ = arg 64 s 2 + _
  rw [regs0, arg_64 s 2 (by decide), Vector.getElem_setIfInBounds_ne (by decide) (by decide)]; rfl
theorem zero (g : Vector (BitVec 64) 31) : Sail.BitVec.castWidth (m := 2 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 16 31 (KitL1.onGpr g)) = (0 : BitVec (2 * 8)) := by
  rw [KitLoad.castWidth_same]; rfl
theorem cleared (i : Nat) (x : Contents marks.parts) : Updated i 2 (0 : BitVec (2 * 8)) marks.parts x (clear i x) := by
  refine ⟨fun k hk => ?_, trivial⟩
  have hk : k < 8 := hk
  by_cases h : k = i ∨ k = i + 1
  · refine .inr (.inl ⟨by simp only; omega, by simp only; omega, ?_⟩)
    simp [clear, h]
  · refine .inl ⟨by simp only; omega, ?_⟩
    simp [clear, h]
theorem answer : (path0.out (image base) (initial s) d).g[0] = d.setWidth 64 := by
  have x3 : (path0.after0 (image base) (initial s) d).g[3] = d.setWidth 64 := by rw [regs0]; simp
  show ((path0.after0 (image base) (initial s) d).g.setIfInBounds 0 _)[0] = _
  rw [Vector.getElem_setIfInBounds_self]
  refine (Joint.copyW (path0.after0 (image base) (initial s) d).g 3 0 (by decide)).trans ?_
  show BitVec.setWidth 64 (BitVec.setWidth 32 (path0.after0 (image base) (initial s) d).g[3]) = _
  rw [x3, narrow32]
theorem works : ∀ _ : Unit, Load.All .anywhere fun base => WorksJoint header () base allowed (fun _ _ => 0) none (exactly value) := by
  intro _ base page low54
  refine ⟨nofun, ?_⟩
  intro plan E s l good det start own hid m hs prem
  have l : Loaded (image base) plan E := l
  obtain ⟨_, _, _, ⟨_, _, _, _, _, blocks, rows, _⟩, may, _, apart, _⟩ := prem
  have given : BlockGiven marks E s m.blocks.1 := blocks.1
  have bytes : ArrayGiven row E s m.arrays.1 := rows.1
  have at1 : (header.seen s).x 1 = s.regs.gpr[1] := arg_64 s 1 (by decide)
  have hi : s.regs.gpr[1].toNat + 4 ≤ m.arrays.1.length := by rw [← at1]; exact may
  have inside : Inside marks.size marks.parts := by decide
  have small : ∀ a ∈ header.allAreas base s hid 0 m, a.size = 0 ∨ a.start.toNat + a.size ≤ 2^55 := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact .inl rfl
    rcases List.mem_cons.mp ha with rfl | ha
    · exact .inr given.low
    · obtain rfl := List.mem_singleton.mp ha
      exact .inr bytes.low
  have now : Now s (header.allAreas base s hid 0 m) [stackObj s 0, blockObj s marks inside m.blocks.1, arrayObj s row m.arrays.1.length m.arrays.1] (memory s) :=
    ⟨rfl, apart, small, by
      intro o ho
      rcases List.mem_cons.mp ho with rfl | ho
      · trivial
      rcases List.mem_cons.mp ho with rfl | ho
      · exact BlockHolds.start given (.inr rfl)
      · obtain rfl := List.mem_singleton.mp ho
        exact ArrayHolds.start bytes (.inl rfl), fun _ _ => rfl⟩
  let d := numberFrom m.arrays.1 s.regs.gpr[1].toNat 4
  have there : (⟨false, row.place.address s, 1 * m.arrays.1.length⟩ : Area) ∈ header.allAreas base s hid 0 m := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have span0 := bytes.spanFrom there hi
  have read0 := bytes.loadFrom (.inl rfl) hi
  obtain ⟨span1, write1, after1⟩ := now.storeField given rfl (i := 1) rfl (al := 1) (off := 2) (n := 2) (y' := clear 2 m.blocks.1) (place1 (base := base) (d := d)) (zero _) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (cleared 2 _)
  obtain ⟨span2, write2, after2⟩ := after1.storeField given rfl (i := 1) rfl (al := 1) (off := 5) (n := 2) (y' := clear 5 (clear 2 m.blocks.1)) (place2 (base := base) (d := d)) (zero _) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (cleared 5 _)
  have wide : ∀ {p : BitVec 64} {n a : Nat}, SpanAt (InAreas (header.allAreas base s hid 0 m)) p n a → SpanAt (InAreas (header.allAreas base s hid 0 m ++ header.errnoArea own)) p n a :=
    fun h => ⟨h.low, h.aligned, fun j hj => by obtain ⟨x, hx, b⟩ := h.covers j hj; exact ⟨x, List.mem_append_left _ hx, b⟩⟩
  have kept : ∀ j (hj : j < 31), 18 ≤ j → (path0.out (image base) (initial s) d).g[j] = s.regs.gpr[j] := by
    intro j hj ge
    show ((s.regs.gpr.setIfInBounds 3 _).setIfInBounds 0 _)[j] = _
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  obtain ⟨u, moved, cur, snap, log⟩ := path0.body l good det s _ (initial s) d (by rw [place0]; exact wide span0) (by rw [place0]; exact read0) (wide span1) write1 (wide span2) write2 s start (startSnap s)
  refine ofRun l good det (i := 4) moved cur (by decide +kernel) snap log kept fun t snap => ?_
  refine ⟨nofun, _, rfl, nofun, _, _, rfl, snap, fun j hj ge _ => kept j hj ge, by simp [AllPoint], ?_, nofun, trivial, trivial, ?_, ?_, ?_, trivial, trivial, trivial, trivial⟩
  · show reg 32 (path0.out (image base) (initial s) d).g 0 = numberFrom m.arrays.1 ((header.seen s).x 1).toNat 4
    rw [at1, reg_low _ 0 (by decide) (by decide), answer]
    exact (low32 _).trans (narrow32 _)
  · exact fun q far => after2.rest q fun a ha w => far a (List.mem_append_left _ ha) w
  · have h : BlockHolds s marks _ (clear 5 (clear 2 m.blocks.1)) := after2.holds _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact ⟨h.written (valid_free _ (by decide) _), trivial⟩
  · exact ⟨trivial, trivial⟩
end OpenDoor.take4
