/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.swap_at
import OpenDoor.swap_at.Paths
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Entry.CallSafety.LibraryRest
import CertiFFI.Card.Entry.CallSafety.TransferOps
import CertiFFI.Card.Entry.CallSafety.MemoryValues
/-! `int swap_at(int *p, unsigned long i, int v) { int old = p[i]; p[i] = v; return old; }`: the function is not told how many elements the array has. The caller chooses the length (`.given`), and `allowed` says that place i exists. -/
noncomputable section
namespace OpenDoor.swap_at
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
open Steps.swap_at

/-! ## The statement -/
/-- `.given`: a length that nobody tells the function. x1 is the place, w2 the new element. -/
abbrev header : Header :=
  { code := code, arrays := [⟨4, .reg 0, .given, .update⟩], inputs := [⟨1, 0, 64, []⟩, ⟨2, 0, 32, []⟩], free18 := true, kept := 18, answer := .bits 0 0 32 }
/-- Place i exists. Nothing else is asked: every length is covered for which it does. -/
def allowed (x : header.Seen) (m : header.Held) : Prop := (x.x 1).toNat < m.arrays.1.length
/-- The old element comes back; the new one stands in its place; all others are as before. -/
def value (x : header.Seen) (m : header.Held) : End header :=
  .returns ⟨m.arrays.1.getD (x.x 1).toNat 0, (), ⟨(), (m.arrays.1.set (x.x 1).toNat ((x.x 2).setWidth 32), ()), (), (), (), ()⟩, []⟩
theorem sound : header.sound 0 = true := by decide +kernel

/-! ## The proof -/
abbrev row : ArrayArg := ⟨4, .reg 0, .given, .update⟩
variable {base : BitVec 64} {s : State} {d : BitVec 32}

theorem regs0 (t : StateSnap) : (path0.after0 (image base) t).g = t.g.setIfInBounds 3 t.g[0] :=
  congrArg (fun x => t.g.setIfInBounds 3 x) (Transfer.copyX t.g 0 3 (by decide))
theorem regs1 (t : StateSnap) : (path0.after1 (image base) t d).g = (t.g.setIfInBounds 3 t.g[0]).setIfInBounds 0 (d.setWidth 64) := by
  show (path0.after0 (image base) t).g.setIfInBounds 0 _ = _
  rw [regs0]
  congr 1

theorem place0 : baseOf (path0.after0 (image base) (initial s)).g (path0.after0 (image base) (initial s)).sp 0 + regOffsetG 1 3 2 (path0.after0 (image base) (initial s)).g =
    itemAt s row s.regs.gpr[1].toNat := by
  have x1 : (path0.after0 (image base) (initial s)).g[1] = s.regs.gpr[1] := by rw [regs0]; simp [initial]
  have x0 : baseOf (path0.after0 (image base) (initial s)).g (path0.after0 (image base) (initial s)).sp 0 = itemAt s row 0 := by
    rw [← itemAt_zero]
    show (path0.after0 (image base) (initial s)).g[0] = arg 64 s 0
    rw [regs0, arg_64 s 0 (by decide)]; simp [initial]
  rw [x0, show regOffsetG 1 3 2 _ = _ from index_offset (rm := 1) (k := 2) (by decide) (by decide) rfl x1, itemAt_shift64 s row 0 _ 2 rfl, Nat.zero_add]
theorem place1 : baseOf (path0.after1 (image base) (initial s) d).g (path0.after1 (image base) (initial s) d).sp 3 + regOffsetG 1 3 2 (path0.after1 (image base) (initial s) d).g =
    itemAt s row s.regs.gpr[1].toNat := by
  have x1 : (path0.after1 (image base) (initial s) d).g[1] = s.regs.gpr[1] := by rw [regs1]; simp [initial]
  have x3 : baseOf (path0.after1 (image base) (initial s) d).g (path0.after1 (image base) (initial s) d).sp 3 = itemAt s row 0 := by
    rw [← itemAt_zero]
    show (path0.after1 (image base) (initial s) d).g[3] = arg 64 s 0
    rw [regs1, arg_64 s 0 (by decide)]; simp [initial]
  rw [x3, show regOffsetG 1 3 2 _ = _ from index_offset (rm := 1) (k := 2) (by decide) (by decide) rfl x1, itemAt_shift64 s row 0 _ 2 rfl, Nat.zero_add]
theorem stored : Sail.BitVec.castWidth (m := 4 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 32 2 (KitL1.onGpr (path0.after1 (image base) (initial s) d).g)) = s.regs.gpr[2].setWidth 32 := by
  have x2 : (path0.after1 (image base) (initial s) d).g[2] = s.regs.gpr[2] := by rw [regs1]; simp [initial]
  rw [KitLoad.castWidth_same]
  refine (read_w (path0.after1 (image base) (initial s) d).g 2 (by decide) x2).trans (low32 _)

theorem works : ∀ _ : Unit, Load.All .anywhere fun base => WorksJoint header () base allowed (fun _ _ => 0) none (exactly value) := by
  intro _ base page low54
  refine ⟨nofun, ?_⟩
  intro plan E s l good det start own hid m hs prem
  have l : Loaded (image base) plan E := l
  obtain ⟨_, _, _, ⟨_, _, _, _, _, _, rows, _⟩, may, _, apart, _⟩ := prem
  have given : ArrayGiven row E s m.arrays.1 := rows.1
  have at1 : (header.seen s).x 1 = s.regs.gpr[1] := arg_64 s 1 (by decide)
  have at2 : (header.seen s).x 2 = s.regs.gpr[2] := arg_64 s 2 (by decide)
  have hi : s.regs.gpr[1].toNat < m.arrays.1.length := by rw [← at1]; exact may
  have small : ∀ a ∈ header.allAreas base s hid 0 m, a.size = 0 ∨ a.start.toNat + a.size ≤ 2^55 := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact .inl rfl
    · obtain rfl := List.mem_singleton.mp ha
      exact .inr given.low
  have now : Now s (header.allAreas base s hid 0 m) [stackObj s 0, arrayObj s row m.arrays.1.length m.arrays.1] (memory s) :=
    ⟨rfl, apart, small, by
      intro o ho
      rcases List.mem_cons.mp ho with rfl | ho
      · trivial
      · obtain rfl := List.mem_singleton.mp ho
        exact ArrayHolds.start given (.inr rfl), fun _ _ => rfl⟩
  let i := s.regs.gpr[1].toNat
  let d : BitVec 32 := m.arrays.1[i]
  obtain ⟨span1, read1⟩ := now.loadItem given (.inr rfl) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (place0 (base := base)) hi
  obtain ⟨span2, write2, after⟩ := now.storeItem given rfl (k := 1) rfl (place1 (base := base) (d := d)) hi (stored (base := base) (d := d)) (by decide)
  have wide : ∀ {p : BitVec 64} {n a : Nat}, SpanAt (InAreas (header.allAreas base s hid 0 m)) p n a → SpanAt (InAreas (header.allAreas base s hid 0 m ++ header.errnoArea own)) p n a :=
    fun h => ⟨h.low, h.aligned, fun j hj => by obtain ⟨x, hx, b⟩ := h.covers j hj; exact ⟨x, List.mem_append_left _ hx, b⟩⟩
  have regs : (path0.out (image base) (initial s) d).g = (s.regs.gpr.setIfInBounds 3 s.regs.gpr[0]).setIfInBounds 0 (d.setWidth 64) := regs1 (base := base) (initial s)
  have kept : ∀ j (hj : j < 31), 18 ≤ j → (path0.out (image base) (initial s) d).g[j] = s.regs.gpr[j] := by
    intro j hj ge
    rw [regs]
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  obtain ⟨u, moved, cur, snap, log⟩ := path0.body l good det s _ (initial s) d (wide span1) read1 (wide span2) write2 s start (startSnap s)
  refine ofRun l good det (i := 3) moved cur (by decide +kernel) snap log kept fun t snap => ?_
  refine ⟨nofun, _, rfl, nofun, _, _, rfl, snap, fun j hj ge _ => kept j hj ge, by simp [AllPoint], ?_, nofun, trivial, trivial, ?_, trivial, ?_, trivial, trivial, trivial, trivial⟩
  · show reg 32 (path0.out (image base) (initial s) d).g 0 = m.arrays.1.getD ((header.seen s).x 1).toNat 0
    rw [regs, at1, reg_low _ 0 (by decide) (by decide)]
    simp [d, i, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact (low32 _).trans (narrow32 _)
  · exact fun q far => after.rest q fun a ha w => far a (List.mem_append_left _ ha) w
  · have h : ArrayHolds s row _ m.arrays.1.length _ := after.holds _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have at1 : (header.seen s (header.replies own [])).x 1 = s.regs.gpr[1] := at1
    have at2 : (header.seen s (header.replies own [])).x 2 = s.regs.gpr[2] := at2
    show (_ = _ ∧ _) ∧ True
    rw [at1, at2]
    exact ⟨⟨h.length, h.words⟩, trivial⟩
end OpenDoor.swap_at
