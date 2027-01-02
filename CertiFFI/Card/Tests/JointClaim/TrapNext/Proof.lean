/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.TrapNext.Code
import CertiFFI.Card.Tests.JointClaim.TrapNext.Paths
import CertiFFI.Card.Entry.CallSafety.JointClaimExits
import CertiFFI.Card.Entry.CallSafety.JointClaimTrap
import CertiFFI.Card.Entry.CallSafety.MemoryValues
import CertiFFI.Card.Entry.CallSafety.FlagValue
/-! `int next(int *n) { if (*n == INT_MAX) __builtin_trap(); return ++*n; }`, see next.c.
It returns the number plus one and stores it, or it arrives at the BRK at instruction 8, exactly if the number is 2^31 - 1. At the BRK the number is unchanged. -/

noncomputable section
namespace CertiFFI.Card.Tests.TrapNext
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Interrupt (SpanAt)
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open Steps.next
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 400000

/-! ## The statement -/
/-- x0: one number of 4 bytes, which the function reads and writes. -/
abbrev number : Memory.Block := ⟨.reg 0, 4, 4, [⟨0, 4, 1, []⟩], .update, false, false⟩
/-- The BRK is instruction 8, at 0x4000d0. -/
abbrev header : Header :=
  { code := fun _ => code, blocks := [number], free18 := true, kept := 18, answer := .bits 0 0 32, exits := [⟨0x4000d0, .void⟩], traps := [0] }
/-- The number before the call. -/
def old (m : header.Held) : BitVec 32 := (show Vector (BitVec 32) 1 from m.blocks.1.1)[0]
def holding (n : BitVec 32) : header.Left := ⟨((#v[n], ()), ()), (), (), (), (), ()⟩
def value (_ : header.Seen) (m : header.Held) : End header :=
  if old m = 0x7fffffff#32 then .leaves ⟨0, by decide⟩ () (holding (old m)) else .returns ⟨old m + 1, (), holding (old m + 1), []⟩
theorem header_sound : header.sound 0 = true := by decide +kernel

/-! ## The ways -/
variable {s : State} {d : BitVec 32}
theorem largest (g : Vector (BitVec 64) 31) : KitL1.moveWideG .MoveWideOp_N (⟨0, 1, 32768, 3⟩ : MoveWide.Fields) g = 0x7fffffff#64 := by
  change KitL1.moveWideG .MoveWideOp_N (⟨0, 1, 32768, 3⟩ : MoveWide.Fields) (Vector.replicate 31 0) = 0x7fffffff#64
  decide +kernel
theorem regs2 (t : StateSnap) : (path0.after2 image t d).g = ((t.g.setIfInBounds 1 (d.setWidth 64)).setIfInBounds 2 t.g[0]).setIfInBounds 3 0x7fffffff#64 := by
  show (path0.after1 image t d).g.setIfInBounds 3 (KitL1.moveWideG _ _ _) = _
  rw [largest]
  congr 1
  refine (congrArg (fun x => (path0.after0 image t d).g.setIfInBounds 2 x) (Transfer.copyX (path0.after0 image t d).g 0 2 (by decide))).trans ?_
  show (t.g.setIfInBounds 1 _).setIfInBounds 2 (t.g.setIfInBounds 1 _)[0] = _
  simp (disch := decide) only [Vector.getElem_setIfInBounds_ne]
  congr 1
theorem regs3 (t : StateSnap) : (path0.after3 image t d).g = ((t.g.setIfInBounds 1 (d.setWidth 64)).setIfInBounds 2 t.g[0]).setIfInBounds 3 0x7fffffff#64 := by
  show (path0.after2 image t d).g.setIfInBounds 31 _ = _
  rw [regs2]
  apply Vector.ext
  intro i hi
  exact Vector.getElem_setIfInBounds_ne hi (by omega)
theorem test (t : StateSnap) : ∃ fl, (path0.after3 image t d).fl = some fl ∧ condHolds 0 fl = decide (d = 0x7fffffff#32) := by
  refine ⟨_, rfl, ?_⟩
  have a : KitL1.rd32G 1 (path0.after2 image t d).g = d := (read_w _ 1 (by decide) (v := d.setWidth 64) (by rw [regs2]; simp)).trans ((low32 _).trans (narrow32 _))
  have b : KitL1.rd32G 3 (path0.after2 image t d).g = 0x7fffffff#32 := (read_w _ 3 (by decide) (v := 0x7fffffff#64) (by rw [regs2]; simp)).trans (by decide)
  change condHolds 0#4 (FlagValue.arithmetic true (KitL1.rd32G 1 (path0.after2 image t d).g) (KitL1.rd32G 3 (path0.after2 image t d).g <<< (0 : Nat))) = _
  rw [a, b, BitVec.shiftLeft_zero, FlagValue.eq32]
  rfl
theorem regs5 (t : StateSnap) : (path1.after5 image t d).g = (((t.g.setIfInBounds 1 (d.setWidth 64)).setIfInBounds 2 t.g[0]).setIfInBounds 3 0x7fffffff#64).setIfInBounds 0 ((d + 1).setWidth 64) := by
  have g4 : (path1.after4 image t d).g = _ := regs3 (d := d) t
  have x1 : (path1.after4 image t d).g[1] = d.setWidth 64 := by rw [g4]; simp
  show (path1.after4 image t d).g.setIfInBounds 0 _ = _
  refine (congrArg (fun x => (path1.after4 image t d).g.setIfInBounds 0 x) (addImmW (path1.after4 image t d).g _ _ 0 1 1#12 (by decide) x1)).trans ?_
  rw [g4]
  rfl
theorem stored : Sail.BitVec.castWidth (m := 4 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 32 0 (KitL1.onGpr (path1.after5 image (initial s) d).g)) = d + 1 := by
  rw [KitLoad.castWidth_same]
  exact (read_w (path1.after5 image (initial s) d).g 0 (by decide) (v := (d + 1).setWidth 64) (by rw [regs5]; simp)).trans ((low32 _).trans (narrow32 _))
theorem place0 : baseOf (initial s).g (initial s).sp 0 + BitVec.ofInt 64 0 = number.base s + BitVec.ofNat 64 0 := by
  show s.regs.gpr[0] + _ = arg 64 s 0 + _
  rw [arg_64 s 0 (by decide)]; rfl
theorem place6 : baseOf (path1.after5 image (initial s) d).g (path1.after5 image (initial s) d).sp 2 + BitVec.ofInt 64 0 = number.base s + BitVec.ofNat 64 0 := by
  show (path1.after5 image (initial s) d).g[2] + _ = arg 64 s 0 + _
  rw [regs5, arg_64 s 0 (by decide)]
  simp [initial]

theorem whole (m : header.Held) : m.blocks.1 = (show Contents number.parts from (#v[old m], ())) := by
  refine Prod.ext (Vector.ext fun i hi => ?_) rfl
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  rfl

/-- The word at the exit is `brk #1000`. -/
theorem at_brk : trapOK (header.code 0) 8 1000 ((⟨0x4000d0, .void⟩ : Exit).start 0) = true := by decide +kernel

/-! ## The whole function -/
theorem works : WorksJoint header () 0 (fun _ _ => True) (fun _ _ => 0) none (exactly value) := by
  refine ⟨?_, ?_⟩
  · intro i h
    obtain rfl : i = 0 := Nat.lt_one_iff.mp h
    exact Header.TrapAt.of (H := header) (i := 8) (imm := 1000) at_brk
  intro plan E s l good det start own hid m hs prem
  obtain ⟨_, _, _, ⟨_, _, _, _, _, blocks, _, _⟩, _, _, apart, _⟩ := prem
  have given : BlockGiven number E s m.blocks.1 := blocks.1
  have inside : Inside number.size number.parts := by decide
  have small : ∀ a ∈ header.allAreas 0 s hid 0 m, a.size = 0 ∨ a.start.toNat + a.size ≤ 2^55 := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact .inl rfl
    · obtain rfl := List.mem_singleton.mp ha
      exact .inr given.low
  have now : Now s (header.allAreas 0 s hid 0 m) [stackObj s 0, blockObj s number inside m.blocks.1] (memory s) :=
    ⟨rfl, apart, small, by
      intro o ho
      rcases List.mem_cons.mp ho with rfl | ho
      · trivial
      · obtain rfl := List.mem_singleton.mp ho
        exact BlockHolds.start given (.inr rfl), fun _ _ => rfl⟩
  have wide : ∀ {p : BitVec 64} {n a : Nat}, SpanAt (InAreas (header.allAreas 0 s hid 0 m)) p n a → SpanAt (InAreas (header.allAreas 0 s hid 0 m ++ header.errnoArea own)) p n a :=
    fun h => ⟨h.low, h.aligned, fun j hj => by obtain ⟨x, hx, b⟩ := h.covers j hj; exact ⟨x, List.mem_append_left _ hx, b⟩⟩
  obtain ⟨span0, read0⟩ := now.loadField given (.inr rfl) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (al := 4) (off := 0) (n := 4) (d := old m) place0 (by decide) (by decide) (by decide)
    (fun h => h.1 0 (by decide))
  obtain ⟨fl, flags, eq⟩ := test (d := old m) (initial s)
  refine Rest.ends_exit start (startSnap s) fun low link => ?_
  by_cases last : old m = 0x7fffffff#32
  · refine Rest.own (path0.body (img := image) l good det s _ (initial s) (old m) (wide span0) read0 ⟨fl, flags, eq.trans (decide_eq_true last)⟩) ?_
    refine Rest.trap fun t here _ snap => ?_
    have regs := regs3 (d := old m) (initial s)
    refine ⟨fun _ => trivial, .leaves ⟨0, by decide⟩ () (holding (old m)), ?_, fun _ => here, (path0.out image (initial s) (old m)).g, 0, (path0.out image (initial s) (old m)).fl, memory s, rfl, ?_, Nat.le_refl _, rfl, trivial, fun _ _ => rfl, ⟨?_, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩
    · exact (ite_eq_left last).symm
    · rw [show below s 0 = s.regs.SP_EL0 by simp [below]]
      exact snap
    · have h : BlockHolds s number (memory s) m.blocks.1 := now.holds _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      rw [whole] at h
      exact h.written (valid_free _ (by decide) _)
  · obtain ⟨span6, write6, after⟩ := now.storeField given rfl (i := 1) rfl (al := 4) (off := 0) (n := 4) (y' := (show Contents number.parts from (#v[old m + 1], ()))) (place6 (d := old m)) (stored (s := s) (d := old m))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
        refine ⟨fun i hi => .inr (.inl ?_), trivial⟩
        have : i = 0 := Nat.lt_one_iff.mp hi
        subst this
        refine ⟨by decide, by decide, ?_⟩
        show old m + 1 = BitVec.extractLsb' 0 32 (old m + 1)
        simp)
    refine Rest.own (path1.body (img := image) l good det s _ (initial s) (old m) (wide span0) read0 ⟨fl, flags, eq.trans (decide_eq_false last)⟩ (wide span6) write6) ?_
    have regs : (path1.out image (initial s) (old m)).g = _ := regs5 (d := old m) (initial s)
    have kept : ∀ j (hj : j < 31), 18 ≤ j → (path1.out image (initial s) (old m)).g[j] = s.regs.gpr[j] := by
      intro j hj ge
      rw [regs]
      simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
      rfl
    refine Rest.finish good det (Layout.checkedRet l (i := 7) (by decide +kernel)) low link (kept 30 (by decide) (by decide)) fun t stop floats snap => ?_
    refine ⟨fun _ => trivial, .returns ⟨old m + 1, (), holding (old m + 1), []⟩, ?_, fun _ => ⟨stop, floats⟩, (path1.out image (initial s) (old m)).g, (path1.out image (initial s) (old m)).V, rfl, ⟨snap.1, snap.2.1, snap.2.2.1, trivial, snap.2.2.2.2⟩, fun j hj ge _ => kept j hj ge, by simp [AllPoint], ?_, nofun, trivial, trivial, ?_, ⟨?_, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩
    · exact (ite_eq_right last).symm
    · show reg 32 (path1.out image (initial s) (old m)).g 0 = old m + 1
      rw [regs, reg_low _ 0 (by decide) (by decide), Vector.getElem_setIfInBounds_self]
      exact (low32 _).trans (narrow32 _)
    · exact fun q far => after.rest q fun a ha w => far a (List.mem_append_left _ ha) w
    · have h : BlockHolds s number _ (show Contents number.parts from (#v[old m + 1], ())) := after.holds _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      exact h.written (valid_free _ (by decide) _)
end CertiFFI.Card.Tests.TrapNext
end
