/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Tests.JointClaim.TextSize.Code
import CertiFFI.Card.Entry.CallSafety.LibraryRest
import CertiFFI.Card.Tests.JointClaim.TextSize.Paths
import CertiFFI.Card.Entry.CallSafety.TransferOps
import CertiFFI.Card.Entry.CallSafety.CompareValue
/-! Our own example, `unsigned long text_size(const char *s)`: the bytes that a text needs, its zero included; 0 for NULL. The program part of `text_size` in the joint claim. CONDITIONAL on `strlen`: assumed, not proved.
`Paths.lean` was written by `python3 -B -m tools.open_door.paths --elf F --function text_size --cut 3 --out work`: this program has fixed addresses, so the call at instruction 3 needs a cut, and the step over it is proved here. -/
noncomputable section
namespace CertiFFI.Card.Tests.TextSize
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry.CallSafety.Claim.Library (Behind)
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open KitMem (InFootX)
set_option autoImplicit false

/-! ## The header, and what the function computes: `return s ? strlen(s) + 1 : 0;` -/
/-- The address in the BL at 0x100007fc: a stub of the static program that jumps to `strlen`. The assumption covers stub and function together. 512 bytes of stack are the author's number. -/
def strlen : Assumption := { entry := .at_ 0x100002b0, room := 512, calls := [0x100007fc], says := .library .strlen }
/-- x0: a text that ends with a zero byte, or NULL. -/
abbrev header : Header :=
  { code := fun _ => code, arrays := [⟨1, .reg 0, .upTo [(0, 0)] none, .read⟩], nullable := [0], assumed := [strlen], free18 := true, kept := 18, answer := .bits 0 0 64 }
/-- The contents are `[]` at NULL; otherwise their last byte is the zero at the end, and it counts. -/
def value (_ : header.Seen) (m : header.Held) : End header :=
  .returns ⟨BitVec.ofNat 64 m.arrays.1.length, (), ⟨(), ((), ()), (), (), (), ()⟩, []⟩
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open Steps.text_size

theorem works : WorksJoint header ((), ()) 0 (fun _ _ => True) (fun _ _ => 528) none (exactly value) := by
  refine ⟨nofun, ?_⟩
  intro plan E s l good det start own hid m hs prem
  obtain ⟨_, ⟨assume, _⟩, _, ⟨_, _, _, _, _, _, text, _⟩, _, lent, apart, library, away, _⟩ := prem
  obtain ⟨lasts, starts⟩ := library rfl
  have stack : StackGiven (16 + 512) E s := lent (show (528 : Nat) ≠ 0 by decide)
  have grant := Library.StackGiven.frame stack (by decide) (by decide)
  have small := Library.StackGiven.small stack
  -- the two areas of the claim: the lent stack, and the text
  have stackArea : (⟨true, below s 528, 528⟩ : Area) ∈ header.allAreas 0 s hid 528 m := List.mem_cons_self ..
  have textArea : (⟨false, arg 64 s 0, 1 * m.arrays.1.length⟩ : Area) ∈ header.allAreas 0 s hid 528 m := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have own16 : ∀ q, Library.Stack 528 s q → InAreas (header.allAreas 0 s hid 528 m ++ header.errnoArea own) q := fun q h =>
    ⟨_, List.mem_append_left _ stackArea, h⟩
  have frameIn : ∀ q, InFootX (s.regs.SP_EL0 - BitVec.ofNat 64 16) 16 q → InAreas (header.allAreas 0 s hid 528 m ++ header.errnoArea own) q := fun q h =>
    own16 q (Library.frame_stack (F := 16) (room := 512) h)
  have wide : ∀ {p : BitVec 64} {n a : Nat}, CertiFFI.Card.Interrupt.SpanAt (InFootX (s.regs.SP_EL0 - BitVec.ofNat 64 16) 16) p n a →
      CertiFFI.Card.Interrupt.SpanAt (InAreas (header.allAreas 0 s hid 528 m ++ header.errnoArea own)) p n a := fun h => ⟨h.low, h.aligned, fun i hi => frameIn _ (h.covers i hi)⟩
  have libraryStack : ∀ q, own.whole q → ¬ Library.Stack 528 s q := fun q w h => away rfl _ stackArea q h w
  -- every end: the registers `g` and the memory `V` at the return
  have finish : ∀ (h : History) (t : State) (g : Vector (BitVec 64) 31) (V : Bytes), t.regs._PC = E.ret → Library.LowFloats s t → atState s g s.regs.SP_EL0 none V t →
      reg 64 g 0 = BitVec.ofNat 64 m.arrays.1.length → (∀ j (hj : j < 31), 19 ≤ j → g[j] = s.regs.gpr[j]) →
      (∀ q, ¬ own.whole q → ¬ Library.Stack 528 s q → V q = memory s q) →
      ((true = true → header.Follows 0 own E (exactly value) s m h) ∧ ∃ e, exactly value (header.seen s (header.replies own h)) m e ∧ (true = true → header.Arrives 0 E s t e) ∧
        header.Holds 0 s own m 528 (header.allAreas 0 s hid 528 m ++ header.errnoArea own) [] h t e) := by
    intro h t g V stop floats snap result kept others
    refine ⟨fun _ => follows_none rfl .., _, rfl, fun _ => ⟨stop, floats⟩, g, V, rfl, snap, ?_, by simp [AllPoint], result, nofun, trivial, trivial, ?_, trivial, ⟨trivial, trivial⟩, trivial, trivial, trivial, trivial⟩
    · exact fun j hj ge ne => kept j hj (by have : (18 : Nat) ≤ j := ge; omega)
    · exact fun q none notOwn => others q notOwn fun h => none _ (List.mem_append_left _ stackArea) rfl h
  refine Rest.ends (far := Assumption.far 0 own s strlen) (more := []) start (startSnap s) fun low link => ?_
  by_cases null : s.regs.gpr[0] = 0#64
  · -- NULL: cbz x0 taken; mov x0, #0; ret
    have none : m.arrays.1 = [] := by
      have t := text.1
      rw [ite_eq_left ⟨List.mem_singleton.mpr rfl, null⟩] at t
      exact t
    have guard0 : cbzIsZero 1 0 (initial s).g = true := (CompareValue.cbzX (g := (initial s).g) (r := 0#5) (v := 0#64) (by decide) null).trans (by decide)
    refine Rest.own (path0.body (img := image) l good det s _ (initial s) guard0) ?_
    have val : (path0.out image (initial s)).g = s.regs.gpr.setIfInBounds 0 0#64 := by
      change s.regs.gpr.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨1, 0, 0, 0⟩ s.regs.gpr) = _
      rw [Transfer.zeroX]
    refine Rest.finish good det (Layout.checkedRet l (i := 8) (by decide +kernel)) low link (by rw [val]; simp) fun t stop floats snap => finish _ t _ _ stop floats snap ?_ ?_ fun _ _ _ => rfl
    · rw [val, none]; simp [reg]
    · intro j hj ge
      rw [val]
      simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  · -- a text: cbz not taken; stp x29, x30, [sp, #-16]!; mov x29, sp; bl strlen; add x0, x0, #1; ldp x29, x30, [sp], #16; ret
    have given : ArrayGiven ⟨1, .reg 0, .upTo [(0, 0)] none, .read⟩ E s m.arrays.1 := by
      have t := text.1
      rw [ite_eq_right fun h => null h.2] at t
      exact t
    have clear : ∀ i < m.arrays.1.length, ¬ Library.Stack 528 s (arg 64 s 0 + BitVec.ofNat 64 i) := by
      intro i hi bad
      obtain ⟨j, hj, e⟩ := bad
      rcases apart 0 1 (Nat.succ_pos _) (Nat.succ_lt_succ (Nat.succ_pos _)) (by decide) with h | h | h | h
      · exact absurd (show true = false from h.1) (by decide)
      · have far : 528 ≤ (arg 64 s 0 + BitVec.ofNat 64 i - below s 528).toNat := h i (by show i < 1 * _; omega)
        rw [e] at far
        unfold below at far
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at far
        omega
      · exact absurd h.1 (by simp)
      · exact absurd h (by simp)
    obtain ⟨ys, cut, nz, area⟩ := text_lent (L := own.whole) (room := 16 + 512) given null clear fun i hi => away rfl _ textArea _ ⟨i, by show i < 1 * _; omega, rfl⟩
    have count : m.arrays.1.length = ys.length + 1 := by rw [cut]; simp
    have guard0 : cbzIsZero 1 0 (initial s).g = false := (CompareValue.cbzX (g := (initial s).g) (r := 0#5) (v := s.regs.gpr[0]) (by decide) rfl).trans (decide_eq_false null)
    have sp0 : (initial s).sp = (s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 16 := FrameSlots.top _ _
    have loc1 : (path1.after0 image (initial s)).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩ = (s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 0 := FrameSlots.move sp0 (by decide +kernel)
    have acc1 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) loc1
    refine Rest.own (path1.body (img := image) l good det s _ (initial s) guard0 (wide acc1.1) (FrameSlots.aligned grant 1 (by decide) sp0) acc1.2) ?_
    have regs : ∀ j (hj : j < 31), j ≠ 29 → (path1.out image (initial s)).g[j] = s.regs.gpr[j] := by
      intro j hj ne
      change (s.regs.gpr.setIfInBounds 29 _)[j] = _
      simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    have x0 : (path1.out image (initial s)).g[0] = s.regs.gpr[0] := regs 0 (by decide) (by decide)
    have spB : (path1.out image (initial s)).sp = s.regs.SP_EL0 - BitVec.ofNat 64 16 := Eq.trans (show _ = _ from loc1) (BitVec.add_zero _)
    have pair := FrameSlots.storePair (V := (initial s).V) ((Versions.storeReg (initial s).g 29 (by decide)).trans rfl) ((Versions.storeReg (initial s).g 30 (by decide)).trans rfl) loc1
    have slot29 : Saved.Spill (path1.out image (initial s)).V ((s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 0) 8 s.regs.gpr[29] := pair.1
    have slot30 : Saved.Spill (path1.out image (initial s)).V ((s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 8) 8 s.regs.gpr[30] := pair.2
    have view1 : (path1.out image (initial s)).V = patch (initial s).V ((path1.after0 image (initial s)).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16
        (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 29 (KitL1.onGpr (initial s).g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 30 (KitL1.onGpr (initial s).g))).extractLsb' (8 * j) 8) := rfl
    have mem : Versions.Effect (memory s) (path1.out image (initial s)).V (s.regs.SP_EL0 - BitVec.ofNat 64 16) 16 := by
      rw [view1]; exact FrameSlots.effect (V := (initial s).V) (fun _ _ => rfl) (by decide) (by decide) loc1 _
    have far := Library.outside_frame (room := 512) mem
    -- bl strlen
    have at3 : site image 3 = 0 + BitVec.ofNat 64 0x100007fc := by decide +kernel
    have at4 : 0 + BitVec.ofNat 64 0x100007fc + 4#64 = site image 4 := by decide +kernel
    obtain ⟨there, _, assume⟩ := assume (show (0 + BitVec.ofNat 64 0x100002b0 : BitVec 64) ≠ 0#64 by decide)
    have old := Library.Site.of (library := [0 + BitVec.ofNat 64 0x100002b0]) (target := 0 + BitVec.ofNat 64 0x100002b0) (i := 3) l good (by decide +kernel) there (List.mem_cons_self ..) stack spB (by decide) (by decide) (by decide)
    rw [at3]
    have here3 : Layout.pc code.pc code.text 3 = 0 + BitVec.ofNat 64 0x100007fc := by decide +kernel
    rw [show Layout.pc (header.code 0).pc (header.code 0).text 3 = 0 + BitVec.ofNat 64 0x100007fc from here3] at old
    refine Rest.strlen (k := 0) (c := strlen.contract () header.caller 0 own []) (distance := 0x100002b0) good det (lasts rfl) starts
      (fun v came due owes => (assume .call 0x100007fc (List.mem_singleton.mpr rfl) [] v came due owes nofun).1) ⟨⟨_, rfl, rfl, rfl, rfl, List.mem_singleton.mpr rfl⟩, old.row, old.resume, old.stack, old.below, old.level⟩ nz (by rw [x0]; exact source_later area spB fun q _ n => far q n) (Says.Is.quiet (a := strlen) rfl () header.caller 0 own []) ?_
    intro v d w w0 behind
    rw [at4]
    have errnoClear : ∀ q, own.whole q → ¬ IsaWitness.Release.Export.Entry.CallSafety.Claim.Library.Frame 16 s q := fun q o f => libraryStack q o (Library.frame_stack (room := 512) f)
    have back29 := behind.slot spB small errnoClear (by decide) slot29
    have back30 := behind.slot spB small errnoClear (by decide) slot30
    -- add x0, x0, #1; ldp x29, x30, [sp], #16; ret
    have sp4 : (path2.after4 image w).sp = (s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 0 := (behind.sp.trans spB).trans (BitVec.add_zero _).symm
    have acc5 := FrameSlots.grantAt grant 0 16 8 (by decide) (by decide) (by decide) sp4
    refine Rest.own (path2.body (img := image) l good det s _ w s.regs.gpr[29] s.regs.gpr[30] (wide acc5.1) (FrameSlots.aligned grant 0 (by decide) sp4) (FrameSlots.readPair grant (by decide) sp4 back29 back30)) ?_
    have val : (path2.out image w s.regs.gpr[29] s.regs.gpr[30]).g = ((w.g.setIfInBounds 0 (BitVec.ofNat 64 (ys.length + 1))).setIfInBounds 29 s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30] := by
      have sum : (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 0, 0, 1, 0⟩ : AddSubImm.Fields) (snapRegs (site image 4) w.g w.sp 0#4)).1 = BitVec.ofNat 64 (ys.length + 1) := by
        refine (Transfer.addImm w.g (site image 4) w.sp 0#5 0#5 1#12 (by decide)).trans ?_
        rw [show w.g[(0#5 : BitVec 5).toNat] = BitVec.ofNat 64 ys.length from w0, BitVec.ofNat_add]
        rfl
      exact congrArg (fun x => ((w.g.setIfInBounds 0 x).setIfInBounds 29 s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30]) sum
    have spEnd : (path2.out image w s.regs.gpr[29] s.regs.gpr[30]).sp = s.regs.SP_EL0 := (FrameSlots.move sp4 (by decide +kernel)).trans (FrameSlots.top _ _).symm
    refine Rest.finish good det (Layout.checkedRet l (i := 6) (by decide +kernel)) low link (by rw [val]; simp) fun t stop floats snap =>
      finish _ t _ _ stop floats ⟨snap.1, snap.2.1, snap.2.2.1.trans spEnd, trivial, snap.2.2.2.2⟩ ?_ ?_ ?_
    · rw [val, count]
      simp only [reg]
      apply BitVec.eq_of_toNat_eq
      simp
      try omega
    · intro j hj ge
      rw [val]
      by_cases e30 : j = 30
      · subst e30; simp
      by_cases e29 : j = 29
      · subst e29; simp
      simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
      exact (behind.saved j hj ge e30).trans (regs j hj e29)
    · intro q notOwn noS
      exact (behind.same q notOwn fun h => noS (Library.lent_in (F := 16) spB h)).trans (far q noS)

end CertiFFI.Card.Tests.TextSize
end
