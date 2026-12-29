/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Tests.JointClaim.SameText.Code
import CertiFFI.Card.Entry.CallSafety.LibraryRest
import CertiFFI.Card.Tests.JointClaim.SameText.Paths
import CertiFFI.Card.Entry.CallSafety.TransferOps
import CertiFFI.Card.Entry.CallSafety.CompareValue
/-! Our own example: `int same_text(const char *a, const char *b) { return strcmp(a, b) == 0; }`. CONDITIONAL on `strcmp`: assumed, not proved. -/
noncomputable section
namespace CertiFFI.Card.Tests.SameText
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry.CallSafety.Claim.Library (Behind)
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open KitMem (InFootX)
set_option autoImplicit false

/-- The address in the 0x400878. 512 bytes of stack are the author's number. -/
def strcmp : Assumption := { entry := .at_ 0x4091c0, room := 512, calls := [0x400878], says := .library .strcmp }
/-- x0, x1: two texts, each ends with a zero byte. They are only read, so they may overlap. -/
abbrev header : Header :=
  { code := fun _ => code, arrays := [⟨1, .reg 0, .upTo [(0, 0)] none, .read⟩, ⟨1, .reg 1, .upTo [(0, 0)] none, .read⟩], assumed := [strcmp], free18 := true, kept := 18, answer := .bits 0 0 32 }
/-- 1 if the two texts are the same, otherwise 0. -/
def value (x : header.Seen) (m : header.Held) : End header :=
  .returns ⟨if m.arrays.1 = m.arrays.2.1 then 1#32 else 0#32, (), ⟨(), ((), ((), ())), (), (), (), ()⟩, []⟩
/-- Which calls the claim is about: neither of the two is at address 0. C asks for that, and the contract of `strcmp` does. -/
def allowed (x : header.Seen) (_ : header.Held) : Prop := x.x 0 ≠ 0#64 ∧ x.x 1 ≠ 0#64
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open Steps.same_text

private theorem flags (w : StateSnap) :
    (path1.after3 image w).fl.getD 0#4 =
      FlagValue.arithmetic true (w.g[0].setWidth 32) 0#32 := by rfl

private theorem selected (w : StateSnap) (lo hi : BitVec 64) :
    (path1.out image w lo hi).g =
      ((w.g.setIfInBounds 0 (if (w.g[0].setWidth 32).toInt = 0 then 1#64 else 0#64)).setIfInBounds 29 lo).setIfInBounds 30 hi := by
  have g : (path1.after3 image w).g = w.g := by
    change w.g.setIfInBounds 31 _ = _
    ext j hj
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  have sel := CompareValue.cset (d := 1#4)
    (CompareValue.sub_eq (w := 32) (by decide) (w.g[0].setWidth 32) 0#32) (by decide) false
  have eq : ((w.g[0].setWidth 32) = 0#32) ↔ (w.g[0].setWidth 32).toInt = 0 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; apply BitVec.eq_of_toInt_eq; exact h
  simp only [eq] at sel
  change ((((path1.after3 image w).g.setIfInBounds 0
    (FlagValue.choose false true false 1#4 ((path1.after3 image w).fl.getD 0#4) 0#64 0#64)).setIfInBounds 29 lo).setIfInBounds 30 hi) = _
  rw [g, flags, sel]

theorem works : WorksJoint header ((), ()) 0 allowed (fun _ _ => 528) none (exactly value) := by
  refine ⟨nofun, ?_⟩
  intro plan E s l good det start own hid m hs prem
  obtain ⟨_, ⟨assume, _⟩, _, ⟨_, _, _, _, _, _, text, _⟩, ok, lent, apart, library, away, _⟩ := prem
  obtain ⟨lasts, starts⟩ := library rfl
  have stack : StackGiven (16 + 512) E s := lent (show (528 : Nat) ≠ 0 by decide)
  have grant := Library.StackGiven.frame stack (by decide) (by decide)
  have small := Library.StackGiven.small stack
  have stackArea : (⟨true, below s 528, 528⟩ : Area) ∈ header.allAreas 0 s hid 528 m := List.mem_cons_self ..
  have textArea : (⟨false, arg 64 s 0, 1 * m.arrays.1.length⟩ : Area) ∈ header.allAreas 0 s hid 528 m := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have secondArea : (⟨false, arg 64 s 1, 1 * m.arrays.2.1.length⟩ : Area) ∈ header.allAreas 0 s hid 528 m := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have own16 : ∀ q, Library.Stack 528 s q → InAreas (header.allAreas 0 s hid 528 m ++ header.errnoArea own) q := fun q h =>
    ⟨_, List.mem_append_left _ stackArea, h⟩
  have frameIn : ∀ q, InFootX (s.regs.SP_EL0 - BitVec.ofNat 64 16) 16 q → InAreas (header.allAreas 0 s hid 528 m ++ header.errnoArea own) q := fun q h =>
    own16 q (Library.frame_stack (F := 16) (room := 512) h)
  have wide : ∀ {p : BitVec 64} {n a : Nat}, CertiFFI.Card.Interrupt.SpanAt (InFootX (s.regs.SP_EL0 - BitVec.ofNat 64 16) 16) p n a →
      CertiFFI.Card.Interrupt.SpanAt (InAreas (header.allAreas 0 s hid 528 m ++ header.errnoArea own)) p n a := fun h => ⟨h.low, h.aligned, fun i hi => frameIn _ (h.covers i hi)⟩
  have libraryStack : ∀ q, own.whole q → ¬ Library.Stack 528 s q := fun q w h => away rfl _ stackArea q h w
  -- every end: the registers `g` and the memory `V` at the return
  have finish : ∀ (h : History) (t : State) (g : Vector (BitVec 64) 31) (V : Bytes), t.regs._PC = E.ret → Library.LowFloats s t → atState s g s.regs.SP_EL0 none V t →
      reg 32 g 0 = (if m.arrays.1 = m.arrays.2.1 then 1#32 else 0#32) → (∀ j (hj : j < 31), 19 ≤ j → g[j] = s.regs.gpr[j]) →
      (∀ q, ¬ own.whole q → ¬ Library.Stack 528 s q → V q = memory s q) →
      ((true = true → header.Follows 0 own E (exactly value) s m h) ∧ ∃ e, exactly value (header.seen s (header.replies own h)) m e ∧ (true = true → header.Arrives 0 E s t e) ∧
        header.Holds 0 s own m 528 (header.allAreas 0 s hid 528 m ++ header.errnoArea own) [] h t e) := by
    intro h t g V stop floats snap result kept others
    refine ⟨fun _ => follows_none rfl .., _, rfl, fun _ => ⟨stop, floats⟩, g, V, rfl, snap, ?_, by simp [AllPoint], result, nofun, trivial, trivial, ?_, trivial, ⟨trivial, trivial, trivial⟩, trivial, trivial, trivial, trivial⟩
    · exact fun j hj ge ne => kept j hj (by have : (18 : Nat) ≤ j := ge; omega)
    · exact fun q none notOwn => others q notOwn fun h => none _ (List.mem_append_left _ stackArea) rfl h
  refine Rest.ends (far := Assumption.far 0 own s strcmp) (more := []) start (startSnap s) fun low link => ?_
  have given0 : ArrayGiven ⟨1, .reg 0, .upTo [(0, 0)] none, .read⟩ E s m.arrays.1 := text.1
  have clear0 : ∀ i < m.arrays.1.length, ¬ Library.Stack 528 s (arg 64 s 0 + BitVec.ofNat 64 i) := by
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
  obtain ⟨ys0, cut0, nz0, area0⟩ := text_lent (L := own.whole) (room := 16 + 512) given0 ok.1 clear0 fun i hi => away rfl _ textArea _ ⟨i, by show i < 1 * _; omega, rfl⟩
  have given1 : ArrayGiven ⟨1, .reg 1, .upTo [(0, 0)] none, .read⟩ E s m.arrays.2.1 := text.2.1
  have clear1 : ∀ i < m.arrays.2.1.length, ¬ Library.Stack 528 s (arg 64 s 1 + BitVec.ofNat 64 i) := by
    intro i hi bad
    obtain ⟨j, hj, e⟩ := bad
    rcases apart 0 2 (Nat.succ_pos _) (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos _))) (by decide) with h | h | h | h
    · exact absurd (show true = false from h.1) (by decide)
    · have far : 528 ≤ (arg 64 s 1 + BitVec.ofNat 64 i - below s 528).toNat := h i (by show i < 1 * _; omega)
      rw [e] at far
      unfold below at far
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at far
      omega
    · exact absurd h.1 (by simp)
    · exact absurd h (by simp)
  obtain ⟨ys1, cut1, nz1, area1⟩ := text_lent (L := own.whole) (room := 16 + 512) given1 ok.2 clear1 fun i hi => away rfl _ secondArea _ ⟨i, by show i < 1 * _; omega, rfl⟩
  have sp0 : (initial s).sp = (s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 16 := FrameSlots.top _ _
  have loc1 : (initial s).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩ = (s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 0 := FrameSlots.move sp0 (by decide +kernel)
  have acc1 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) loc1
  refine Rest.own (path0.body (img := image) l good det s _ (initial s) (wide acc1.1) (FrameSlots.aligned grant 1 (by decide) sp0) acc1.2) ?_
  have regs : ∀ j (hj : j < 31), j ≠ 29 → (path0.out image (initial s)).g[j] = s.regs.gpr[j] := by
    intro j hj ne
    change (s.regs.gpr.setIfInBounds 29 _)[j] = _
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  have x0 : (path0.out image (initial s)).g[0] = s.regs.gpr[0] := regs 0 (by decide) (by decide)
  have x1 : (path0.out image (initial s)).g[1] = s.regs.gpr[1] := regs 1 (by decide) (by decide)
  have spB : (path0.out image (initial s)).sp = s.regs.SP_EL0 - BitVec.ofNat 64 16 := Eq.trans (show _ = _ from loc1) (BitVec.add_zero _)
  have pair := FrameSlots.storePair (V := (initial s).V) ((Versions.storeReg (initial s).g 29 (by decide)).trans rfl) ((Versions.storeReg (initial s).g 30 (by decide)).trans rfl) loc1
  have slot29 : Saved.Spill (path0.out image (initial s)).V ((s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 0) 8 s.regs.gpr[29] := pair.1
  have slot30 : Saved.Spill (path0.out image (initial s)).V ((s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 8) 8 s.regs.gpr[30] := pair.2
  have view1 : (path0.out image (initial s)).V = patch (initial s).V ((initial s).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16
      (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 29 (KitL1.onGpr (initial s).g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 30 (KitL1.onGpr (initial s).g))).extractLsb' (8 * j) 8) := rfl
  have mem : Versions.Effect (memory s) (path0.out image (initial s)).V (s.regs.SP_EL0 - BitVec.ofNat 64 16) 16 := by
    rw [view1]; exact FrameSlots.effect (V := (initial s).V) (fun _ _ => rfl) (by decide) (by decide) loc1 _
  have far := Library.outside_frame (room := 512) mem
  -- bl strcmp
  have at2 : site image 2 = 0 + BitVec.ofNat 64 0x400878 := by decide +kernel
  have at3 : 0 + BitVec.ofNat 64 0x400878 + 4#64 = site image 3 := by decide +kernel
  obtain ⟨there, _, assume⟩ := assume (show (0 + BitVec.ofNat 64 0x4091c0 : BitVec 64) ≠ 0#64 by decide)
  have old := Library.Site.of (library := [0 + BitVec.ofNat 64 0x4091c0]) (target := 0 + BitVec.ofNat 64 0x4091c0) (i := 2) l good (by decide +kernel) there (List.mem_cons_self ..) stack spB (by decide) (by decide) (by decide)
  rw [at2]
  have here2 : Layout.pc code.pc code.text 2 = 0 + BitVec.ofNat 64 0x400878 := by decide +kernel
  rw [show Layout.pc (header.code 0).pc (header.code 0).text 2 = 0 + BitVec.ofNat 64 0x400878 from here2] at old
  refine Rest.strcmp (k := 0) (c := strcmp.contract () header.caller 0 own []) (distance := 0x4091c0) good det (lasts rfl) starts
    (fun v came due owes => (assume .call 0x400878 (List.mem_singleton.mpr rfl) [] v came due owes nofun).1) ⟨⟨_, rfl, rfl, rfl, rfl, List.mem_singleton.mpr rfl⟩, old.row, old.resume, old.stack, old.below, old.level⟩
    nz0 nz1 (by rw [x0]; exact source_later area0 spB fun q _ n => far q n)
    (by rw [x1]; exact source_later area1 spB fun q _ n => far q n)
    (Says.Is.quiet (a := strcmp) rfl () header.caller 0 own []) ?_
  intro v d w w0 _ behind
  rw [at3]
  have errnoClear : ∀ q, own.whole q → ¬ IsaWitness.Release.Export.Entry.CallSafety.Claim.Library.Frame 16 s q := fun q o f => libraryStack q o (Library.frame_stack (room := 512) f)
  have back29 := behind.slot spB small errnoClear (by decide) slot29
  have back30 := behind.slot spB small errnoClear (by decide) slot30
  have sp4 : (path1.after4 image w).sp = (s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 0 := (behind.sp.trans spB).trans (BitVec.add_zero _).symm
  have acc5 := FrameSlots.grantAt grant 0 16 8 (by decide) (by decide) (by decide) sp4
  refine Rest.own (path1.body (img := image) l good det s _ w s.regs.gpr[29] s.regs.gpr[30] (wide acc5.1) (FrameSlots.aligned grant 0 (by decide) sp4) (FrameSlots.readPair grant (by decide) sp4 back29 back30)) ?_
  have val := selected w s.regs.gpr[29] s.regs.gpr[30]
  have spEnd : (path1.out image w s.regs.gpr[29] s.regs.gpr[30]).sp = s.regs.SP_EL0 := (FrameSlots.move sp4 (by decide +kernel)).trans (FrameSlots.top _ _).symm
  refine Rest.finish good det (Layout.checkedRet l (i := 6) (by decide +kernel)) low link (by rw [val]; simp) fun t stop floats snap =>
    finish _ t _ _ stop floats ⟨snap.1, snap.2.1, snap.2.2.1.trans spEnd, trivial, snap.2.2.2.2⟩ ?_ ?_ ?_
  · rw [val, cut0, cut1]
    by_cases h : ys0 = ys1
    · rw [ite_eq_left (w0.mpr h), h, ite_eq_left rfl]; simp [reg]
    · rw [ite_eq_right (mt w0.mp h), ite_eq_right (by simpa using h)]; simp [reg]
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

#print axioms CertiFFI.Card.Tests.SameText.works
end CertiFFI.Card.Tests.SameText
end
