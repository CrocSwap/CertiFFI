/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Tests.JointClaim.HasChar.Code
import CertiFFI.Card.Entry.CallSafety.LibraryRest
import CertiFFI.Card.Tests.JointClaim.HasChar.Paths
import CertiFFI.Card.Entry.CallSafety.TransferOps
import CertiFFI.Card.Entry.CallSafety.CompareValue
/-! Our own example: `int has_char(const char *s, int c) { return strchr(s, c) != 0; }`. CONDITIONAL on `strchr`: assumed, not proved. -/
noncomputable section
namespace CertiFFI.Card.Tests.HasChar
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry.CallSafety.Claim.Library (Behind)
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open KitMem (InFootX)
set_option autoImplicit false

/-- The address in the 0x400898. 512 bytes of stack are the author's number. -/
def strchr : Assumption := { entry := .at_ 0x409040, room := 512, calls := [0x400898], says := .library .strchr }
/-- x0: a text that ends with a zero byte. w1: any number; only its lowest byte counts, as in C. -/
abbrev header : Header :=
  { code := fun _ => code, arrays := [⟨1, .reg 0, .upTo [(0, 0)] none, .read⟩], assumed := [strchr], free18 := true, kept := 18, answer := .bits 0 0 32 }
/-- 1 if the byte stands in the text. The zero byte at the end belongs to the contents, so for c = 0 the answer is always 1. -/
def value (x : header.Seen) (m : header.Held) : End header :=
  .returns ⟨if ((x.x 1).setWidth 32).setWidth 8 ∈ m.arrays.1 then 1#32 else 0#32, (), ⟨(), ((), ()), (), (), (), ()⟩, []⟩
/-- Which calls the claim is about: the text is not at address 0. C asks for that, and the contract of `strchr` does. -/
def allowed (x : header.Seen) (_ : header.Held) : Prop := x.x 0 ≠ 0#64
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open Steps.has_char

private theorem flags (w : StateSnap) :
    (path1.after3 image w).fl.getD 0#4 =
      FlagValue.arithmetic true w.g[0] 0#64 := by rfl

private theorem selected (w : StateSnap) (lo hi : BitVec 64) :
    (path1.out image w lo hi).g =
      ((w.g.setIfInBounds 0 (if w.g[0] ≠ 0#64 then 1#64 else 0#64)).setIfInBounds 29 lo).setIfInBounds 30 hi := by
  have g : (path1.after3 image w).g = w.g := by
    change w.g.setIfInBounds 31 _ = _
    ext j hj
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  have sel := CompareValue.cset (d := 0#4)
    (CompareValue.sub_ne (w := 64) (by decide) w.g[0] 0#64) (by decide) false
  change ((((path1.after3 image w).g.setIfInBounds 0
    (FlagValue.choose false true false 0#4 ((path1.after3 image w).fl.getD 0#4) 0#64 0#64)).setIfInBounds 29 lo).setIfInBounds 30 hi) = _
  rw [g, flags, sel]

private theorem found (p : BitVec 64) (c : BitVec 8) (xs : List (BitVec 8))
    (nz : p ≠ 0#64) (low : p.toNat + xs.length ≤ 2^55) :
    Library.C.firstAt p c xs ≠ 0#64 ↔ c ∈ xs := by
  unfold Library.C.firstAt
  cases e : xs.findIdx? (· == c) with
  | none =>
    have miss := List.findIdx?_eq_none_iff.mp e
    exact ⟨fun h => False.elim (h rfl), fun h => by simpa using miss c h⟩
  | some i =>
    obtain ⟨hi, hit, _⟩ := List.findIdx?_eq_some_iff_getElem.mp e
    have pos : p.toNat ≠ 0 := fun h => nz (BitVec.eq_of_toNat_eq h)
    constructor
    · intro _
      exact (beq_iff_eq.mp hit) ▸ List.getElem_mem hi
    · intro _ bad
      have zero : (p + BitVec.ofNat 64 i).toNat = 0 := congrArg BitVec.toNat bad
      rw [BitVec.toNat_add, BitVec.toNat_ofNat] at zero
      omega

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
  have own16 : ∀ q, Library.Stack 528 s q → InAreas (header.allAreas 0 s hid 528 m ++ header.errnoArea own) q := fun q h =>
    ⟨_, List.mem_append_left _ stackArea, h⟩
  have frameIn : ∀ q, InFootX (s.regs.SP_EL0 - BitVec.ofNat 64 16) 16 q → InAreas (header.allAreas 0 s hid 528 m ++ header.errnoArea own) q := fun q h =>
    own16 q (Library.frame_stack (F := 16) (room := 512) h)
  have wide : ∀ {p : BitVec 64} {n a : Nat}, CertiFFI.Card.Interrupt.SpanAt (InFootX (s.regs.SP_EL0 - BitVec.ofNat 64 16) 16) p n a →
      CertiFFI.Card.Interrupt.SpanAt (InAreas (header.allAreas 0 s hid 528 m ++ header.errnoArea own)) p n a := fun h => ⟨h.low, h.aligned, fun i hi => frameIn _ (h.covers i hi)⟩
  have libraryStack : ∀ q, own.whole q → ¬ Library.Stack 528 s q := fun q w h => away rfl _ stackArea q h w
  -- every end: the registers `g` and the memory `V` at the return
  have finish : ∀ (h : History) (t : State) (g : Vector (BitVec 64) 31) (V : Bytes), t.regs._PC = E.ret → Library.LowFloats s t → atState s g s.regs.SP_EL0 none V t →
      reg 32 g 0 = (if ((s.regs.gpr[1].setWidth 32).setWidth 8) ∈ m.arrays.1 then 1#32 else 0#32) → (∀ j (hj : j < 31), 19 ≤ j → g[j] = s.regs.gpr[j]) →
      (∀ q, ¬ own.whole q → ¬ Library.Stack 528 s q → V q = memory s q) →
      ((true = true → header.Follows 0 own E (exactly value) s m h) ∧ ∃ e, exactly value (header.seen s (header.replies own h)) m e ∧ (true = true → header.Arrives 0 E s t e) ∧
        header.Holds 0 s own m 528 (header.allAreas 0 s hid 528 m ++ header.errnoArea own) [] h t e) := by
    intro h t g V stop floats snap result kept others
    refine ⟨fun _ => follows_none rfl .., _, rfl, fun _ => ⟨stop, floats⟩, g, V, rfl, snap, ?_, by simp [AllPoint], result, nofun, trivial, trivial, ?_, trivial, ⟨trivial, trivial⟩, trivial, trivial, trivial, trivial⟩
    · exact fun j hj ge ne => kept j hj (by have : (18 : Nat) ≤ j := ge; omega)
    · exact fun q none notOwn => others q notOwn fun h => none _ (List.mem_append_left _ stackArea) rfl h
  refine Rest.ends (far := Assumption.far 0 own s strchr) (more := []) start (startSnap s) fun low link => ?_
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
  obtain ⟨ys0, cut0, nz0, area0⟩ := text_lent (L := own.whole) (room := 16 + 512) given0 ok clear0 fun i hi => away rfl _ textArea _ ⟨i, by show i < 1 * _; omega, rfl⟩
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
  -- bl strchr
  have at2 : site image 2 = 0 + BitVec.ofNat 64 0x400898 := by decide +kernel
  have at3 : 0 + BitVec.ofNat 64 0x400898 + 4#64 = site image 3 := by decide +kernel
  obtain ⟨there, _, assume⟩ := assume (show (0 + BitVec.ofNat 64 0x409040 : BitVec 64) ≠ 0#64 by decide)
  have old := Library.Site.of (library := [0 + BitVec.ofNat 64 0x409040]) (target := 0 + BitVec.ofNat 64 0x409040) (i := 2) l good (by decide +kernel) there (List.mem_cons_self ..) stack spB (by decide) (by decide) (by decide)
  rw [at2]
  have here2 : Layout.pc code.pc code.text 2 = 0 + BitVec.ofNat 64 0x400898 := by decide +kernel
  rw [show Layout.pc (header.code 0).pc (header.code 0).text 2 = 0 + BitVec.ofNat 64 0x400898 from here2] at old
  refine Rest.strchr (k := 0) (c := strchr.contract () header.caller 0 own []) (distance := 0x409040) good det (lasts rfl) starts
    (fun v came due owes => (assume .call 0x400898 (List.mem_singleton.mpr rfl) [] v came due owes nofun).1) ⟨⟨_, rfl, rfl, rfl, rfl, List.mem_singleton.mpr rfl⟩, old.row, old.resume, old.stack, old.below, old.level⟩
    nz0 (by rw [x0]; exact source_later area0 spB fun q _ n => far q n)
    (Says.Is.quiet (a := strchr) rfl () header.caller 0 own []) ?_
  intro v d w w0 behind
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
  · have low0 : s.regs.gpr[0].toNat + 1 * m.arrays.1.length ≤ 2^55 := given0.low
    rw [x0, x1, ← cut0] at w0
    have hit : w.g[0] ≠ 0#64 ↔ s.regs.gpr[1].setWidth 8 ∈ m.arrays.1 := by
      rw [w0]
      exact found _ _ _ ok (by simpa only [Nat.one_mul] using low0)
    rw [val, BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32)]
    by_cases h : s.regs.gpr[1].setWidth 8 ∈ m.arrays.1
    · rw [ite_eq_left (hit.mpr h), ite_eq_left h]; simp [reg]
    · rw [ite_eq_right (mt hit.mp h), ite_eq_right h]; simp [reg]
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

#print axioms CertiFFI.Card.Tests.HasChar.works
end CertiFFI.Card.Tests.HasChar
end
