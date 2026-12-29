/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Tests.JointClaim.JumpSize.Code
import CertiFFI.Card.Entry.CallSafety.LibraryRest
import CertiFFI.Card.Entry.CallSafety.JointClaimLand
import CertiFFI.Card.Tests.JointClaim.JumpSize.Paths
import CertiFFI.Card.Entry.CallSafety.TransferOps
import CertiFFI.Card.Entry.CallSafety.CompareValue
/-! Our own example for version 8, `jump_size` (jump_size.c): `adr x16, 1f; br x16` lands in our own code, then comes the call of a function that Lean does not know, then the return. It computes `s ? strlen(s) + 1 : 0`. The premise `Header.landing`:
the page of instruction 5 is not guarded; the program file has no BTI mark. CONDITIONAL on what stands at 0x10000850, `length`, which goes on to `strlen`. -/
noncomputable section
namespace CertiFFI.Card.Tests.JumpSize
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
/-- The address in the BL at 0x1000080c: `length`, one jump to `strlen`. The assumption covers all that runs from there to the return. 512 bytes of stack are the author's number. -/
def strlen : Assumption := { entry := .at_ 0x10000850, room := 512, calls := [0x1000080c], says := .library .strlen }
/-- x0: a text that ends with a zero byte, or NULL. -/
abbrev header : Header :=
  { code := fun _ => code, arrays := [⟨1, .reg 0, .upTo [(0, 0)] none, .read⟩], nullable := [0], lands := [0x10000804], assumed := [strlen], free18 := true, kept := 18, answer := .bits 0 0 64 }
/-- The contents are `[]` at NULL; otherwise their last byte is the zero at the end, and it counts. -/
def value (_ : header.Seen) (m : header.Held) : End header :=
  .returns ⟨BitVec.ofNat 64 m.arrays.1.length, (), ⟨(), ((), ()), (), (), (), ()⟩, []⟩
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open Steps.jump_size

/-- `adr x16, 1f`: the address of instruction 5. -/
theorem adr16 (g : Vector (BitVec 64) 31) (sp : BitVec 64) :
    IsaWitness.Release.Export.KitL1.addrRelU false (AddressRelative.Adr.operands (⟨0, 4, 16⟩)) (snapRegs (site image 1) g sp 0#4) = site image 5 := by
  change site image 1 + AddressRelative.displacement false _ = _
  decide +kernel
theorem works : WorksJoint header ((), ()) 0 (fun _ _ => True) (fun _ _ => 528) none (exactly value) := by
  refine ⟨nofun, ?_⟩
  intro plan E s l good det start own hid m hs prem
  obtain ⟨_, ⟨assume, _⟩, _, ⟨_, _, _, _, _, _, text, _⟩, _, lent, apart, library, away, _, landing⟩ := prem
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
  refine Rest.ends_land (fars := [Assumption.far 0 own s strlen]) (place := 0 + BitVec.ofNat 64 0x10000804) (more := []) start (startSnap s) fun low link => ?_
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
    refine Rest.finish good det (Layout.checkedRet l (i := 4) (by decide +kernel)) low link (by rw [val]; simp) fun t stop floats snap => finish _ t _ _ stop floats snap ?_ ?_ fun _ _ _ => rfl
    · rw [val, none]; simp [reg]
    · intro j hj ge
      rw [val]
      simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  · -- a text: cbz not taken; adr x16, 1f; br x16; 1: stp x29, x30, [sp, #-16]!; mov x29, sp; bl strlen; add x0, x0, #1; ldp x29, x30, [sp], #16; ret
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
    refine Rest.own (path1.body (img := image) l good det s _ (initial s) guard0) ?_
    -- br x16: lands at instruction 5
    let j0 : StateSnap := { path1.out image (initial s) with fl := none }
    have regs0 : ∀ j (hj : j < 31), j ≠ 16 → j0.g[j] = s.regs.gpr[j] := by
      intro j hj ne
      change (s.regs.gpr.setIfInBounds 16 _)[j] = _
      exact Vector.getElem_setIfInBounds_ne _ (by omega)
    have aim : site image 5 = 0 + BitVec.ofNat 64 0x10000804 := by decide +kernel
    have x16 : (path1.out image (initial s)).g[16] = site image 5 := by
      change (s.regs.gpr.setIfInBounds 16 _)[16] = _
      rw [Vector.getElem_setIfInBounds_self]
      exact adr16 _ _
    have named : site image 5 ∈ [0 + BitVec.ofNat 64 0x10000804] := by rw [aim]; exact List.mem_cons_self ..
    have page := landing 0x10000804 (List.mem_cons_self ..)
    rw [← aim] at page
    refine Rest.landBr (rn := 16#5) good det (l.code 2 (by decide)) (l.planAt 2 (by decide)) ⟨_, l.code 5 (by decide)⟩ (by decide) x16 named page ?_
    change Rest plan E _ _ _ s [] (site image 5) j0 _
    have sp0 : j0.sp = (s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 16 := FrameSlots.top _ _
    have loc1 : j0.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩ = (s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 0 := FrameSlots.move sp0 (by decide +kernel)
    have acc1 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) loc1
    refine Rest.own (path3.body (img := image) l good det s _ j0 (wide acc1.1) (FrameSlots.aligned grant 1 (by decide) sp0) acc1.2) ?_
    have regs : ∀ j (hj : j < 31), j ≠ 29 → j ≠ 16 → (path3.out image j0).g[j] = s.regs.gpr[j] := by
      intro j hj ne ne16
      change (j0.g.setIfInBounds 29 _)[j] = _
      rw [Vector.getElem_setIfInBounds_ne _ (by omega)]
      exact regs0 j hj ne16
    have x0 : (path3.out image j0).g[0] = s.regs.gpr[0] := regs 0 (by decide) (by decide) (by decide)
    have spB : (path3.out image j0).sp = s.regs.SP_EL0 - BitVec.ofNat 64 16 := Eq.trans (show _ = _ from loc1) (BitVec.add_zero _)
    have pair := FrameSlots.storePair (V := j0.V) ((Versions.storeReg j0.g 29 (by decide)).trans (regs0 29 (by decide) (by decide))) ((Versions.storeReg j0.g 30 (by decide)).trans (regs0 30 (by decide) (by decide))) loc1
    have slot29 : Saved.Spill (path3.out image j0).V ((s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 0) 8 s.regs.gpr[29] := pair.1
    have slot30 : Saved.Spill (path3.out image j0).V ((s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 8) 8 s.regs.gpr[30] := pair.2
    have view1 : (path3.out image j0).V = patch j0.V (j0.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16
        (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 29 (KitL1.onGpr j0.g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 30 (KitL1.onGpr j0.g))).extractLsb' (8 * j) 8) := rfl
    have mem : Versions.Effect (memory s) (path3.out image j0).V (s.regs.SP_EL0 - BitVec.ofNat 64 16) 16 := by
      rw [view1]; exact FrameSlots.effect (V := j0.V) (fun _ _ => rfl) (by decide) (by decide) loc1 _
    have far := Library.outside_frame (room := 512) mem
    -- bl strlen
    have at7 : site image 7 = 0 + BitVec.ofNat 64 0x1000080c := by decide +kernel
    have at8 : 0 + BitVec.ofNat 64 0x1000080c + 4#64 = site image 8 := by decide +kernel
    obtain ⟨there, _, assume⟩ := assume (show (0 + BitVec.ofNat 64 0x10000850 : BitVec 64) ≠ 0#64 by decide)
    have old := Library.Site.of (library := [0 + BitVec.ofNat 64 0x10000850]) (target := 0 + BitVec.ofNat 64 0x10000850) (i := 7) l good (by decide +kernel) there (List.mem_cons_self ..) stack spB (by decide) (by decide) (by decide)
    rw [at7]
    have here7 : Layout.pc code.pc code.text 7 = 0 + BitVec.ofNat 64 0x1000080c := by decide +kernel
    rw [show Layout.pc (header.code 0).pc (header.code 0).text 7 = 0 + BitVec.ofNat 64 0x1000080c from here7] at old
    refine Rest.strlen (k := 0) (c := strlen.contract () header.caller 0 own []) (distance := 0x10000850) good det (lasts rfl) starts
      (fun v came due owes => (assume .call 0x1000080c (List.mem_singleton.mpr rfl) [] v came due owes nofun).1) ⟨⟨_, rfl, rfl, rfl, rfl, List.mem_singleton.mpr rfl⟩, old.row, old.resume, old.stack, old.below, old.level⟩ nz (by rw [x0]; exact source_later area spB fun q _ n => far q n) (Says.Is.quiet (a := strlen) rfl () header.caller 0 own []) ?_
    intro v d w w0 behind
    rw [at8]
    have errnoClear : ∀ q, own.whole q → ¬ IsaWitness.Release.Export.Entry.CallSafety.Claim.Library.Frame 16 s q := fun q o f => libraryStack q o (Library.frame_stack (room := 512) f)
    have back29 := behind.slot spB small errnoClear (by decide) slot29
    have back30 := behind.slot spB small errnoClear (by decide) slot30
    -- add x0, x0, #1; ldp x29, x30, [sp], #16; ret
    have sp4 : (path4.after8 image w).sp = (s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 0 := (behind.sp.trans spB).trans (BitVec.add_zero _).symm
    have acc5 := FrameSlots.grantAt grant 0 16 8 (by decide) (by decide) (by decide) sp4
    refine Rest.own (path4.body (img := image) l good det s _ w s.regs.gpr[29] s.regs.gpr[30] (wide acc5.1) (FrameSlots.aligned grant 0 (by decide) sp4) (FrameSlots.readPair grant (by decide) sp4 back29 back30)) ?_
    have val : (path4.out image w s.regs.gpr[29] s.regs.gpr[30]).g = ((w.g.setIfInBounds 0 (BitVec.ofNat 64 (ys.length + 1))).setIfInBounds 29 s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30] := by
      have sum : (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 0, 0, 1, 0⟩ : AddSubImm.Fields) (snapRegs (site image 8) w.g w.sp 0#4)).1 = BitVec.ofNat 64 (ys.length + 1) := by
        refine (Transfer.addImm w.g (site image 8) w.sp 0#5 0#5 1#12 (by decide)).trans ?_
        rw [show w.g[(0#5 : BitVec 5).toNat] = BitVec.ofNat 64 ys.length from w0, BitVec.ofNat_add]
        rfl
      exact congrArg (fun x => ((w.g.setIfInBounds 0 x).setIfInBounds 29 s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30]) sum
    have spEnd : (path4.out image w s.regs.gpr[29] s.regs.gpr[30]).sp = s.regs.SP_EL0 := (FrameSlots.move sp4 (by decide +kernel)).trans (FrameSlots.top _ _).symm
    refine Rest.finish good det (Layout.checkedRet l (i := 10) (by decide +kernel)) low link (by rw [val]; simp) fun t stop floats snap =>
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
      exact (behind.saved j hj ge e30).trans (regs j hj e29 (by omega))
    · intro q notOwn noS
      exact (behind.same q notOwn fun h => noS (Library.lent_in (F := 16) spB h)).trans (far q noS)

end CertiFFI.Card.Tests.JumpSize
end
