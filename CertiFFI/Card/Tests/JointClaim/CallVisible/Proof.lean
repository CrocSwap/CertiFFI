/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Entry.CallSafety.LibraryByHand
import CertiFFI.Card.Entry.CallSafety.JointClaimLand
import CertiFFI.Card.Tests.JointClaim.CallVisible.Code
import CertiFFI.Card.Tests.JointClaim.CallVisible.Paths
import CertiFFI.Card.Entry.CallSafety.JointClaimStub
import CertiFFI.Card.Tests.JointClaim.CallVisible.TwiceCode
import CertiFFI.Card.Tests.JointClaim.CallVisible.TwicePaths
import CertiFFI.Card.Tests.JointClaim.CallVisible.StubCode
import CertiFFI.Card.Tests.JointClaim.CallVisible.StubPaths
import CertiFFI.Card.Entry.CallSafety.AnywhereConstants
import CertiFFI.Card.Entry.CallSafety.MemoryValues
import CertiFFI.Card.Entry.CallSafety.Return
import CertiFFI.Card.Entry.CallSafety.TransferOps
import CertiFFI.Card.Entry.CallSafety.LoopScalar
/-! `return twice(x) + 1;`, where the code calls `twice` of the same file through the linker's stub. -/
noncomputable section
namespace CertiFFI.Card.Tests.CallVisible.More
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open KitMem (InFootX)
set_option autoImplicit false

/-- The loader writes the address of `twice` (0x630 in the file) into 0x1ffc0. The stub loads it from there and jumps to it. -/
abbrev header : Header := { code := code, reaches := fun base => [CertiFFI.Card.Tests.CallVisible.TwiceStub.code base, CertiFFI.Card.Tests.CallVisible.Twice.code base], links := [(0x1ffc0, 0x630)], lands := [0x630], free18 := true, kept := 18, answer := .bits 0 0 64 }
def value (x : header.Seen) (_ : header.Held) : End header := .returns ⟨x.x 0 + x.x 0 + 1#64, (), ⟨(), (), (), (), (), ()⟩, []⟩
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open Steps.more
theorem works (base : BitVec 64) (page4 : base.toNat % 4096 = 0) (_low54 : base.toNat < 2^54) : WorksJoint header () base (fun _ _ => True) (fun _ _ => 16) none (exactly value) := by
  refine ⟨nofun, ?_⟩
  intro plan E s loaded good det start own hid m hs prem
  obtain ⟨l, stub, known⟩ := loaded
  obtain ⟨_, _, _, ⟨file, _, _⟩, _, lent, apart, _, _, _, landing⟩ := prem
  have stack : StackGiven (16 + 0) E s := lent (show (16 : Nat) ≠ 0 by decide)
  have grant := Library.StackGiven.frame stack (by decide) (by decide)
  have stackArea : (⟨true, below s 16, 16⟩ : Area) ∈ header.allAreas base s hid 16 m := List.mem_cons_self ..
  have wide : ∀ {p : BitVec 64} {n a : Nat}, CertiFFI.Card.Interrupt.SpanAt (InFootX (s.regs.SP_EL0 - BitVec.ofNat 64 16) 16) p n a →
      CertiFFI.Card.Interrupt.SpanAt (InAreas (header.allAreas base s hid 16 m ++ header.errnoArea own)) p n a := fun h =>
    ⟨h.low, h.aligned, fun i hi => ⟨_, List.mem_append_left _ stackArea, h.covers i hi⟩⟩
  refine Rest.ends_land (fars := []) (place := base + BitVec.ofNat 64 0x630) (more := []) start (startSnap s) fun low link => ?_
  -- stp x29, x30, [sp, #-16]!; mov x29, sp
  have sp0 : (initial s).sp = (s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 16 := FrameSlots.top _ _
  have loc0 : (initial s).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩ = (s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 0 := FrameSlots.move sp0 (by decide +kernel)
  have acc0 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) loc0
  refine Rest.own (path0.body (img := image base) l good det s _ (initial s) (wide acc0.1) (FrameSlots.aligned grant 1 (by decide) sp0) acc0.2) ?_
  let a : StateSnap := path0.out (image base) (initial s)
  have regsA : ∀ j (hj : j < 31), j ≠ 29 → a.g[j] = s.regs.gpr[j] := by
    intro j hj ne
    change (s.regs.gpr.setIfInBounds 29 _)[j] = _
    rw [Vector.getElem_setIfInBounds_ne _ (by omega)]
  have spA : a.sp = s.regs.SP_EL0 - BitVec.ofNat 64 16 := Eq.trans (show _ = _ from loc0) (BitVec.add_zero _)
  have pair := FrameSlots.storePair (V := (initial s).V) (Versions.storeReg (initial s).g 29 (by decide)) (Versions.storeReg (initial s).g 30 (by decide)) loc0
  have slot29 : Saved.Spill a.V ((s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 0) 8 s.regs.gpr[29] := pair.1
  have slot30 : Saved.Spill a.V ((s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 8) 8 s.regs.gpr[30] := pair.2
  have view : a.V = patch (initial s).V ((initial s).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16
      (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 29 (KitL1.onGpr (initial s).g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 30 (KitL1.onGpr (initial s).g))).extractLsb' (8 * j) 8) := rfl
  have mem : Versions.Effect (memory s) a.V (s.regs.SP_EL0 - BitVec.ofNat 64 16) 16 := by
    rw [view]; exact FrameSlots.effect (V := (initial s).V) (fun _ _ => rfl) (by decide) (by decide) loc0 _
  have far := Library.outside_frame (room := 0) mem
  -- bl twice_stub, then the four linker instructions
  let k : Stub := ⟨0x510, 0x1ffc0, 0x630, 3, 7, 504⟩
  have ready : k.Ready plan E header base s := by
    refine ⟨stub, by decide +kernel, page4, file, .head _, .head _, landing, ?_⟩
    simpa [Stub.target, k, Layout.pc, CertiFFI.Card.Tests.CallVisible.Twice.code, CertiFFI.Card.Tests.CallVisible.Twice.listing] using known.fetch (i := 0) (show 0 < 2 by decide)
  have l : Loaded (image base) plan E := l
  have row : Return.CallRow plan E (site (image base) 2) (k.site base 0) := by
    refine Return.CallRow.ofListing (i := 2) (imm := 67108786) good (l.valid 2 (by decide)) rfl (l.code 2 (by decide)) (l.planAt 2 (by decide)) (by decide +kernel) ?_ (ready.loaded.fetch (i := 0) (show 0 < 4 by decide))
    simp only [Table.destination, site, Stub.site, Layout.pc, image, k, BitVec.add_assoc]
    exact congrArg (base + ·) (by decide +kernel)
  have same : k.Untouched base s a.V := by
    rintro q ⟨i, hi, rfl⟩
    refine mem _ ?_
    rcases apart 0 1 (Nat.succ_pos _) (Nat.succ_lt_succ (Nat.succ_pos _)) (by decide) with h | h | h | h
    · exact absurd h.1 (by simp [Header.allAreas])
    · exact h i hi
    · exact absurd h.1 (by simp)
    · exact absurd h (by simp)
  refine Rest.callStub (hid := hid) (n := 16) (m := m) (extra := header.errnoArea own) (a := a) good det ready row same fun g regsB lr => ?_
  have lrB : g[30] = site (image base) 3 := lr.trans (by simp [Layout.pc, BitVec.add_assoc])
  let b : StateSnap := ⟨g, a.sp, none, a.V⟩
  have aim : k.target base = CertiFFI.Card.Tests.CallVisible.Twice.Steps.twice.site (CertiFFI.Card.Tests.CallVisible.Twice.image base) 0 := by
    simp [Stub.target, k, Layout.pc, CertiFFI.Card.Tests.CallVisible.Twice.image, CertiFFI.Card.Tests.CallVisible.Twice.Steps.twice.listing]
  rw [aim]
  -- twice: add x0, x0, x0; ret
  refine Rest.own (CertiFFI.Card.Tests.CallVisible.Twice.Steps.twice.path0.body (img := CertiFFI.Card.Tests.CallVisible.Twice.image base) known good det s _ b) ?_
  let c : StateSnap := CertiFFI.Card.Tests.CallVisible.Twice.Steps.twice.path0.out (CertiFFI.Card.Tests.CallVisible.Twice.image base) b
  have regsC : ∀ j (hj : j < 31), j ≠ 0 → c.g[j] = b.g[j] := by
    intro j hj ne
    change (b.g.setIfInBounds 0 _)[j] = _
    exact Vector.getElem_setIfInBounds_ne _ (by omega)
  have x0 : c.g[0] = s.regs.gpr[0] + s.regs.gpr[0] := by
    change (b.g.setIfInBounds 0 (AddSubShift.result false false (⟨1, 0, 0, 0, 0, 0⟩ : AddSubShift.Fields) (KitL1.onGpr b.g)).1)[0] = _
    have zero : b.g[(0#5 : BitVec 5).toNat] = s.regs.gpr[0] := (regsB 0 (by decide) (by decide) (by decide) (by decide)).trans (regsA 0 (by decide) (by decide))
    rw [Vector.getElem_setIfInBounds_self]
    refine (Scalar.addLslX b.g 0#5 0#5 0#5 0#6 (by decide) (by decide)).trans ?_
    rw [zero]
    exact congrArg (s.regs.gpr[0] + ·) (BitVec.shiftLeft_zero _)
  refine Rest.retOwn (target := site (image base) 3) good det (Layout.checkedRet known (i := 1) (by decide +kernel)) ⟨_, l.code 3 (show 3 < 6 by decide)⟩ ((regsC 30 (by decide) (by decide)).trans lrB) ?_
  change Rest plan E _ _ _ s [] (site (image base) 3) c _
  -- add x0, x0, #1; ldp x29, x30, [sp], #16; ret
  have sp4 : (path1.after3 (image base) c).sp = (s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 0 := (show _ = _ from spA).trans (BitVec.add_zero _).symm
  have acc5 := FrameSlots.grantAt grant 0 16 8 (by decide) (by decide) (by decide) sp4
  refine Rest.own (path1.body (img := image base) l good det s _ c s.regs.gpr[29] s.regs.gpr[30] (wide acc5.1) (FrameSlots.aligned grant 0 (by decide) sp4) (FrameSlots.readPair grant (by decide) sp4 slot29 slot30)) ?_
  have val : (path1.out (image base) c s.regs.gpr[29] s.regs.gpr[30]).g = ((c.g.setIfInBounds 0 (s.regs.gpr[0] + s.regs.gpr[0] + 1#64)).setIfInBounds 29 s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30] := by
    have sum : (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 0, 0, 1, 0⟩ : AddSubImm.Fields) (snapRegs (site (image base) 3) c.g c.sp 0#4)).1 = s.regs.gpr[0] + s.regs.gpr[0] + 1#64 := by
      refine (Transfer.addImm c.g (site (image base) 3) c.sp 0#5 0#5 1#12 (by decide)).trans ?_
      rw [show c.g[(0#5 : BitVec 5).toNat] = s.regs.gpr[0] + s.regs.gpr[0] from x0]
      rfl
    exact congrArg (fun x => ((c.g.setIfInBounds 0 x).setIfInBounds 29 s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30]) sum
  have spEnd : (path1.out (image base) c s.regs.gpr[29] s.regs.gpr[30]).sp = s.regs.SP_EL0 := (FrameSlots.move sp4 (by decide +kernel)).trans (FrameSlots.top _ _).symm
  refine Rest.finish good det (Layout.checkedRet l (i := 5) (by decide +kernel)) low link (by rw [val]; simp) fun t stop floats snap => ?_
  refine ⟨fun _ => follows_none rfl .., _, rfl, fun _ => ⟨stop, floats⟩, _, _, rfl, ⟨snap.1, snap.2.1, snap.2.2.1.trans spEnd, trivial, snap.2.2.2.2⟩, ?_, by simp [AllPoint], ?_, nofun, trivial, trivial, ?_, trivial, trivial, trivial, trivial, trivial, trivial⟩
  · intro j hj ge _
    have ge : (18 : Nat) ≤ j := ge
    rw [val]
    by_cases e30 : j = 30
    · subst e30; simp
    by_cases e29 : j = 29
    · subst e29; simp
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact (regsC j hj (by omega)).trans ((regsB j hj e30 (by omega) (by omega)).trans (regsA j hj e29))
  · show reg 64 _ 0 = arg 64 s 0 + arg 64 s 0 + 1#64
    rw [val]
    simp [reg, arg]
  · exact fun q none => far q fun h => none _ (List.mem_append_left _ stackArea) rfl h

end CertiFFI.Card.Tests.CallVisible.More
end
