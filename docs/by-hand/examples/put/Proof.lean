/- SPDX-License-Identifier: Apache-2.0 -/
/- CONDITIONAL on memcpy: assumed, not proved. `size_t put(char *to, const char *from, size_t n) { memcpy(to, from, n); return n; }`
9 instructions, a stack frame of 32 bytes. Chapter 13 of docs/by-hand/README.md. -/
module
public import OpenDoor.put
public import OpenDoor.put.Paths
public import CertiFFI.Card.Entry.CallSafety.LibraryByHand
public import CertiFFI.Card.Entry.CallSafety.TransferOps
@[expose] public noncomputable section
namespace OpenDoor.put
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Library
open IsaWitness.Release.Export.Entry.CallSafety.Claim.Library (Frame)
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open KitMem (InFootX)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open Steps.put

/-! ## 1. The statement -/
/-- The address in the BL, and the address of the BL. -/
abbrev memcpyPC : BitVec 64 := 0x10000100#64
abbrev callPC : BitVec 64 := Layout.pc code.pc code.text 4

/-- What the caller of `put` owes: x1 points to the bytes `xs`, x0 to as many bytes that may be written, x2 is their number, the two areas share no byte, and
neither lies in the `32 + room` bytes below the stack pointer. -/
structure Owes (room : Nat) (E : Env) (s : State) (xs : List (BitVec 8)) : Prop where
  count : s.regs.gpr[2].toNat = xs.length
  source : Library.Area (32 + room) s s.regs.gpr[1] xs
  dest : Space (32 + room) E s s.regs.gpr[0] xs.length
  apart : ∀ i < xs.length, ∀ j < xs.length, s.regs.gpr[0] + BitVec.ofNat 64 i ≠ s.regs.gpr[1] + BitVec.ofNat 64 j

/-- `put` returns `result n`, and the bytes at `to` are then `copied xs`. x19 to x30, the stack pointer and every byte outside the target and the 32 + room bytes below the stack pointer (its own frame and the stack of memcpy) are
as before. `room`: how many bytes below the stack pointer may be different when memcpy returns. How much stack it uses on the way is not said. -/
def Puts (result : BitVec 64 → BitVec 64) (copied : List (BitVec 8) → List (BitVec 8)) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State) (room : Nat), Called code [] plan E s <|
    room % 16 = 0 → AssumedAt Library.memcpy E room s memcpyPC [callPC] → StackGiven (32 + room) E s → ∀ xs, Owes room E s xs →
    EndedLibrary [memcpyPC] none plan E s (Frame 32 s) fun t =>
      ∃ g V, atState s g s.regs.SP_EL0 none V t ∧ g[0] = result s.regs.gpr[2] ∧ Kept 19 s g ∧
        (∀ i (h : i < (copied xs).length), V (s.regs.gpr[0] + BitVec.ofNat 64 i) = some (copied xs)[i]) ∧
        ∀ q, ¬ InFootX s.regs.gpr[0] xs.length q → ¬ Library.Stack (32 + room) s q → V q = memory s q

/-! ## 2. The proof -/
theorem result : Puts (fun n => n) (fun xs => xs) := by
  intro plan E s room l good det start part assume stack xs owes
  have grant := StackGiven.frame stack part (by decide)
  have small := StackGiven.small stack
  -- Instructions 0 to 3: stp x29, x30, [sp, #-32]!; mov x29, sp; str x19, [sp, #16]; mov x19, x2.
  have sp0 : (initial s).sp = (s.regs.SP_EL0 - BitVec.ofNat 64 32) + BitVec.ofNat 64 32 := FrameSlots.top _ _
  have loc0 : (initial s).sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩ = (s.regs.SP_EL0 - BitVec.ofNat 64 32) + BitVec.ofNat 64 0 :=
    FrameSlots.move sp0 (by decide +kernel)
  have acc0 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) loc0
  have stack0 : stackOK (initial s).sp 31 := FrameSlots.aligned grant 2 (by decide) sp0
  have sp1 : (path0.after1 image (initial s)).sp = (s.regs.SP_EL0 - BitVec.ofNat 64 32) + BitVec.ofNat 64 0 := loc0
  have loc2 : baseOf (path0.after1 image (initial s)).g (path0.after1 image (initial s)).sp 31 + BitVec.ofInt 64 16 =
      (s.regs.SP_EL0 - BitVec.ofNat 64 32) + BitVec.ofNat 64 16 := FrameSlots.move sp1 (by decide +kernel)
  have acc2 := FrameSlots.grantAt grant 16 8 8 (by decide) (by decide) (by decide) loc2
  have stack2 : stackOK (path0.after1 image (initial s)).sp 31 := FrameSlots.aligned grant 0 (by decide) sp1
  have at4 : site image 4 = callPC := by decide +kernel
  have here : Reached plan E (Frame 32 s) [memcpyPC] s (site image 4) (path0.out image (initial s)) := (Reached.start (plan := plan) (scope := Frame 32 s) (library := [memcpyPC]) start (startSnap s)).own
    (path0.body (img := image) l good det s (Frame 32 s) (initial s) acc0.1 stack0 acc0.2 acc2.1 acc2.2 stack2)
  -- What the snapshot at the BL holds.
  have write1 : ∀ j (hj : j < 31), j ≠ 29 → (path0.after1 image (initial s)).g[j] = s.regs.gpr[j] := by
    intro j hj ne
    change ((path0.after0 image (initial s)).g.setIfInBounds 29 _)[j] = _
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    rfl
  have write3 : (path0.out image (initial s)).g = (path0.after1 image (initial s)).g.setIfInBounds 19 s.regs.gpr[2] :=
    congrArg (fun z => (path0.after1 image (initial s)).g.setIfInBounds 19 z)
      ((show _ = (path0.after2 image (initial s)).g[2] from Transfer.copyX _ 2 19 (by decide)).trans (write1 2 (by decide) (by decide)))
  have regs : ∀ j (hj : j < 31), j ≠ 29 → j ≠ 19 → (path0.out image (initial s)).g[j] = s.regs.gpr[j] := by
    intro j hj a b
    rw [write3]
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact write1 j hj a
  have x0 := regs 0 (by decide) (by decide) (by decide)
  have x1 := regs 1 (by decide) (by decide) (by decide)
  have x2 := regs 2 (by decide) (by decide) (by decide)
  have x19 : (path0.out image (initial s)).g[19] = s.regs.gpr[2] := by rw [write3]; simp
  have spB : (path0.out image (initial s)).sp = s.regs.SP_EL0 - BitVec.ofNat 64 32 := sp1.trans (BitVec.add_zero _)
  -- The three saved registers are in the frame, and only the frame was written.
  have pair := FrameSlots.storePair (V := (initial s).V) ((Versions.storeReg (initial s).g 29 (by decide)).trans rfl) ((Versions.storeReg (initial s).g 30 (by decide)).trans rfl) loc0
  have keep19 := (Versions.storeReg (path0.after1 image (initial s)).g 19 (by decide)).trans (write1 19 (by decide) (by decide))
  have view1 : (path0.after1 image (initial s)).V = patch (initial s).V ((initial s).sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩) 16
      (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 29 (KitL1.onGpr (initial s).g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 30 (KitL1.onGpr (initial s).g))).extractLsb' (8 * j) 8) := rfl
  have view : (path0.out image (initial s)).V = patch (path0.after1 image (initial s)).V
      (baseOf (path0.after1 image (initial s)).g (path0.after1 image (initial s)).sp 31 + BitVec.ofInt 64 16) 8
      (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 19 (KitL1.onGpr (path0.after1 image (initial s)).g))).extractLsb' (8 * j) 8) := rfl
  have slot19 : Saved.Spill (path0.out image (initial s)).V ((s.regs.SP_EL0 - BitVec.ofNat 64 32) + BitVec.ofNat 64 16) 8 s.regs.gpr[19] := by
    rw [view]; exact FrameSlots.storeWord keep19 loc2
  have slot29 : Saved.Spill (path0.out image (initial s)).V ((s.regs.SP_EL0 - BitVec.ofNat 64 32) + BitVec.ofNat 64 0) 8 s.regs.gpr[29] := by
    rw [view, view1]; exact FrameSlots.carry pair.1 (by decide) (by decide) loc2 _
  have slot30 : Saved.Spill (path0.out image (initial s)).V ((s.regs.SP_EL0 - BitVec.ofNat 64 32) + BitVec.ofNat 64 8) 8 s.regs.gpr[30] := by
    rw [view, view1]; exact FrameSlots.carry pair.2 (by decide) (by decide) loc2 _
  have mem0 : Versions.Effect (initial s).V (initial s).V (s.regs.SP_EL0 - BitVec.ofNat 64 32) 32 := fun _ _ => rfl
  have mem : Versions.Effect (memory s) (path0.out image (initial s)).V (s.regs.SP_EL0 - BitVec.ofNat 64 32) 32 := by
    rw [view, view1]; exact FrameSlots.effect (FrameSlots.effect mem0 (by decide) (by decide) loc0 _) (by decide) (by decide) loc2 _
  have far := outside_frame (room := room) mem
  -- Instruction 4: bl memcpy.
  have at5 : callPC + 4#64 = site image 5 := by decide +kernel
  rw [at4] at here
  have site4 := Site.of (library := [memcpyPC]) (target := memcpyPC) (i := 4) l good (by decide +kernel) assume.1 (List.mem_cons_self ..) stack spB (by decide) (by decide) part
  obtain ⟨w, w0, copied, behind, there⟩ := Reached.memcpy good det (List.mem_cons_self ..) site4 here (xs := xs) assume (by rw [x2]; exact owes.count)
    (by rw [x1]; exact owes.source |> fun a => Source.ofEntry a spB far) (by rw [x0]; exact owes.dest |> fun a => Target.ofEntry a spB) (by rw [x0, x1]; exact owes.apart)
  rw [at5] at there
  replace copied : ∀ i (h : i < xs.length), w.V (s.regs.gpr[0] + BitVec.ofNat 64 i) = some xs[i] := fun i h => by rw [← x0]; exact copied i h
  replace behind : Behind room (path0.out image (initial s)) (InFootX s.regs.gpr[0] xs.length) w := by rw [← x0]; exact behind
  have clear : ∀ q, InFootX s.regs.gpr[0] xs.length q → ¬ Frame 32 s q := by
    rintro _ ⟨i, hi, rfl⟩ bad
    exact owes.dest.clear i hi (frame_stack bad)
  have back19 := behind.slot spB small clear (by decide) slot19
  have back29 := behind.slot spB small clear (by decide) slot29
  have back30 := behind.slot spB small clear (by decide) slot30
  -- Instructions 5 to 8: mov x0, x19; ldr x19, [sp, #16]; ldp x29, x30, [sp], #32; ret.
  have sp5 : (path1.after5 image w).sp = (s.regs.SP_EL0 - BitVec.ofNat 64 32) + BitVec.ofNat 64 0 := (behind.sp.trans spB).trans (BitVec.add_zero _).symm
  have loc6 : baseOf (path1.after5 image w).g (path1.after5 image w).sp 31 + BitVec.ofInt 64 16 = (s.regs.SP_EL0 - BitVec.ofNat 64 32) + BitVec.ofNat 64 16 :=
    FrameSlots.move sp5 (by decide +kernel)
  have acc6 := FrameSlots.grantAt grant 16 8 8 (by decide) (by decide) (by decide) loc6
  have acc7 := FrameSlots.grantAt grant 0 16 8 (by decide) (by decide) (by decide) sp5
  have aligned := FrameSlots.aligned grant 0 (by decide) sp5
  have last := there.own (path1.body (img := image) l good det s (Frame 32 s) w s.regs.gpr[19] s.regs.gpr[29] s.regs.gpr[30] acc6.1 (FrameSlots.readWord grant (by decide) loc6 back19)
    aligned acc7.1 aligned (FrameSlots.readPair grant (by decide) sp5 back29 back30))
  have value : (path1.out image w s.regs.gpr[19] s.regs.gpr[29] s.regs.gpr[30]).g =
      (((w.g.setIfInBounds 0 s.regs.gpr[2]).setIfInBounds 19 s.regs.gpr[19]).setIfInBounds 29 s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30] := by
    have a : (path1.after5 image w).g = w.g.setIfInBounds 0 s.regs.gpr[2] := congrArg (fun z => w.g.setIfInBounds 0 z)
      ((show _ = w.g[19] from Transfer.copyX _ 19 0 (by decide)).trans ((behind.saved 19 (by decide) (by decide) (by decide)).trans x19))
    change (((path1.after5 image w).g.setIfInBounds 19 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth s.regs.gpr[19]))).setIfInBounds 29 _).setIfInBounds 30 _ = _
    rw [a, Transfer.loadX]
  have spEnd : (path1.out image w s.regs.gpr[19] s.regs.gpr[29] s.regs.gpr[30]).sp = s.regs.SP_EL0 :=
    (FrameSlots.move sp5 (by decide +kernel)).trans (FrameSlots.top _ _).symm
  refine last.finish good det (Layout.checkedRet l (i := 8) (by decide +kernel)) (by rw [value]; simp) fun t h =>
    ⟨_, _, ⟨h.1, h.2.1, h.2.2.1.trans spEnd, trivial, h.2.2.2.2⟩, by rw [value]; simp, ?_, copied, ?_⟩
  · intro j hj ge
    rw [value]
    by_cases e30 : j = 30
    · subst e30; simp
    by_cases e29 : j = 29
    · subst e29; simp
    by_cases e19 : j = 19
    · subst e19; simp
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact (behind.saved j hj ge e30).trans (regs j hj e29 e19)
  · intro q no lent
    exact (behind.same q no fun h => lent (lent_in spB h)).trans (far q lent)

end OpenDoor.put
end
