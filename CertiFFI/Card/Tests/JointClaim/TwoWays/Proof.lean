/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.TwoWays.Statement
import CertiFFI.Card.Entry.CallSafety.JointClaimRules
/-! The proof for `two_ways`: each call is taken over the description that belongs to its place. -/
noncomputable section
namespace CertiFFI.Card.Tests.TwoWays
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open KitMem (InFootX Untagged)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open Steps.two_ways

/-- `mov w0, #1` and `mov w0, #2`. -/
theorem mov1 (g : Vector (BitVec 64) 31) : KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 1, 0⟩ : MoveWide.Fields) g = 1#64 := by
  unfold KitL1.moveWideG MoveWide.moveResult
  simp only [show ((0 : BitVec 1) = 1#1) ↔ False by decide, show (ArmFull.MoveWideOp.MoveWideOp_Z == ArmFull.MoveWideOp.MoveWideOp_N) = true ↔ False by decide, show (ArmFull.MoveWideOp.MoveWideOp_Z == ArmFull.MoveWideOp.MoveWideOp_K) = true ↔ False by decide, ↓reduceIte]; decide
theorem mov2 (g : Vector (BitVec 64) 31) : KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 2, 0⟩ : MoveWide.Fields) g = 2#64 := by
  unfold KitL1.moveWideG MoveWide.moveResult
  simp only [show ((0 : BitVec 1) = 1#1) ↔ False by decide, show (ArmFull.MoveWideOp.MoveWideOp_Z == ArmFull.MoveWideOp.MoveWideOp_N) = true ↔ False by decide, show (ArmFull.MoveWideOp.MoveWideOp_Z == ArmFull.MoveWideOp.MoveWideOp_K) = true ↔ False by decide, ↓reduceIte]; decide
/-- The description of `n` finds its call: w0 holds `n`. -/
theorem finds {n : BitVec 32} {E : Env} {v : State} {own : Own} {h : History} (x0 : v.regs.gpr[0].extractLsb' 0 32 = n) :
    (says n).Finds 0 own h E v ⟨(), (), (), (), (), (), ()⟩ := ⟨trivial, trivial, trivial, trivial, trivial, x0⟩
theorem owes {n : BitVec 32} {p : Nat} {E : Env} {v : State} {own : Own} {h : History} (x0 : v.regs.gpr[0].extractLsb' 0 32 = n) :
    ((tenfold n p).contract (model n) header.caller 0 own h).Owes 512 E v := by
  refine ⟨⟨?_, nofun, _, finds x0, ?_, nofun⟩, trivial⟩
  · intro w m
    cases List.mem_singleton.mp m
    simp [RegBits.ok, Ranges.has]
  · intro i j _ hj lt
    have : j < 1 := hj
    omega
theorem changes {n : BitVec 32} {p : Nat} {v : State} {own : Own} {h : History} (q : BitVec 64) : ¬ ((tenfold n p).contract (model n) header.caller 0 own h).Changes v q := by
  rintro ((⟨no, _⟩ | ⟨_, _, _, a, ha, _⟩) | no)
  · cases no
  · cases ha
  · exact no
theorem gives {n : BitVec 32} {p : Nat} {v d : State} {own : Own} {h : History} {E : Env} (x0 : v.regs.gpr[0].extractLsb' 0 32 = n)
    (g : ((tenfold n p).contract (model n) header.caller 0 own h).Gives v d) : reg 32 d.regs.gpr 0 = 10#32 * n := by
  obtain ⟨out, eq, result, _⟩ := g.1.2 E _ (finds x0)
  change out = answer n at eq
  subst out
  exact result

theorem works : WorksJoint header models 0 (fun _ _ => True) (fun _ _ => 528) none (exactly value) := by
  refine ⟨nofun, ?_⟩
  intro plan E s l good det start own hid m hs prem
  obtain ⟨_, ⟨assume1, assume2, _⟩, _, _, _, lent, _⟩ := prem
  have stack : StackGiven (16 + 512) E s := lent (show (528 : Nat) ≠ 0 by decide)
  have grant := Library.StackGiven.frame stack (by decide) (by decide)
  have small := Library.StackGiven.small stack
  have stackArea : (⟨true, below s 528, 528⟩ : Area) ∈ header.allAreas 0 s hid 528 m := List.mem_cons_self ..
  have wide : ∀ {p : BitVec 64} {n a : Nat}, CertiFFI.Card.Interrupt.SpanAt (InFootX (s.regs.SP_EL0 - BitVec.ofNat 64 16) 16) p n a →
      CertiFFI.Card.Interrupt.SpanAt (InAreas (header.allAreas 0 s hid 528 m ++ header.errnoArea own)) p n a := fun h =>
    ⟨h.low, h.aligned, fun i hi => ⟨_, List.mem_append_left _ stackArea, Library.frame_stack (F := 16) (room := 512) (h.covers i hi)⟩⟩
  refine Rest.ends (far := Assumption.far 0 own s (tenfold 1 0x100007fc)) (more := [Assumption.far 0 own s (tenfold 2 0x10000804)]) start (startSnap s) fun low link => ?_
  have sp0 : (initial s).sp = (s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 16 := FrameSlots.top _ _
  have loc1 : (initial s).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩ = (s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 0 := FrameSlots.move sp0 (by decide +kernel)
  have acc1 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) loc1
  -- stp x29, x30, [sp, #-16]!; mov x29, sp; mov w0, #1
  refine Rest.own (path0.body (img := image) l good det s _ (initial s) (wide acc1.1) (FrameSlots.aligned grant 1 (by decide) sp0) acc1.2) ?_
  let a : StateSnap := path0.out image (initial s)
  have regsA : ∀ j (hj : j < 31), j ≠ 29 → j ≠ 0 → a.g[j] = s.regs.gpr[j] := by
    intro j hj ne ne0
    change ((s.regs.gpr.setIfInBounds 29 _).setIfInBounds 0 _)[j] = _
    rw [Vector.getElem_setIfInBounds_ne _ (by omega), Vector.getElem_setIfInBounds_ne _ (by omega)]
  have a0 : a.g[0].extractLsb' 0 32 = 1#32 := by
    change ((((path0.after1 image (initial s)).g).setIfInBounds 0 (KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 1, 0⟩ : MoveWide.Fields) _))[0]).extractLsb' 0 32 = _
    rw [Vector.getElem_setIfInBounds_self, mov1]; decide
  have spA : a.sp = s.regs.SP_EL0 - BitVec.ofNat 64 16 := Eq.trans (show _ = _ from loc1) (BitVec.add_zero _)
  have pair := FrameSlots.storePair (V := (initial s).V) (Versions.storeReg (initial s).g 29 (by decide)) (Versions.storeReg (initial s).g 30 (by decide)) loc1
  have slot29 : Saved.Spill a.V ((s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 0) 8 s.regs.gpr[29] := pair.1
  have slot30 : Saved.Spill a.V ((s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 8) 8 s.regs.gpr[30] := pair.2
  have view : a.V = patch (initial s).V ((initial s).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16
      (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 29 (KitL1.onGpr (initial s).g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 30 (KitL1.onGpr (initial s).g))).extractLsb' (8 * j) 8) := rfl
  have mem : Versions.Effect (memory s) a.V (s.regs.SP_EL0 - BitVec.ofNat 64 16) 16 := by
    rw [view]; exact FrameSlots.effect (V := (initial s).V) (fun _ _ => rfl) (by decide) (by decide) loc1 _
  have far := Library.outside_frame (room := 512) mem
  -- bl tenfold, the first description
  have at3 : site image 3 = 0 + BitVec.ofNat 64 0x100007fc := by decide +kernel
  have at4 : 0 + BitVec.ofNat 64 0x100007fc + 4#64 = site image 4 := by decide +kernel
  obtain ⟨there, _, assume1⟩ := assume1 (show (0 + BitVec.ofNat 64 0x10000840 : BitVec 64) ≠ 0#64 by decide)
  have old1 := Library.Site.of (library := [0 + BitVec.ofNat 64 0x10000840]) (target := 0 + BitVec.ofNat 64 0x10000840) (i := 3) l good (by decide +kernel) there (List.mem_cons_self ..) stack spA (by decide) (by decide) (by decide)
  rw [show Layout.pc (header.code 0).pc (header.code 0).text 3 = 0 + BitVec.ofNat 64 0x100007fc from at3] at old1
  rw [at3]
  refine Rest.call (k := 0) (c := (tenfold 1 0x100007fc).contract (model 1) header.caller 0 own []) (signs := false) (own := own) (distance := 0x10000840) good det
    (fun v came due pay => (assume1 .call 0x100007fc (List.mem_singleton.mpr rfl) [] v came due pay nofun).1)
    ⟨⟨_, rfl, rfl, rfl, rfl, List.mem_singleton.mpr rfl⟩, old1.row, old1.resume, old1.stack, old1.below, old1.level⟩
    (fun v ent => owes (by rw [ent.regs.regs 0 (by decide) (by decide)]; exact a0)) ?_
  intro v1 d1 w1 _ _ _ _ behind1
  rw [at4]
  have clear : ∀ {n p v h} (q : BitVec 64), ((tenfold n p).contract (model n) header.caller 0 own h).Changes v q → ¬ IsaWitness.Release.Export.Entry.CallSafety.Claim.Library.Frame 16 s q := fun q c => (changes q c).elim
  -- mov w0, #2
  refine Rest.own (path1.body (img := image) l good det s _ w1) ?_
  let b : StateSnap := path1.out image w1
  have b0 : b.g[0].extractLsb' 0 32 = 2#32 := by
    change ((w1.g.setIfInBounds 0 (KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 2, 0⟩ : MoveWide.Fields) _))[0]).extractLsb' 0 32 = _
    rw [Vector.getElem_setIfInBounds_self, mov2]; decide
  have regsB : ∀ j (hj : j < 31), j ≠ 0 → b.g[j] = w1.g[j] := fun j hj ne => Vector.getElem_setIfInBounds_ne _ (by omega)
  have spB : b.sp = s.regs.SP_EL0 - BitVec.ofNat 64 16 := behind1.sp.trans spA
  have mid29 : Saved.Spill b.V ((s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 0) 8 s.regs.gpr[29] := behind1.slot spA small clear (by decide) slot29
  have mid30 : Saved.Spill b.V ((s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 8) 8 s.regs.gpr[30] := behind1.slot spA small clear (by decide) slot30
  -- bl tenfold, the second description
  have at5 : site image 5 = 0 + BitVec.ofNat 64 0x10000804 := by decide +kernel
  have at6 : 0 + BitVec.ofNat 64 0x10000804 + 4#64 = site image 6 := by decide +kernel
  obtain ⟨_, _, assume2⟩ := assume2 (show (0 + BitVec.ofNat 64 0x10000840 : BitVec 64) ≠ 0#64 by decide)
  have old2 := Library.Site.of (library := [0 + BitVec.ofNat 64 0x10000840]) (target := 0 + BitVec.ofNat 64 0x10000840) (i := 5) l good (by decide +kernel) there (List.mem_cons_self ..) stack spB (by decide) (by decide) (by decide)
  rw [show Layout.pc (header.code 0).pc (header.code 0).text 5 = 0 + BitVec.ofNat 64 0x10000804 from at5] at old2
  rw [at5]
  refine Rest.call (k := 1) (c := (tenfold 2 0x10000804).contract (model 2) header.caller 0 own _) (signs := false) (own := own) (distance := 0x10000840) good det
    (fun v came due pay => (assume2 .call 0x10000804 (List.mem_singleton.mpr rfl) _ v came due pay nofun).1)
    ⟨⟨_, rfl, rfl, rfl, rfl, List.mem_singleton.mpr rfl⟩, old2.row, old2.resume, old2.stack, old2.below, old2.level⟩
    (fun v ent => owes (by rw [ent.regs.regs 0 (by decide) (by decide)]; exact b0)) ?_
  intro v2 d2 w2 ent2 gives2 same2 _ behind2
  rw [at6]
  have twenty : reg 32 w2.g 0 = 20#32 := by
    rw [same2]
    exact gives (E := E) (by rw [ent2.regs.regs 0 (by decide) (by decide)]; exact b0) gives2
  have back29 := behind2.slot spB small clear (by decide) mid29
  have back30 := behind2.slot spB small clear (by decide) mid30
  -- ldp x29, x30, [sp], #16; ret
  have sp6 : w2.sp = (s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 0 := (behind2.sp.trans spB).trans (BitVec.add_zero _).symm
  have acc6 := FrameSlots.grantAt grant 0 16 8 (by decide) (by decide) (by decide) sp6
  refine Rest.own (path2.body (img := image) l good det s _ w2 s.regs.gpr[29] s.regs.gpr[30] (wide acc6.1) (FrameSlots.aligned grant 0 (by decide) sp6) (FrameSlots.readPair grant (by decide) sp6 back29 back30)) ?_
  have val : (path2.out image w2 s.regs.gpr[29] s.regs.gpr[30]).g = (w2.g.setIfInBounds 29 s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30] := rfl
  have spEnd : (path2.out image w2 s.regs.gpr[29] s.regs.gpr[30]).sp = s.regs.SP_EL0 := (FrameSlots.move sp6 (by decide +kernel)).trans (FrameSlots.top _ _).symm
  refine Rest.finish good det (Layout.checkedRet l (i := 7) (by decide +kernel)) low link (by rw [val]; simp) fun t stop floats snap => ?_
  refine ⟨fun _ => follows_none rfl .., _, rfl, fun _ => ⟨stop, floats⟩, _, _, rfl, ⟨snap.1, snap.2.1, snap.2.2.1.trans spEnd, trivial, snap.2.2.2.2⟩, ?_, by simp [AllPoint], ?_, nofun, trivial, trivial, ?_, trivial, trivial, trivial, trivial, trivial, trivial⟩
  · intro j hj ge ne18
    have ge : (18 : Nat) ≤ j := ge
    have ge' : 19 ≤ j := by omega
    rw [val]
    by_cases e30 : j = 30
    · subst e30; simp
    by_cases e29 : j = 29
    · subst e29; simp
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact (behind2.saved j hj ge' e30).trans ((regsB j hj (by omega)).trans ((behind1.saved j hj ge' e30).trans (regsA j hj e29 (by omega))))
  · show reg 32 _ 0 = 20#32
    rw [val, ← twenty]
    simp [reg]
  · intro q none
    have noS : ¬ Library.Stack 528 s q := fun h => none _ (List.mem_append_left _ stackArea) rfl h
    exact (behind2.same q (changes q) fun h => noS (Library.lent_in (F := 16) spB h)).trans ((behind1.same q (changes q) fun h => noS (Library.lent_in (F := 16) spA h)).trans (far q noS))
end CertiFFI.Card.Tests.TwoWays
end
