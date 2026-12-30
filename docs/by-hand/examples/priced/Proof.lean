/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
import OpenDoor.priced
import OpenDoor.priced.Paths
import CertiFFI.Card.Entry.CallSafety.LibraryByHand
import CertiFFI.Card.Entry.CallSafety.JointClaimRules
import CertiFFI.Card.Entry.CallSafety.TransferOps
import CertiFFI.Card.Entry.CallSafety.JointBranch
import CertiFFI.Card.Entry.CallSafety.MemoryValues
/-! `unsigned priced(unsigned kind, unsigned count)`, 7 instructions at 0x100000d0 of our own program (priced.c), with the joint claim. CONDITIONAL on `rate`: assumed, not proved.
gcc has seen the code of `rate` and keeps `count` in x2 across the call, although the calling convention lets `rate` change x2. So the header assumes that, too: `keeps := [2]`. -/
noncomputable section
namespace OpenDoor.priced
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open KitMem (InFootX Untagged)
open CertiFFI.Card.Entry.CallSafety.Joint (copyW)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open Steps.priced


/-! ## The statement -/
/-- What `rate` answers for a kind: six numbers, and 0 for every other kind. -/
def rateOf (kind : BitVec 32) : BitVec 32 := ([3, 17, 5, 40, 11, 29] : List (BitVec 32)).getD kind.toNat 0
def says : Described := { inputs := [⟨0, 0, 32, []⟩], answer := .bits 0 0 32, allowed := fun _ _ => True }
def gave (r : BitVec 32) : Gives says.answer says.float says.blocks says.arrays says.vars says.errno := ⟨r, (), ⟨(), (), (), (), (), ()⟩, []⟩
def model : says.Model := exactly fun c _ => gave (rateOf ((c.x 0).extractLsb' 0 32))
/-- `keeps`: x2 is as before when `rate` comes back. The calling convention doesn't ask that. No stack: `rate` calls nothing and stores nothing. -/
def rate : Assumption := { entry := .at_ 0x100000b0, room := 0, calls := [0x100000dc], keeps := [2], says := .described says }
abbrev header : Header := { code := fun _ => code, inputs := [⟨0, 0, 32, []⟩, ⟨1, 0, 32, []⟩], assumed := [rate], free18 := true, kept := 18, answer := .bits 0 0 32 }
def models : Models header.assumed := (model, ())
def value (x : header.Seen) (_ : header.Held) : End header := .returns ⟨rateOf ((x.x 0).extractLsb' 0 32) + (x.x 1).extractLsb' 0 32, (), ⟨(), (), (), (), (), ()⟩, []⟩
theorem fair : Says.Fair (.described says) model := by
  refine ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ _ => ⟨⟨_, rfl⟩, fun _ _ => ⟨trivial, trivial, trivial⟩⟩, ?_⟩
  intro c c' m m' a _ _ _ _ _ _
  have x0 : (c.x 0).extractLsb' 0 32 = (c'.x 0).extractLsb' 0 32 := a.1 ⟨0, 0, 32, []⟩ (List.mem_singleton.mpr rfl)
  exact ⟨congrArg (fun r out => out = gave r) (congrArg rateOf x0), rfl⟩

/-! ## The proof -/
theorem finds {E : Env} {v : State} {own : Own} {h : History} : says.Finds 0 own h E v ⟨(), (), (), (), (), (), ()⟩ := ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
theorem owes {E : Env} {v : State} {own : Own} {h : History} : (rate.contract model header.caller 0 own h).Owes 0 E v := by
  refine ⟨⟨?_, nofun, _, finds, ?_, nofun⟩, trivial⟩
  · intro w m
    cases List.mem_singleton.mp m
    simp [RegBits.ok, Ranges.has]
  · intro i j _ hj lt
    have : j < 1 := hj
    omega
theorem changes {v : State} {own : Own} {h : History} (q : BitVec 64) : ¬ (rate.contract model header.caller 0 own h).Changes v q := by
  rintro ((⟨no, _⟩ | ⟨_, _, _, a, ha, _⟩) | no)
  · cases no
  · cases ha
  · exact no
theorem gives {v d : State} {own : Own} {h : History} {E : Env} (g : (rate.contract model header.caller 0 own h).Gives v d) :
    reg 32 d.regs.gpr 0 = rateOf ((arg 64 v 0).extractLsb' 0 32) := by
  obtain ⟨out, eq, result, _⟩ := g.1.2 E _ finds
  subst eq
  exact result
/-- THE ONLY PLACE where `keeps` is used. -/
theorem kept2 {v d : State} {own : Own} {h : History} (g : (rate.contract model header.caller 0 own h).Gives v d) : d.regs.gpr[2] = v.regs.gpr[2] :=
  g.2.1 2 (List.mem_singleton.mpr rfl) (by decide)
theorem read32 (g : Vector (BitVec 64) 31) (r : BitVec 5) (hr : r.toNat < 31) : KitL1.rd32G r g = g[r.toNat].setWidth 32 := by
  rw [WordResult.read g r hr]; exact (BitVec.setWidth_eq_extractLsb' (by decide)).symm
/-- `add w0, w0, w2` -/
theorem sum (g : Vector (BitVec 64) 31) : (AddSubShift.result false false ⟨0, 0, 2, 0, 0, 0⟩ (KitL1.onGpr g)).1 = (g[0].setWidth 32 + g[2].setWidth 32).setWidth 64 := by
  change (ArmFull.Functions.AddWithCarry (KitL1.rd32G 0 g) (AddSubImm.opnd2 false (KitL1.rd32G 2 g <<< (0 : Nat))) (AddSubImm.cin false)).1.setWidth 64 = _
  rw [BitVec.shiftLeft_zero, KitL1.awc_add32, read32 g 0 (by decide), read32 g 2 (by decide)]
  rfl

theorem works : WorksJoint header models 0 (fun _ _ => True) (fun _ _ => 16) none (exactly value) := by
  refine ⟨nofun, ?_⟩
  intro plan E s l good det start own hid m hs prem
  obtain ⟨_, ⟨assume1, _⟩, _, _, _, lent, _⟩ := prem
  have stack : StackGiven (16 + 0) E s := lent (show (16 : Nat) ≠ 0 by decide)
  have grant := Library.StackGiven.frame stack (by decide) (by decide)
  have small := Library.StackGiven.small stack
  have stackArea : (⟨true, below s 16, 16⟩ : Area) ∈ header.allAreas 0 s hid 16 m := List.mem_cons_self ..
  have wide : ∀ {p : BitVec 64} {n a : Nat}, CertiFFI.Card.Interrupt.SpanAt (InFootX (s.regs.SP_EL0 - BitVec.ofNat 64 16) 16) p n a →
      CertiFFI.Card.Interrupt.SpanAt (InAreas (header.allAreas 0 s hid 16 m ++ header.errnoArea own)) p n a := fun h =>
    ⟨h.low, h.aligned, fun i hi => ⟨_, List.mem_append_left _ stackArea, Library.frame_stack (F := 16) (room := 0) (h.covers i hi)⟩⟩
  refine Rest.ends (far := Assumption.far 0 own s rate) (more := []) start (startSnap s) fun low link => ?_
  have sp0 : (initial s).sp = (s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 16 := FrameSlots.top _ _
  have loc1 : (initial s).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩ = (s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 0 := FrameSlots.move sp0 (by decide +kernel)
  have acc1 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) loc1
  -- stp x29, x30, [sp, #-16]!; mov w2, w1; mov x29, sp
  refine Rest.own (path0.body (img := image) l good det s _ (initial s) (wide acc1.1) (FrameSlots.aligned grant 1 (by decide) sp0) acc1.2) ?_
  let a : StateSnap := path0.out image (initial s)
  have regsA : ∀ j (hj : j < 31), j ≠ 29 → j ≠ 2 → a.g[j] = s.regs.gpr[j] := by
    intro j hj ne ne2
    change ((s.regs.gpr.setIfInBounds 2 _).setIfInBounds 29 _)[j] = _
    rw [Vector.getElem_setIfInBounds_ne _ (by omega), Vector.getElem_setIfInBounds_ne _ (by omega)]
  have a2 : a.g[2].setWidth 32 = s.regs.gpr[1].setWidth 32 := by
    change (((s.regs.gpr.setIfInBounds 2 _).setIfInBounds 29 _)[2]).setWidth 32 = _
    rw [Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_self]
    exact (congrArg (BitVec.setWidth 32) (copyW _ 1 2 (by decide))).trans (narrow32 _)
  have spA : a.sp = s.regs.SP_EL0 - BitVec.ofNat 64 16 := Eq.trans (show _ = _ from loc1) (BitVec.add_zero _)
  have pair := FrameSlots.storePair (V := (initial s).V) (Versions.storeReg (initial s).g 29 (by decide)) (Versions.storeReg (initial s).g 30 (by decide)) loc1
  have slot29 : Saved.Spill a.V ((s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 0) 8 s.regs.gpr[29] := pair.1
  have slot30 : Saved.Spill a.V ((s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 8) 8 s.regs.gpr[30] := pair.2
  have view : a.V = patch (initial s).V ((initial s).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16
      (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 29 (KitL1.onGpr (initial s).g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 30 (KitL1.onGpr (initial s).g))).extractLsb' (8 * j) 8) := rfl
  have mem : Versions.Effect (memory s) a.V (s.regs.SP_EL0 - BitVec.ofNat 64 16) 16 := by
    rw [view]; exact FrameSlots.effect (V := (initial s).V) (fun _ _ => rfl) (by decide) (by decide) loc1 _
  have far := Library.outside_frame (room := 0) mem
  -- bl rate
  have at3 : site image 3 = 0 + BitVec.ofNat 64 0x100000dc := by decide +kernel
  have at4 : 0 + BitVec.ofNat 64 0x100000dc + 4#64 = site image 4 := by decide +kernel
  obtain ⟨there, _, assume1⟩ := assume1 (show (0 + BitVec.ofNat 64 0x100000b0 : BitVec 64) ≠ 0#64 by decide)
  have old1 := Library.Site.of (library := [0 + BitVec.ofNat 64 0x100000b0]) (target := 0 + BitVec.ofNat 64 0x100000b0) (i := 3) l good (by decide +kernel) there (List.mem_cons_self ..) stack spA (by decide) (by decide) (by decide)
  rw [show Layout.pc (header.code 0).pc (header.code 0).text 3 = 0 + BitVec.ofNat 64 0x100000dc from at3] at old1
  rw [at3]
  refine Rest.call (k := 0) (c := rate.contract model header.caller 0 own []) (signs := false) (own := own) (distance := 0x100000b0) good det
    (fun v came due pay => (assume1 .call 0x100000dc (List.mem_singleton.mpr rfl) [] v came due pay nofun).1)
    ⟨⟨_, rfl, rfl, rfl, rfl, List.mem_singleton.mpr rfl⟩, old1.row, old1.resume, old1.stack, old1.below, old1.level⟩
    (fun v ent => owes) ?_
  intro v1 d1 w1 ent1 gives1 same1 _ behind1
  rw [at4]
  have clear : ∀ {v h} (q : BitVec 64), (rate.contract model header.caller 0 own h).Changes v q → ¬ IsaWitness.Release.Export.Entry.CallSafety.Claim.Library.Frame 16 s q := fun q c => (changes q c).elim
  have w0 : w1.g[0].setWidth 32 = rateOf (s.regs.gpr[0].extractLsb' 0 32) := by
    have r := gives (E := E) gives1
    rw [reg_low _ 0 (by decide) (by decide), arg_64 v1 0 (by decide), ent1.regs.regs 0 (by decide) (by decide)] at r
    rw [same1, ← regsA 0 (by decide) (by decide) (by decide), ← r]
    exact (low32 _).symm
  have w2 : w1.g[2].setWidth 32 = s.regs.gpr[1].setWidth 32 := by
    rw [same1, kept2 gives1, ent1.regs.regs 2 (by decide) (by decide)]
    exact a2
  have back29 := behind1.slot spA small clear (by decide) slot29
  have back30 := behind1.slot spA small clear (by decide) slot30
  -- add w0, w0, w2; ldp x29, x30, [sp], #16; ret
  have sp4 : (path1.after4 image w1).sp = (s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 0 := (behind1.sp.trans spA).trans (BitVec.add_zero _).symm
  have acc5 := FrameSlots.grantAt grant 0 16 8 (by decide) (by decide) (by decide) sp4
  refine Rest.own (path1.body (img := image) l good det s _ w1 s.regs.gpr[29] s.regs.gpr[30] (wide acc5.1) (FrameSlots.aligned grant 0 (by decide) sp4) (FrameSlots.readPair grant (by decide) sp4 back29 back30)) ?_
  have val : (path1.out image w1 s.regs.gpr[29] s.regs.gpr[30]).g =
      ((w1.g.setIfInBounds 0 ((rateOf (s.regs.gpr[0].extractLsb' 0 32) + s.regs.gpr[1].setWidth 32).setWidth 64)).setIfInBounds 29 s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30] :=
    congrArg (fun x => ((w1.g.setIfInBounds 0 x).setIfInBounds 29 s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30]) ((sum w1.g).trans (by rw [w0, w2]))
  have spEnd : (path1.out image w1 s.regs.gpr[29] s.regs.gpr[30]).sp = s.regs.SP_EL0 := (FrameSlots.move sp4 (by decide +kernel)).trans (FrameSlots.top _ _).symm
  refine Rest.finish good det (Layout.checkedRet l (i := 6) (by decide +kernel)) low link (by rw [val]; simp) fun t stop floats snap => ?_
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
    exact (behind1.saved j hj ge' e30).trans (regsA j hj e29 (by omega))
  · show reg 32 _ 0 = rateOf ((arg 64 s 0).extractLsb' 0 32) + (arg 64 s 1).extractLsb' 0 32
    rw [val, reg_low _ 0 (by decide) (by decide), arg_64 s 0 (by decide), arg_64 s 1 (by decide), ← BitVec.setWidth_eq_extractLsb' (x := s.regs.gpr[1]) (by decide)]
    rw [Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_self]
    exact (low32 _).trans (narrow32 _)
  · intro q none
    have noS : ¬ Library.Stack 16 s q := fun h => none _ (List.mem_append_left _ stackArea) rfl h
    exact (behind1.same q (changes q) fun h => noS (Library.lent_in (F := 16) spA h)).trans (far q noS)
end OpenDoor.priced
end
