/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Entry.CallSafety.LibraryByHand
import CertiFFI.Card.Entry.CallSafety.JointClaimLand
import CertiFFI.Card.Tests.JointClaim.CallVisible.LastCode
import CertiFFI.Card.Tests.JointClaim.CallVisible.LastPaths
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
/-! `return twice(x + 1);`, where the code calls `twice` of the same file through the linker's stub. -/
noncomputable section
namespace CertiFFI.Card.Tests.CallVisible.Last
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
def value (x : header.Seen) (_ : header.Held) : End header := .returns ⟨(x.x 0 + 1#64) + (x.x 0 + 1#64), (), ⟨(), (), (), (), (), ()⟩, []⟩
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open Steps.last
theorem works (base : BitVec 64) (page4 : base.toNat % 4096 = 0) (_low54 : base.toNat < 2^54) : WorksJoint header () base (fun _ _ => True) (fun _ _ => 0) none (exactly value) := by
  refine ⟨nofun, ?_⟩
  intro plan E s loaded good det start own hid m hs prem
  obtain ⟨l, stub, known⟩ := loaded
  obtain ⟨_, _, _, ⟨file, _, _⟩, _, _, _, _, _, _, landing⟩ := prem
  refine Rest.ends_land (fars := []) (place := base + BitVec.ofNat 64 0x630) (more := []) start (startSnap s) fun low link => ?_
  -- add x0, x0, #1
  refine Rest.own (path0.body (img := image base) l good det s _ (initial s)) ?_
  let a := path0.out (image base) (initial s)
  have regsA : ∀ j (hj : j < 31), j ≠ 0 → a.g[j] = s.regs.gpr[j] := by
    intro j hj ne
    change (s.regs.gpr.setIfInBounds 0 _)[j] = _
    exact Vector.getElem_setIfInBounds_ne _ (by omega)
  have inc : a.g[0] = s.regs.gpr[0] + 1#64 := by
    change (s.regs.gpr.setIfInBounds 0 (KitL1.addSubImmU false (⟨1, 0, 0, 1, 0⟩ : AddSubImm.Fields) (snapRegs (site (image base) 0) s.regs.gpr s.regs.SP_EL0 0#4)).1)[0] = _
    rw [Vector.getElem_setIfInBounds_self]
    exact Transfer.addImm s.regs.gpr _ _ 0#5 0#5 1#12 (by decide)
  -- b twice_stub, then the four linker instructions
  let k : Stub := ⟨0x510, 0x1ffc0, 0x630, 3, 7, 504⟩
  have ready : k.Ready plan E header base s := by
    refine ⟨stub, by decide +kernel, page4, file, .head _, .head _, landing, ?_⟩
    simpa [Stub.target, k, Layout.pc, CertiFFI.Card.Tests.CallVisible.Twice.code, CertiFFI.Card.Tests.CallVisible.Twice.listing] using known.fetch (i := 0) (show 0 < 2 by decide)
  have tail : KnownCall.tailOK (image base).lastPC Steps.last.listing 1 (k.site base 0) = true := by
    have dest : Table.destination (site (image base) 1) 67108779#26 = k.site base 0 := by
      simp only [Table.destination, site, Stub.site, Layout.pc, image, k, BitVec.add_assoc]
      exact congrArg (base + ·) (by decide +kernel)
    simp only [KnownCall.tailOK, Bool.and_eq_true]
    exact ⟨by decide +kernel, decide_eq_true dest⟩
  have same : k.Untouched base s a.V := fun _ _ => rfl
  refine Rest.jumpStub (hid := hid) (n := 0) (m := m) (extra := header.errnoArea own) (a := a) (i := 1) good det ready l tail same fun g regsB => ?_
  let b : StateSnap := ⟨g, a.sp, none, a.V⟩
  have aim : k.target base = CertiFFI.Card.Tests.CallVisible.Twice.Steps.twice.site (CertiFFI.Card.Tests.CallVisible.Twice.image base) 0 := by
    simp [Stub.target, k, Layout.pc, CertiFFI.Card.Tests.CallVisible.Twice.image, CertiFFI.Card.Tests.CallVisible.Twice.Steps.twice.listing]
  rw [aim]
  -- twice doubles the incremented argument and returns to the original caller.
  refine Rest.own (CertiFFI.Card.Tests.CallVisible.Twice.Steps.twice.path0.body (img := CertiFFI.Card.Tests.CallVisible.Twice.image base) known good det s _ b) ?_
  let c := CertiFFI.Card.Tests.CallVisible.Twice.Steps.twice.path0.out (CertiFFI.Card.Tests.CallVisible.Twice.image base) b
  have kept : ∀ j (hj : j < 31), 18 ≤ j → c.g[j] = s.regs.gpr[j] := by
    intro j hj ge
    change (g.setIfInBounds 0 _)[j] = _
    rw [Vector.getElem_setIfInBounds_ne _ (by omega)]
    exact (regsB j hj (by omega) (by omega)).trans (regsA j hj (by omega))
  have x0 : c.g[0] = (s.regs.gpr[0] + 1#64) + (s.regs.gpr[0] + 1#64) := by
    change (b.g.setIfInBounds 0 (AddSubShift.result false false (⟨1, 0, 0, 0, 0, 0⟩ : AddSubShift.Fields) (KitL1.onGpr b.g)).1)[0] = _
    have zero : b.g[(0#5 : BitVec 5).toNat] = s.regs.gpr[0] + 1#64 := (regsB 0 (by decide) (by decide) (by decide)).trans inc
    rw [Vector.getElem_setIfInBounds_self]
    refine (Scalar.addLslX b.g 0#5 0#5 0#5 0#6 (by decide) (by decide)).trans ?_
    rw [zero, show (0#6).toNat = 0 from rfl, BitVec.shiftLeft_zero]
  refine Rest.finish good det (Layout.checkedRet known (i := 1) (by decide +kernel)) low link (kept 30 (by decide) (by decide)) fun t stop floats snap => ?_
  refine ⟨fun _ => follows_none rfl .., _, rfl, fun _ => ⟨stop, floats⟩, _, _, rfl, ⟨snap.1, snap.2.1, snap.2.2.1, trivial, snap.2.2.2.2⟩, ?_, by simp [AllPoint], ?_, nofun, trivial, trivial, ?_, trivial, trivial, trivial, trivial, trivial, trivial⟩
  · exact fun j hj ge _ => kept j hj ge
  · show reg 64 _ 0 = (arg 64 s 0 + 1#64) + (arg 64 s 0 + 1#64)
    exact x0
  · exact fun _ _ => rfl

end CertiFFI.Card.Tests.CallVisible.Last
end
