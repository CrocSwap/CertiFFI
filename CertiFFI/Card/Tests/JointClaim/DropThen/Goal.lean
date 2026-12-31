/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.DropThen.Code
import CertiFFI.Card.Tests.JointClaim.DropThen.Paths
import CertiFFI.Card.Tests.JointClaim.DropThen.TwiceCode
import CertiFFI.Card.Tests.JointClaim.DropThen.TwicePaths
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Entry.CallSafety.JointHanded
import CertiFFI.Card.Entry.CallSafety.LoopBitfield
import CertiFFI.Card.Entry.CallSafety.LoopScalar

noncomputable section
namespace CertiFFI.Card.Tests.DropThen
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Release.Export
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

abbrev img (base : BitVec 64) : Image := ⟨base + 0x10000100#64⟩
abbrev helper (base : BitVec 64) : Twice.Image := ⟨base + 0x100000f0#64⟩
abbrev mainCode (base : BitVec 64) : Code := { code with pc := (img base).drop_thenPC }
abbrev twiceCode (base : BitVec 64) : Code := { Twice.code with pc := (helper base).twicePC }
abbrev pc (base : BitVec 64) := Steps.drop_then.site (img base)
abbrev dest (base : BitVec 64) := Twice.Steps.twice.site (helper base) 0
abbrev target (base : BitVec 64) := base + BitVec.ofNat 64 0x100001d0

/-- The only assumption. We allow 4608 bytes below the caller's own 32. -/
def free : Assumption := { entry := .at_ 0x100001d0, calls := [0x10000114], room := 4608, outside := .system (.takes 0), says := .library .free }
abbrev header : Header := { code := fun _ => code, reaches := fun _ => [Twice.code], points := [(.reg 1, 0x100000f0)], lands := [0x100000f0], assumed := [free], listed := [0], free18 := true, kept := 18, answer := .bits 0 0 64 }
/-- The caller hands over the block at x0, of at least one byte. x0 = NULL is allowed: then no block is handed over. -/
abbrev places : List (Place × Nat) := [(.reg 0, 1)]
theorem places_sound : handedSound header.blocks places = true := by decide +kernel
def nothing : header.Left := ⟨(), (), (), (), (), ()⟩
def answer (old x : BitVec 64) : List Reply → End header
  | [] => .asks ⟨0, Nat.zero_lt_one⟩ [some old]
  | _ :: _ => .returns ⟨2#64 * x, (), nothing, []⟩ [] (if old = 0#64 then [] else [old])
def value (x : header.Seen) (_ : header.Held) : End header := answer (x.x 0) (x.x 2) x.replies
abbrev Statement := CertifiedJoint header (Choice := Unit) .fixed .back (fun _ => ((), ())) [] []
  (fun _ _ => True) (fun _ _ => 4640) 4640 none (fun _ => exactly value) (handedAt header places)

/-- At distance 0 the codes of the steps are the ones that listing writes. -/
theorem main_zero : mainCode 0 = code := congrArg (fun p => ({ code with pc := p } : Code)) (by decide : (0 : BitVec 64) + 0x10000100#64 = 0x10000100#64)
theorem twice_zero : twiceCode 0 = Twice.code := congrArg (fun p => ({ Twice.code with pc := p } : Code)) (by decide : (0 : BitVec 64) + 0x100000f0#64 = 0x100000f0#64)
theorem header_sound : header.sound 4640 = true := by decide +kernel
theorem aim (base : BitVec 64) : dest base = base + BitVec.ofNat 64 0x100000f0 := by
  simp [dest, Twice.Steps.twice.site, Layout.pc, Twice.Steps.twice.listing]
theorem callPC (base : BitVec 64) : pc base 5 = base + BitVec.ofNat 64 0x10000114 := by
  simp only [pc, Steps.drop_then.site, Layout.pc, BitVec.add_assoc] <;> rfl
theorem nextPC (base : BitVec 64) (i : Nat) : pc base i + 4#64 = pc base (i+1) := by
  simp [pc, Steps.drop_then.site, Layout.pc, BitVec.add_assoc, Nat.mul_add, BitVec.ofNat_add]

/-- The actual UBFM instruction is the LSL alias. BitVec multiplication wraps at 64 bits. -/
theorem twice_result (im : Twice.Image) (b : StateSnap) :
    (Twice.Steps.twice.path0.out im b).g[0] = 2#64 * b.g[0] := by
  let f : MaskImmediate.Fields := ⟨1, 1, 63, 62, 0, 0⟩
  let masks : BitVec 64 × BitVec 64 := (Bitfield.masks f).get (by decide +kernel)
  change (b.g.setIfInBounds 0 (KitL1.bitfieldG false true f masks.1 masks.2 b.g))[0] = _
  rw [Vector.getElem_setIfInBounds_self]
  change BitVec.setWidth 64 (Bitfield.result false true (KitL1.operandG 64 0 b.g)
    (KitL1.operandG 64 0 b.g) 63 62 masks.1 masks.2) = _
  have src : KitL1.operandG 64 0 b.g = b.g[0] := by
    unfold KitL1.operandG LogicalImm.operand AddSubShift.rd64 KitL1.onGpr
    simp
  rw [BitVec.setWidth_eq, src, Scalar.shiftAlias b.g[0] b.g[0] masks.1 masks.2 63 62 true (by decide)
    (by rw [Scalar.rotateValue _ _ (by decide), BitVec.rotateRight_def] <;> rfl) (by decide +kernel)]
  change b.g[0] <<< (1 : Nat) = _
  rw [Scalar.shiftFactor, BitVec.mul_comm] <;> rfl
end CertiFFI.Card.Tests.DropThen
end
