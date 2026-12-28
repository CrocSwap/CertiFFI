import OpenDoor.pick
import OpenDoor.pick.Paths
import CertiFFI.Card.Entry.CallSafety.StructRead
import CertiFFI.Card.Entry.CallSafety.LoopScalar

noncomputable section
namespace OpenDoor.pick
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open Steps.pick

/-! ## 1. The claim. `return tab[x & 15];` with a table in the program file. No claim text of the library fits, so this statement is our own. -/

/-- The 16 entries at 0x10000270, 4 bytes each. WRITTEN DOWN BY THE AUTHOR: Lean does not know the program file. -/
def tab : List (BitVec 32) := [3, 0xffffffff, 4, 1, 0xfffffffb, 9, 2, 6, 5, 3, 0xfffffffb, 8, 9, 0xfffffff9, 9, 3]
abbrev place : BitVec 64 := 0x10000270#64
def model (x : BitVec 64) : BitVec 32 := tab.getD (x &&& 15#64).toNat 0

/-- If the table stands at its address, the function returns the entry, touches only the table, and leaves memory, SP and x2 to x30 as they were. -/
def ReadsTable (f : Claim.Code) (steps : Nat) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Claim.Called f [] plan E s <|
    Table.InputAt s place 4 16 4 tab →
      Claim.Returns plan E s (Claim.bytes place 64) steps fun t =>
        ∃ g, atState s g s.regs.SP_EL0 none (Claim.memory s) t ∧ Claim.Kept 2 s g ∧ Claim.reg 32 g 0 = model s.regs.gpr[0]

/-! ## 2. From instructions to registers -/

/-- and x0, x0, #15 -/
theorem maskValue (g : Vector (BitVec 64) 31) :
    Sail.BitVec.zeroExtend (KitL1.logicalImmG .LogicalOp_AND 0#5
      ((LogicalImm.masks (⟨1, 1, 0, 3, 0, 0⟩ : MaskImmediate.Fields)).get (by decide +kernel)).1 g) 64 = g[0] &&& 15#64 := by
  rw [show Eq (α := BitVec 64) ((LogicalImm.masks (⟨1, 1, 0, 3, 0, 0⟩ : MaskImmediate.Fields)).get (by decide +kernel)).1 15#64 by
    apply BitVec.eq_of_toNat_eq; decide +kernel] <;> rfl

/-- adrp x1: the page of the table. Neither the registers nor SP matter. -/
theorem pageValue (g : Vector (BitVec 64) 31) (sp : BitVec 64) :
    KitL1.addrRelU true (AddressRelative.Adrp.operands ⟨0, 0, 1⟩) (snapRegs (site image 1) g sp 0#4) = 0x10000000#64 :=
  (show _ = Sail.BitVec.updateSubrange (site image 1) 11 0 0#12 + 0#64 from rfl).trans (by decide +kernel)

theorem before (t : StateSnap) :
    (path0.after2 image t).g = ((t.g.setIfInBounds 0 (t.g[0] &&& 15#64)).setIfInBounds 1 0x10000000#64).setIfInBounds 1 place := by
  have w0 : (path0.after0 image t).g = t.g.setIfInBounds 0 (t.g[0] &&& 15#64) :=
    congrArg (fun z => t.g.setIfInBounds 0 z) (maskValue t.g)
  have w1 : (path0.after1 image t).g = (path0.after0 image t).g.setIfInBounds 1 0x10000000#64 :=
    congrArg (fun z => (path0.after0 image t).g.setIfInBounds 1 z) (pageValue _ _)
  have w2 : (path0.after2 image t).g = (path0.after1 image t).g.setIfInBounds 1 ((path0.after1 image t).g[1] + 624#64) :=
    congrArg (fun z => (path0.after1 image t).g.setIfInBounds 1 z) (Transfer.addImm _ _ _ 1 1 624 (by decide))
  rw [w2, w1, w0, Scalar.written _ (by decide) rfl]
  rfl

/-! ## 3. The proof -/

theorem result : ReadsTable code 5 := by
  intro plan E s l good det start given low lr
  let x : BitVec 64 := s.regs.gpr[0]
  have small : (x &&& 15#64).toNat < tab.length := Table.mask_lt x 15#64 (by decide)
  have r1 : (path0.after2 image (initial s)).g[1] = place := by rw [before, Scalar.written _ (by decide) rfl]
  have r0 : (path0.after2 image (initial s)).g[0] = x &&& 15#64 := by
    rw [before, Scalar.kept _ (by decide) (by decide), Scalar.kept _ (by decide) (by decide), Scalar.written _ (by decide) rfl]
    rfl
  have addr : baseOf (path0.after2 image (initial s)).g (path0.after2 image (initial s)).sp 1 +
      regOffsetG 0 3 2 (path0.after2 image (initial s)).g = Table.addr place 4 (x &&& 15#64).toNat := by
    change (path0.after2 image (initial s)).g[1] +
      AddSubExtend.regValue (AddSubExtend.kind 3#3) 2 (path0.after2 image (initial s)).g[0] = _
    rw [r1, r0]
    exact Table.uxtx_addr place (x &&& 15#64) 2 (by decide)
  have span : SpanAt (Claim.bytes place 64) (baseOf (path0.after2 image (initial s)).g (path0.after2 image (initial s)).sp 1 +
      regOffsetG 0 3 2 (path0.after2 image (initial s)).g) 4 4 := by
    rw [addr]; exact Table.Input.span given small fun _ h => h
  have grant : ReadOK s (path0.after2 image (initial s)).V (baseOf (path0.after2 image (initial s)).g
      (path0.after2 image (initial s)).sp 1 + regOffsetG 0 3 2 (path0.after2 image (initial s)).g) 4 (tab[(x &&& 15#64).toNat]'small) := by
    rw [addr]; exact given.read _ small
  obtain ⟨u, path, here, snap, log⟩ :=
    path0.body l good det s _ (initial s) (tab[(x &&& 15#64).toNat]'small) span grant s start (startSnap s)
  have last : (path0.out image (initial s) (tab[(x &&& 15#64).toNat]'small)).g =
      (path0.after2 image (initial s)).g.setIfInBounds 0 ((tab[(x &&& 15#64).toNat]'small).setWidth 64) :=
    congrArg (fun z => (path0.after2 image (initial s)).g.setIfInBounds 0 z) (Transfer.loadW _ (by decide))
  have kept : Claim.Kept 2 s (path0.out image (initial s) (tab[(x &&& 15#64).toNat]'small)).g := by
    intro j hj hi
    rw [last, before]
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    rfl
  refine Finish.atRet (i := 4) (out := path0.out image (initial s) (tab[(x &&& 15#64).toNat]'small)) l good det (by decide +kernel)
    path here snap log low lr (kept 30 (by decide) (by decide)) (fun t h => ?_) rfl
  refine ⟨_, ⟨h.1, h.2.1, h.2.2.1, trivial, h.2.2.2.2⟩, kept, ?_⟩
  have got : (path0.out image (initial s) (tab[(x &&& 15#64).toNat]'small)).g[0] = (tab[(x &&& 15#64).toNat]'small).setWidth 64 := by
    rw [last, Scalar.written _ (by decide) rfl]
  have entry : model s.regs.gpr[0] = tab[(x &&& 15#64).toNat]'small := by
    show tab.getD (x &&& 15#64).toNat 0 = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem small]
    rfl
  rw [entry]
  change ((path0.out image (initial s) (tab[(x &&& 15#64).toNat]'small)).g[0]).extractLsb' 0 32 = _
  rw [got]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, Nat.shiftRight_zero]
  have := (tab[(x &&& 15#64).toNat]'small).isLt
  omega

end OpenDoor.pick
end

#print axioms OpenDoor.pick.result
