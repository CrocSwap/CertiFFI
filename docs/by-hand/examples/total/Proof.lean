module
public import OpenDoor.total
public import OpenDoor.total.Paths
public import CertiFFI.Card.Entry.CallSafety.StructRead
public import CertiFFI.Card.Entry.CallSafety.VersionSnapshots

@[expose] public noncomputable section
namespace OpenDoor.total
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open Steps.total

/-! ## 1. The claim: the library's words, the numbers of this function -/

/-- x0 points to a struct of 16 bytes at a multiple of 8. Field count: 4 bytes at 0. Field price: 8 bytes at 8. -/
abbrev block : Claim.Block := ⟨0, 16, 8, [⟨0, 4, 1⟩, ⟨8, 8, 1⟩], false⟩

/-- What the function returns: price times count, modulo 2^64. The count is read as unsigned. -/
def model (count : BitVec 32) (price : BitVec 64) : BitVec 64 := price * count.setWidth 64


/-! ## 2. From instructions to registers -/

theorem mulValue (g : Vector (BitVec 64) 31) :
    mulVal (Multiply.Madd.op ⟨1, 1, 31, 0, 0⟩) (Multiply.Madd.operands ⟨1, 1, 31, 0, 0⟩) g = g[0] * g[1] :=
  Scalar.mulX g 1 0 0 (by decide) (by decide)

theorem registers (t : StateSnap) (price : BitVec 64) (count : BitVec 32) :
    (path0.out image t price count).g =
      ((t.g.setIfInBounds 1 price).setIfInBounds 0 (count.setWidth 64)).setIfInBounds 0
        (count.setWidth 64 * price) := by
  have w0 : (path0.after0 image t price).g = t.g.setIfInBounds 1 price :=
    congrArg (fun z => t.g.setIfInBounds 1 z) (Transfer.loadX _)
  have w1 : (path0.after1 image t price count).g =
      (path0.after0 image t price).g.setIfInBounds 0 (count.setWidth 64) :=
    congrArg (fun z => (path0.after0 image t price).g.setIfInBounds 0 z) (Transfer.loadW _ (by decide))
  change (path0.after1 image t price count).g.setIfInBounds 0
    (mulVal (Multiply.Madd.op ⟨1, 1, 31, 0, 0⟩) (Multiply.Madd.operands ⟨1, 1, 31, 0, 0⟩)
      (path0.after1 image t price count).g) = _
  rw [mulValue, w1, w0]
  simp

/-! ## 3. The proof -/

theorem result : Claim.ReadsBlocks 64 code [block] 2 0 (fun _ _ => 4)
    (fun _ x => model x.1.1[0] x.1.2.1[0]) := by
  intro plan E s l good det start x given low lr
  replace given : Claim.BlockGiven block s x.1 := given.1
  have x0 : Claim.arg 64 s 0 = s.regs.gpr[0] := by simp [Claim.arg, Claim.reg]
  have inside : ∀ p, Claim.bytes (Claim.arg 64 s block.reg) block.size p →
      Claim.InAreas (Claim.areas s [block] x) p := fun _ h => ⟨_, .head _, h⟩
  have count := given.holds.1 0 (by decide)
  have price := given.holds.2.1 0 (by decide)
  have addr0 : baseOf (initial s).g (initial s).sp 0 + BitVec.ofInt 64 8 =
      Claim.arg 64 s 0 + BitVec.ofNat 64 8 := by rw [x0]; rfl
  have addr1 : baseOf (path0.after0 image (initial s) x.1.2.1[0]).g
      (path0.after0 image (initial s) x.1.2.1[0]).sp 0 + BitVec.ofInt 64 0 =
      Claim.arg 64 s 0 + BitVec.ofNat 64 0 := by
    rw [x0]
    have same0 : (path0.after0 image (initial s) x.1.2.1[0]).g[0] = s.regs.gpr[0] := by
      simp (disch := decide) only [path0.after0, Vector.getElem_setIfInBounds_ne]; rfl
    exact congrArg (· + BitVec.ofInt 64 0) same0
  have span0 : SpanAt (Claim.InAreas (Claim.areas s [block] x))
      (baseOf (initial s).g (initial s).sp 0 + BitVec.ofInt 64 8) 8 8 := by
    rw [addr0]; exact given.span inside (by decide) (by decide) (by decide)
  have grant0 : ReadOK s (initial s).V
      (baseOf (initial s).g (initial s).sp 0 + BitVec.ofInt 64 8) 8 x.1.2.1[0] := by
    rw [addr0]; exact given.load (by decide) price
  have span1 : SpanAt (Claim.InAreas (Claim.areas s [block] x))
      (baseOf (path0.after0 image (initial s) x.1.2.1[0]).g
        (path0.after0 image (initial s) x.1.2.1[0]).sp 0 + BitVec.ofInt 64 0) 4 4 := by
    rw [addr1]; exact given.span inside (by decide) (by decide) (by decide)
  have grant1 : ReadOK s (path0.after0 image (initial s) x.1.2.1[0]).V
      (baseOf (path0.after0 image (initial s) x.1.2.1[0]).g
        (path0.after0 image (initial s) x.1.2.1[0]).sp 0 + BitVec.ofInt 64 0) 4 x.1.1[0] := by
    rw [addr1]; exact given.load (by decide) count
  obtain ⟨u, path, here, snap, log⟩ :=
    path0.body l good det s _ (initial s) x.1.2.1[0] x.1.1[0] span0 grant0 span1 grant1 s start (startSnap s)
  have kept : Claim.Kept 2 s (path0.out image (initial s) x.1.2.1[0] x.1.1[0]).g := by
    intro j hj hi
    rw [registers]
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    rfl
  refine Finish.atRet (i := 3) (out := path0.out image (initial s) x.1.2.1[0] x.1.1[0]) l good det (by decide +kernel)
    path here snap log low lr (kept 30 (by decide) (by decide)) (fun t h => ?_) rfl
  refine ⟨_, ⟨h.1, h.2.1, h.2.2.1, trivial, h.2.2.2.2⟩, kept, ?_⟩
  simp only [Claim.reg, registers, model, dite_true, show (0 : Nat) < 31 by decide]
  simp [BitVec.mul_comm]

end OpenDoor.total
end

#print axioms OpenDoor.total.result
