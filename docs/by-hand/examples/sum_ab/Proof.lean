module
public import OpenDoor.sum_ab
public import OpenDoor.sum_ab.Paths
public import CertiFFI.Card.Entry.CallSafety.StructRead
public import CertiFFI.Card.Entry.CallSafety.LoopScalar

@[expose] public noncomputable section
namespace OpenDoor.sum_ab
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open Steps.sum_ab

/-! ## 1. The claim: the library's words, the numbers of this function -/

/-- x0 points to a struct of 16 bytes at a multiple of 8. Field a: 8 bytes at 0. Field b: 8 bytes at 8. -/
abbrev block : Claim.Block := ⟨0, 16, 8, [⟨0, 8, 1⟩, ⟨8, 8, 1⟩], false⟩

/-- What the function returns: a + b modulo 2^64. -/
def model (a b : BitVec 64) : BitVec 64 := a + b


/-! ## 2. From instructions to registers -/

theorem addValue (g : Vector (BitVec 64) 31) :
    (AddSubShift.result false false ⟨1, 0, 0, 0, 1, 0⟩ (KitL1.onGpr g)).1 = g[1] + g[0] := by
  rw [Scalar.addLslX _ _ _ _ _ (by decide) (by decide)]
  exact congrArg _ (BitVec.shiftLeft_zero _)

theorem registers (t : StateSnap) (a b : BitVec 64) :
    (path0.out image t a b).g = ((t.g.setIfInBounds 1 a).setIfInBounds 0 b).setIfInBounds 0 (a + b) := by
  change ((t.g.setIfInBounds 1 a).setIfInBounds 0 b).setIfInBounds 0
    (AddSubShift.result false false ⟨1, 0, 0, 0, 1, 0⟩
      (KitL1.onGpr ((t.g.setIfInBounds 1 a).setIfInBounds 0 b))).1 = _
  rw [addValue]
  simp

/-! ## 3. The proof -/

theorem result : Claim.ReadsBlocks 64 code [block] 2 0 (fun _ _ => 3)
    (fun _ x => model x.1.1[0] x.1.2.1[0]) := by
  intro plan E s l good det start x given low lr
  replace given : Claim.BlockGiven block s x.1 := given.1
  have x0 : Claim.arg 64 s 0 = s.regs.gpr[0] := by simp [Claim.arg, Claim.reg]
  have inside : ∀ p, Claim.bytes (Claim.arg 64 s block.reg) block.size p →
      Claim.InAreas (Claim.areas s [block] x) p := fun _ h => ⟨_, .head _, h⟩
  have a := given.holds.1 0 (by decide)
  have b := given.holds.2.1 0 (by decide)
  have addr : baseOf (initial s).g (initial s).sp 0 + BitVec.ofInt 64 0 =
      Claim.arg 64 s 0 + BitVec.ofNat 64 0 := by rw [x0]; rfl
  have span : SpanAt (Claim.InAreas (Claim.areas s [block] x))
      (baseOf (initial s).g (initial s).sp 0 + BitVec.ofInt 64 0) 16 8 := by
    rw [addr]; exact given.span inside (by decide) (by decide) (by decide)
  have grant : ReadOK s (initial s).V (baseOf (initial s).g (initial s).sp 0 + BitVec.ofInt 64 0) 16
      (SvebM1b.pair16 x.1.1[0] x.1.2.1[0]) := by
    rw [addr]; exact given.load (by decide) (Claim.pairX a b)
  obtain ⟨u, path, here, snap, log⟩ :=
    path0.body l good det s _ (initial s) x.1.1[0] x.1.2.1[0] span grant s start (startSnap s)
  have kept : Claim.Kept 2 s (path0.out image (initial s) x.1.1[0] x.1.2.1[0]).g := by
    intro j hj hi
    rw [registers]
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    rfl
  refine Finish.atRet (i := 2) (out := path0.out image (initial s) x.1.1[0] x.1.2.1[0]) l good det (by decide +kernel)
    path here snap log low lr (kept 30 (by decide) (by decide)) (fun t h => ?_) rfl
  refine ⟨_, ⟨h.1, h.2.1, h.2.2.1, trivial, h.2.2.2.2⟩, kept, ?_⟩
  simp only [Claim.reg, registers, model, dite_true, show (0 : Nat) < 31 by decide]
  simp

end OpenDoor.sum_ab
end

#print axioms OpenDoor.sum_ab.result
