/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.FpLower
public import IsaWitness.Release.Export.UserFpOnlyPrecision

/-! # User L2 (M9) FP widening and narrowing. -/

open IsaWitness.Release.Export.Access (CheckedAccess FpEntry FpStop TrapProjection)
@[expose] public noncomputable section
open IsaWitness.Release.Export.UserAccess
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
open IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects

namespace CertiFFI.Card.Execution.Release.Export.Access
set_option autoImplicit false
open IsaWitness.Forms IsaWitness.Forms.Impl.SimdControlFacts
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open CertiFFI.Card.Execution.Proof.Faults

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts] [RestoreAlg.Facts]

variable [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [FpEntry]

variable {real : Type} [SailReal real] [SailReal.Laws real]

theorem FpStop.widenLane (src dst : Format) {w out : Nat} (op : BitVec w) (i :
    Nat) (prior : BitVec out)
    {next : BitVec out → Prog} (h : ∀ v, FpStop (next v)) :
    FpStop (SimdWidenFP.laneProgram (real := real) src dst op i prior next) := by
  unfold SimdWidenFP.laneProgram
  exact CertiFFI.Card.Execution.Release.Export.Access.FpStop.fpLane _ _ (fun c => FpOnly.convertPrecision (real := real) src dst _ c) fun _ => h _

theorem widen_body (g : SimdWidenFP.Layout) (high : Bool) (d n : Fin 32) :
    FpStop (.peek (Impl.Forms.VectorArithmetic.Parts.read high n) (fun op =>
      .choose 4241 (.bits 128) (SimdWidenFP.loopProgram (real := real) g op d))) :=
  IsaWitness.Release.Export.Access.FpStop.peek fun _ => IsaWitness.Release.Export.Access.FpStop.choose (d := Undef.bits 128) trivial fun _ =>
    CertiFFI.Card.Execution.Release.Export.Access.FpStop.rangeTransfer _ _ _ _ (fun _ _ _ hk => CertiFFI.Card.Execution.Release.Export.Access.FpStop.widenLane _ _ _ _ _ hk)
        fun _ => IsaWitness.Release.Export.Access.FpStop.writeV _ _

theorem narrow_body (g : SimdNarrowFP.Layout) (high : Bool) (d n : Fin 32) :
    FpStop (.peek (Impl.SimdReg.readV n 128) (fun op =>
      .choose 4243 (.bits 64) (SimdNarrowFP.loopProgram (real := real) g op high d))) :=
  IsaWitness.Release.Export.Access.FpStop.peek fun _ => IsaWitness.Release.Export.Access.FpStop.choose (d := Undef.bits 64) trivial fun _ =>
    CertiFFI.Card.Execution.Release.Export.Access.FpStop.rangeTransfer _ _ _ _ (fun _ _ _ hk => CertiFFI.Card.Execution.Release.Export.Access.FpStop.widenLane _ _ _ _ _ hk)
        fun _ => IsaWitness.Release.Export.Access.FpStop.writeV _ _

omit [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [FpEntry] in
theorem oddWrite (g : SimdOddNarrow.Shape) (d : Fin 32) (merge : Bool) (out : BitVec 128) :
    FpStop (SimdOddNarrow.write g d merge out) := by
  unfold SimdOddNarrow.write
  split
  · exact IsaWitness.Release.Export.Access.FpStop.writeV _ _
  · cases g <;> exact IsaWitness.Release.Export.Access.FpStop.writeV _ _

theorem oddLoop (g : SimdOddNarrow.Shape) (d : Fin 32) (operand : BitVec (2 *
    g.width)) (fpcr : BitVec 64)
    (merge : Bool) (seed : BitVec 128) :
    FpStop (SimdOddNarrow.loopProgram (real := real) g d operand fpcr merge seed) := by
  unfold SimdOddNarrow.loopProgram
  refine CertiFFI.Card.Execution.Release.Export.Access.FpStop.rangeTransfer _ _ _ _ (fun _ _ _ hk => ?_) (oddWrite g d merge)
  unfold SimdOddNarrow.stepProg
  exact IsaWitness.Release.Export.Access.FpOnly.lower (FpOnly.convertWithMode (real := real) _ _ _ _ _) fun _ => hk _

theorem odd_body (g : SimdOddNarrow.Shape) (d n : Fin 32) :
    FpStop (.peek (Impl.SimdReg.readV n (2 * g.width)) (fun operand =>
      .peek fpcrAt (SimdOddNarrow.mergeProg (real := real) g d operand))) := by
  refine IsaWitness.Release.Export.Access.FpStop.peek fun operand => IsaWitness.Release.Export.Access.FpStop.peek fun fpcr => ?_
  have res : ∀ merge, FpStop (SimdOddNarrow.resultProg (real := real) g d operand fpcr merge) := by
    intro merge
    unfold SimdOddNarrow.resultProg
    split
    · exact IsaWitness.Release.Export.Access.FpStop.peek fun _ => oddLoop g d operand fpcr true _
    · exact oddLoop g d operand fpcr false _
  show FpStop (SimdOddNarrow.mergeProg (real := real) g d operand fpcr)
  unfold SimdOddNarrow.mergeProg
  split
  · exact CertiFFI.Card.Execution.Release.Export.Access.FpStop.merging (fun _ => fpcr) (k := SimdOddNarrow.resultProg (real :=
      real) g d operand fpcr) res
  · exact res false

def formsFpWidth : List Form :=
  [Fcvtl.form, Fcvtn.form, FcvtxnScalar.form, FcvtxnVector.form]

theorem checkedFpWidth [RestoreComposeMono.Facts] (tr : TrapProjection) :
    CheckedAccess formsFpWidth := by
  refine
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons Fcvtl.data rfl Fcvtl.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons Fcvtn.data rfl Fcvtn.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FcvtxnScalar.data rfl FcvtxnScalar.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FcvtxnVector.data rfl FcvtxnVector.body rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.nil
  · intro W x R _ _ b a
    unfold Fcvtl.body
    erw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
    apply IsaWitness.Release.Export.Access.AccessExit.checkAdvSimd tr
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.of_fpStop
    apply widen_body
  · intro W x R _ _ b a
    unfold Fcvtn.body
    erw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
    apply IsaWitness.Release.Export.Access.AccessExit.checkAdvSimd tr
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.of_fpStop
    apply narrow_body
  · intro W x R _ _ b a
    unfold FcvtxnScalar.body
    erw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    unfold FcvtxnScalar.tail
    split
    · exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
    apply IsaWitness.Release.Export.Access.AccessExit.checkAdvSimd tr
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.of_fpStop
    apply odd_body
  · intro W x R _ _ b a
    unfold FcvtxnVector.body
    erw [IsaWitness.Forms.Impl.Case.ofLawful_prog]
    unfold FcvtxnVector.tail
    split
    · exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
    apply IsaWitness.Release.Export.Access.AccessExit.checkAdvSimd tr
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.of_fpStop
    apply odd_body

end CertiFFI.Card.Execution.Release.Export.Access
