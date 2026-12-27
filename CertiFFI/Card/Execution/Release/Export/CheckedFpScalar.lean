/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.CheckedFpCompare
public import IsaWitness.Release.Export.UserFpOnlyPrecision

/-! # User L2 (M9) Scalar arithmetic and precision forms. -/

open IsaWitness.Release.Export.Access (AccessExit CheckedAccess FpEntry FpStop TrapProjection)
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

open IsaWitness.Forms.Impl.Forms.ScalarFP.NegatedArithmetic

section
variable {real : Type} [SailReal real]
theorem FpStop.negate (fmt : Format) (b : Bool) (op : BitVec fmt.bits)
    {k : BitVec fmt.bits → Prog} (hk : ∀ a, FpStop (k a)) :
    FpStop (negateProg (real := real) fmt b op k) := by
  unfold negateProg
  split
  · apply IsaWitness.Release.Export.Access.FpStop.peek
    intro ctrl
    exact IsaWitness.Release.Export.Access.FpOnly.lower (FpOnly.sign (real := real) true fmt op ctrl) hk
  · exact hk op

variable [SailReal.Laws real]

theorem FpStop.fusedCore (fmt : Format) (negN negA : Bool) (d : Fin 32)
    (a n m : BitVec fmt.bits) (ctrl : BitVec 64) (seed : BitVec 128) :
    FpStop (fusedProgCore (real := real) fmt negN negA d a n m ctrl seed) := by
  unfold fusedProgCore
  apply CertiFFI.Card.Execution.Release.Export.Access.FpStop.negate
  intro x
  apply CertiFFI.Card.Execution.Release.Export.Access.FpStop.negate
  intro y
  exact IsaWitness.Release.Export.Access.FpOnly.lower (FpOnly.fpMulAdd (real := real) fmt x y m ctrl true) (IsaWitness.Release.Export.Access.FpStop.finish fmt d seed)

theorem FpStop.mulCore (fmt : Format) (d : Fin 32) (n m : BitVec fmt.bits)
    (ctrl : BitVec 64) (seed : BitVec 128) :
    FpStop (mulProgCore (real := real) fmt d n m ctrl seed) := by
  unfold mulProgCore
  apply IsaWitness.Release.Export.Access.FpOnly.lower (FpOnly.fpMul (real := real) fmt n m ctrl)
  intro v
  exact CertiFFI.Card.Execution.Release.Export.Access.FpStop.negate (real := real) fmt true v (IsaWitness.Release.Export.Access.FpStop.finish fmt d seed)

end

section
variable {W : Footprint} {x : State} (tr : TrapProjection)
include tr
omit [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [FpEntry] in
theorem AccessExit.negBody {α : Type} (src : Fin 32) (ops : Regs → α)
    {core : α → BitVec 64 → BitVec 128 → Prog}
    (h : ∀ a c s, FpStop (core a c s)) :
    AccessExit W x (NegatedArithmetic.bodyProg src ops core) := by
  unfold NegatedArithmetic.bodyProg
  apply IsaWitness.Release.Export.Access.AccessExit.checkFpen tr
  apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.of_fpStop
  apply IsaWitness.Release.Export.Access.FpStop.peek
  intro a
  apply IsaWitness.Release.Export.Access.FpStop.peek
  intro c
  apply CertiFFI.Card.Execution.Release.Export.Access.FpStop.merging
  intro b
  cases b
  · exact h a c _
  · exact IsaWitness.Release.Export.Access.FpStop.peek (h a c)

variable (real : Type) [SailReal real] [SailReal.Laws real]

theorem AccessExit.fadd (f : Fadd.Fields) : AccessExit W x (Fadd.program real f) := by
  unfold Fadd.program
  apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.format
  intro fmt
  apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.calc tr
  intro a c
  apply FpOnly.fpAdd

theorem AccessExit.fsub (f : Fsub.Fields) : AccessExit W x (Fsub.program real f) := by
  unfold Fsub.program
  apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.format
  intro fmt
  apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.calc tr
  intro a c
  apply FpOnly.fpSub

theorem AccessExit.fmul (f : Fmul.Fields) : AccessExit W x (Fmul.program real f) := by
  unfold Fmul.program
  apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.format
  intro fmt
  apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.calc tr
  intro a c
  apply FpOnly.fpMul

theorem AccessExit.fdiv (f : Fdiv.Fields) : AccessExit W x (Fdiv.program real f) := by
  unfold Fdiv.program
  apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.format
  intro fmt
  apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.calc tr
  intro a c
  apply FpOnly.fpDiv

theorem AccessExit.fmadd (f : Fmadd.Fields) : AccessExit W x (Fmadd.program real f) := by
  unfold Fmadd.program
  apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.format
  intro fmt
  apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.calc tr
  intro a c
  apply FpOnly.fpMulAdd

end

omit [RestoreAlg.Facts] [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [FpEntry] in
theorem AccessExit.negSelect {W : Footprint} {x : State}
    (tr : TrapProjection) (b : Bool) (ft : BitVec 2)
    {k : Format → Prog} (h : ∀ fmt, AccessExit W x (k fmt)) :
    AccessExit W x (selectProgram b ft k) := by
  have no : AccessExit W x (reject b) := CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
  unfold selectProgram
  cases Format.select ft with
  | none => exact no
  | some fmt =>
    cases fmt with
    | half => exact IsaWitness.Release.Export.Access.AccessExit.closed.test (h .half) no
    | single => exact h .single
    | double => exact h .double

variable [RestoreComposeMono.Facts]

def formsFpArithmetic : List Form :=
  [Fadd.form, Fsub.form, Fmul.form, Fdiv.form, Fmadd.form]

theorem checkedFpArithmetic (tr : TrapProjection) : CheckedAccess formsFpArithmetic := by
  refine
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons Fadd.data rfl
      (fun R _ b a => Impl.EodCases.eodW b (Fadd.exec.total.prog R a)) rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons Fsub.data rfl
      (fun R _ b a => Impl.EodCases.eodW b (Fsub.exec.total.prog R a)) rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons Fmul.data rfl
      (fun R _ b a => Impl.EodCases.eodW b (Fmul.exec.total.prog R a)) rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons Fdiv.data rfl
      (fun R _ b a => Impl.EodCases.eodW b (Fdiv.exec.total.prog R a)) rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons Fmadd.data rfl
      (fun R _ b a => Impl.EodCases.eodW b (Fmadd.exec.total.prog R a)) rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.nil
  · intro W x R _ _ b a
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
    simp only [LawfulStep.LawfulExecSpec.total]
    erw [Impl.Case.ofLawful_prog]
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.fadd tr R a
  · intro W x R _ _ b a
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
    simp only [LawfulStep.LawfulExecSpec.total]
    erw [Impl.Case.ofLawful_prog]
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.fsub tr R a
  · intro W x R _ _ b a
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
    simp only [LawfulStep.LawfulExecSpec.total]
    erw [Impl.Case.ofLawful_prog]
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.fmul tr R a
  · intro W x R _ _ b a
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
    simp only [LawfulStep.LawfulExecSpec.total]
    erw [Impl.Case.ofLawful_prog]
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.fdiv tr R a
  · intro W x R _ _ b a
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
    simp only [LawfulStep.LawfulExecSpec.total]
    erw [Impl.Case.ofLawful_prog]
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.fmadd tr R a

def formsFpNegPrecision : List Form :=
  [Fmsub.form, Fnmadd.form, Fnmsub.form, Fnmul.form, Fcvt.form]

theorem checkedFpNegPrecision (tr : TrapProjection) : CheckedAccess formsFpNegPrecision := by
  refine
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons Fmsub.data rfl Fmsub.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons Fnmadd.data rfl Fnmadd.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons Fnmsub.data rfl Fnmsub.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons Fnmul.data rfl Fnmul.body rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons Fcvt.data rfl Fcvt.body rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.nil
  · intro W x R _ _ b a
    unfold Fmsub.body
    erw [Impl.Case.ofLawful_prog]
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.negSelect tr
    intro fmt
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.negBody tr
    intro args ctrl seed
    apply CertiFFI.Card.Execution.Release.Export.Access.FpStop.fusedCore
  · intro W x R _ _ b a
    unfold Fnmadd.body
    erw [Impl.Case.ofLawful_prog]
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.negSelect tr
    intro fmt
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.negBody tr
    intro args ctrl seed
    apply CertiFFI.Card.Execution.Release.Export.Access.FpStop.fusedCore
  · intro W x R _ _ b a
    unfold Fnmsub.body
    erw [Impl.Case.ofLawful_prog]
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.negSelect tr
    intro fmt
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.negBody tr
    intro args ctrl seed
    apply CertiFFI.Card.Execution.Release.Export.Access.FpStop.fusedCore
  · intro W x R _ _ b a
    unfold Fnmul.body
    erw [Impl.Case.ofLawful_prog]
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.negSelect tr
    intro fmt
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
    apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.negBody tr
    intro args ctrl seed
    apply CertiFFI.Card.Execution.Release.Export.Access.FpStop.mulCore
  · intro W x R _ _ b a
    unfold Fcvt.body
    erw [Impl.Case.ofLawful_prog]
    unfold Fcvt.tail
    split
    · exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr b IsaWitness.Release.Export.Access.AccessExit.undefined
    · apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.eodW tr
      apply CertiFFI.Card.Execution.Release.Export.Access.AccessExit.calc tr
      intro op ctrl
      apply FpOnly.convertPrecision

def formsFpScalar : List Form :=
  formsFpArithmetic ++ formsFpNegPrecision ++ formsFpCompareSign

theorem checkedFpScalar (tr : TrapProjection) : CheckedAccess formsFpScalar :=
  ((checkedFpArithmetic tr).append (checkedFpNegPrecision tr)).append (checkedFpCompareSign tr)

end CertiFFI.Card.Execution.Release.Export.Access
