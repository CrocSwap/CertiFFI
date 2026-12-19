/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.CheckedFpCompare
public import IsaWitness.Release.Export.UserFpOnlyPrecision

/-! # User L2 (M9) Scalar arithmetic and precision forms. -/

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
  · apply FpStop.peek
    intro ctrl
    exact FpOnly.lower (FpOnly.sign (real := real) true fmt op ctrl) hk
  · exact hk op

variable [SailReal.Laws real]

theorem FpStop.fusedCore (fmt : Format) (negN negA : Bool) (d : Fin 32)
    (a n m : BitVec fmt.bits) (ctrl : BitVec 64) (seed : BitVec 128) :
    FpStop (fusedProgCore (real := real) fmt negN negA d a n m ctrl seed) := by
  unfold fusedProgCore
  apply FpStop.negate
  intro x
  apply FpStop.negate
  intro y
  exact FpOnly.lower (FpOnly.fpMulAdd (real := real) fmt x y m ctrl true) (FpStop.finish fmt d seed)

theorem FpStop.mulCore (fmt : Format) (d : Fin 32) (n m : BitVec fmt.bits)
    (ctrl : BitVec 64) (seed : BitVec 128) :
    FpStop (mulProgCore (real := real) fmt d n m ctrl seed) := by
  unfold mulProgCore
  apply FpOnly.lower (FpOnly.fpMul (real := real) fmt n m ctrl)
  intro v
  exact FpStop.negate (real := real) fmt true v (FpStop.finish fmt d seed)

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
  apply AccessExit.checkFpen tr
  apply AccessExit.of_fpStop
  apply FpStop.peek
  intro a
  apply FpStop.peek
  intro c
  apply FpStop.merging
  intro b
  cases b
  · exact h a c _
  · exact FpStop.peek (h a c)

variable (real : Type) [SailReal real] [SailReal.Laws real]

theorem AccessExit.fadd (f : Fadd.Fields) : AccessExit W x (Fadd.program real f) := by
  unfold Fadd.program
  apply AccessExit.format
  intro fmt
  apply AccessExit.calc tr
  intro a c
  apply FpOnly.fpAdd

theorem AccessExit.fsub (f : Fsub.Fields) : AccessExit W x (Fsub.program real f) := by
  unfold Fsub.program
  apply AccessExit.format
  intro fmt
  apply AccessExit.calc tr
  intro a c
  apply FpOnly.fpSub

theorem AccessExit.fmul (f : Fmul.Fields) : AccessExit W x (Fmul.program real f) := by
  unfold Fmul.program
  apply AccessExit.format
  intro fmt
  apply AccessExit.calc tr
  intro a c
  apply FpOnly.fpMul

theorem AccessExit.fdiv (f : Fdiv.Fields) : AccessExit W x (Fdiv.program real f) := by
  unfold Fdiv.program
  apply AccessExit.format
  intro fmt
  apply AccessExit.calc tr
  intro a c
  apply FpOnly.fpDiv

theorem AccessExit.fmadd (f : Fmadd.Fields) : AccessExit W x (Fmadd.program real f) := by
  unfold Fmadd.program
  apply AccessExit.format
  intro fmt
  apply AccessExit.calc tr
  intro a c
  apply FpOnly.fpMulAdd

end

omit [RestoreAlg.Facts] [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [FpEntry] in
theorem AccessExit.negSelect {W : Footprint} {x : State}
    (tr : TrapProjection) (b : Bool) (ft : BitVec 2)
    {k : Format → Prog} (h : ∀ fmt, AccessExit W x (k fmt)) :
    AccessExit W x (selectProgram b ft k) := by
  have no : AccessExit W x (reject b) := AccessExit.eodW tr b AccessExit.undefined
  unfold selectProgram
  cases Format.select ft with
  | none => exact no
  | some fmt =>
    cases fmt with
    | half => exact AccessExit.closed.test (h .half) no
    | single => exact h .single
    | double => exact h .double

variable [RestoreComposeMono.Facts]

def formsFpArithmetic : List Form :=
  [Fadd.form, Fsub.form, Fmul.form, Fdiv.form, Fmadd.form]

theorem checkedFpArithmetic (tr : TrapProjection) : CheckedAccess formsFpArithmetic := by
  refine
    CheckedAccess.realCons Fadd.data rfl
      (fun R _ b a => Impl.EodCases.eodW b (Fadd.exec.total.prog R a)) rfl ?_ <|
    CheckedAccess.realCons Fsub.data rfl
      (fun R _ b a => Impl.EodCases.eodW b (Fsub.exec.total.prog R a)) rfl ?_ <|
    CheckedAccess.realCons Fmul.data rfl
      (fun R _ b a => Impl.EodCases.eodW b (Fmul.exec.total.prog R a)) rfl ?_ <|
    CheckedAccess.realCons Fdiv.data rfl
      (fun R _ b a => Impl.EodCases.eodW b (Fdiv.exec.total.prog R a)) rfl ?_ <|
    CheckedAccess.realCons Fmadd.data rfl
      (fun R _ b a => Impl.EodCases.eodW b (Fmadd.exec.total.prog R a)) rfl ?_ <|
    CheckedAccess.nil
  · intro W x R _ _ b a
    apply AccessExit.eodW tr
    simp only [LawfulStep.LawfulExecSpec.total]
    erw [Impl.Case.ofLawful_prog]
    exact AccessExit.fadd tr R a
  · intro W x R _ _ b a
    apply AccessExit.eodW tr
    simp only [LawfulStep.LawfulExecSpec.total]
    erw [Impl.Case.ofLawful_prog]
    exact AccessExit.fsub tr R a
  · intro W x R _ _ b a
    apply AccessExit.eodW tr
    simp only [LawfulStep.LawfulExecSpec.total]
    erw [Impl.Case.ofLawful_prog]
    exact AccessExit.fmul tr R a
  · intro W x R _ _ b a
    apply AccessExit.eodW tr
    simp only [LawfulStep.LawfulExecSpec.total]
    erw [Impl.Case.ofLawful_prog]
    exact AccessExit.fdiv tr R a
  · intro W x R _ _ b a
    apply AccessExit.eodW tr
    simp only [LawfulStep.LawfulExecSpec.total]
    erw [Impl.Case.ofLawful_prog]
    exact AccessExit.fmadd tr R a

def formsFpNegPrecision : List Form :=
  [Fmsub.form, Fnmadd.form, Fnmsub.form, Fnmul.form, Fcvt.form]

theorem checkedFpNegPrecision (tr : TrapProjection) : CheckedAccess formsFpNegPrecision := by
  refine
    CheckedAccess.realCons Fmsub.data rfl Fmsub.body rfl ?_ <|
    CheckedAccess.realCons Fnmadd.data rfl Fnmadd.body rfl ?_ <|
    CheckedAccess.realCons Fnmsub.data rfl Fnmsub.body rfl ?_ <|
    CheckedAccess.realCons Fnmul.data rfl Fnmul.body rfl ?_ <|
    CheckedAccess.realCons Fcvt.data rfl Fcvt.body rfl ?_ <|
    CheckedAccess.nil
  · intro W x R _ _ b a
    unfold Fmsub.body
    erw [Impl.Case.ofLawful_prog]
    apply AccessExit.negSelect tr
    intro fmt
    apply AccessExit.eodW tr
    apply AccessExit.negBody tr
    intro args ctrl seed
    apply FpStop.fusedCore
  · intro W x R _ _ b a
    unfold Fnmadd.body
    erw [Impl.Case.ofLawful_prog]
    apply AccessExit.negSelect tr
    intro fmt
    apply AccessExit.eodW tr
    apply AccessExit.negBody tr
    intro args ctrl seed
    apply FpStop.fusedCore
  · intro W x R _ _ b a
    unfold Fnmsub.body
    erw [Impl.Case.ofLawful_prog]
    apply AccessExit.negSelect tr
    intro fmt
    apply AccessExit.eodW tr
    apply AccessExit.negBody tr
    intro args ctrl seed
    apply FpStop.fusedCore
  · intro W x R _ _ b a
    unfold Fnmul.body
    erw [Impl.Case.ofLawful_prog]
    apply AccessExit.negSelect tr
    intro fmt
    apply AccessExit.eodW tr
    apply AccessExit.negBody tr
    intro args ctrl seed
    apply FpStop.mulCore
  · intro W x R _ _ b a
    unfold Fcvt.body
    erw [Impl.Case.ofLawful_prog]
    unfold Fcvt.tail
    split
    · exact AccessExit.eodW tr b AccessExit.undefined
    · apply AccessExit.eodW tr
      apply AccessExit.calc tr
      intro op ctrl
      apply FpOnly.convertPrecision

def formsFpScalar : List Form :=
  formsFpArithmetic ++ formsFpNegPrecision ++ formsFpCompareSign

theorem checkedFpScalar (tr : TrapProjection) : CheckedAccess formsFpScalar :=
  ((checkedFpArithmetic tr).append (checkedFpNegPrecision tr)).append (checkedFpCompareSign tr)

end CertiFFI.Card.Execution.Release.Export.Access
