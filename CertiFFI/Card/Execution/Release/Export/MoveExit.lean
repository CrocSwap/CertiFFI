/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.GprFpExit

open IsaWitness.Release.Export.Access (AccessExit CheckedAccess TrapProjection)
open IsaWitness.Release.Export.Access.AccessExit (checkFpen closed)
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


namespace AccessExit
variable {W : Footprint} {x : State} (tr : TrapProjection)
include tr

theorem move (fmt : Format) (d : Fin 32) (source : Move.Source) :
    AccessExit W x (Move.program fmt d source) := by
  unfold Move.program
  exact checkFpen tr (of_fpStop (IsaWitness.Release.Export.Access.FpStop.control.bumps _ (IsaWitness.Release.Export.Access.FpStop.writeV _ _)))

theorem moveReg (fmt : Format) (d n : Fin 32) : AccessExit W x (Fmov.move fmt d n) := by
  unfold Fmov.move
  exact checkFpen tr (of_fpStop (IsaWitness.Release.Export.Access.FpStop.peek (IsaWitness.Release.Export.Access.FpStop.finish fmt d 0)))

theorem moveGen (k : FmovGen.Kind) (itoF : Bool) (d n : BitVec 5) :
    AccessExit W x (FmovGen.program k itoF d n) := by
  unfold FmovGen.program
  apply checkFpen tr
  apply of_fpStop
  apply IsaWitness.Release.Export.Access.FpStop.peek
  intro fpcr
  apply CertiFFI.Card.Execution.Release.Export.Access.FpStop.merging
  intro _
  apply IsaWitness.Release.Export.Access.FpStop.control.bumps
  unfold FmovGen.movBody
  split
  · apply IsaWitness.Release.Export.Access.FpStop.peek
    intro v
    cases k <;> rw [FmovGen.writeF] <;> exact IsaWitness.Release.Export.Access.FpStop.writeV _ _
  · exact IsaWitness.Release.Export.Access.FpStop.peek fun _ => CertiFFI.Card.Execution.Release.Export.Access.FpStop.of_returns (gpr_returns _ _ _)

theorem fmovGen {real : Type} [SailReal real] [SailReal.Laws real] (bti : Bool) (v :
    FmovGen.Fields) :
    AccessExit W x (FmovGen.body real bti v) := by
  unfold FmovGen.body
  erw [Impl.Case.ofLawful_prog]
  apply closed.bumps
  have good (k : FmovGen.Kind) : AccessExit W x (FmovGen.valid bti k v) :=
    eodW tr bti (moveGen tr _ _ _ _)
  have bad : AccessExit W x (FmovGen.invalid bti) := eodW tr bti IsaWitness.Release.Export.Access.AccessExit.undefined
  unfold FmovGen.tail
  repeat' first | exact bad | apply good | apply closed.test | split

theorem fmov (bti : Bool) (v : Fmov.Fields) :
    AccessExit W x (Fmov.body bti v) := by
  have good (fmt : Format) : AccessExit W x (Fmov.valid bti fmt v) :=
    closed.bumps _ (eodW tr bti (moveReg tr _ _ _))
  have bad : AccessExit W x (Fmov.invalid bti) := eodW tr bti IsaWitness.Release.Export.Access.AccessExit.undefined
  unfold Fmov.body
  cases Format.select v.ftype with
  | none => exact bad
  | some f => cases f with
    | half => exact closed.test (good .half) bad
    | single => exact good .single
    | double => exact good .double

theorem fcsel (bti : Bool) (v : Fcsel.Fields) :
    AccessExit W x (Fcsel.body bti v) := by
  have good (fmt : Format) : AccessExit W x (Fcsel.valid bti fmt v) :=
    eodW tr bti (move tr _ _ _)
  have bad : AccessExit W x (Fcsel.invalid bti) := eodW tr bti IsaWitness.Release.Export.Access.AccessExit.undefined
  unfold Fcsel.body
  cases Format.select v.ftype with
  | none => exact bad
  | some f => cases f with
    | half => exact closed.test (good .half) bad
    | single => exact good .single
    | double => exact good .double

theorem fmovimm (bti : Bool) (v : FmovImm.Fields) :
    AccessExit W x (FmovImm.body bti v) := by
  have good (fmt : Format) : AccessExit W x (FmovImm.valid bti fmt v) :=
    eodW tr bti (move tr _ _ _)
  have bad : AccessExit W x (FmovImm.invalid bti) := eodW tr bti IsaWitness.Release.Export.Access.AccessExit.undefined
  unfold FmovImm.body
  cases Format.select v.ftype with
  | none => exact bad
  | some f => cases f with
    | half => exact closed.test (good .half) bad
    | single => exact good .single
    | double => exact good .double

end AccessExit

def formsFpMoves : List Form :=
  [Fmov.form, Fcsel.form, FmovImm.form, FmovGen.form]

theorem checkedFpMoves [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    [RestoreComposeMono.Facts] (tr : TrapProjection) :
    CheckedAccess formsFpMoves := by
  refine
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons Fmov.data rfl (fun _ _ => Fmov.body) rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons Fcsel.data rfl (fun _ _ => Fcsel.body) rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FmovImm.data rfl (fun _ _ => FmovImm.body) rfl ?_ <|
    CertiFFI.Card.Execution.Release.Export.Access.CheckedAccess.realCons FmovGen.data rfl FmovGen.body rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.nil
  · intro W x R _ _ b v
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.fmov tr b v
  · intro W x R _ _ b v
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.fcsel tr b v
  · intro W x R _ _ b v
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.fmovimm tr b v
  · intro W x R _ _ b v
    exact CertiFFI.Card.Execution.Release.Export.Access.AccessExit.fmovGen (real := R) tr b v

end CertiFFI.Card.Execution.Release.Export.Access
