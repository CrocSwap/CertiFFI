/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.B.Dispatch
public import IsaWitness.Release.Export.SveGateFrame
public import IsaWitness.Release.Export.SveBaseLog
public import IsaWitness.Release.Export.SveV1.V.Fetch
public import IsaWitness.Release.Export.SveV1.P.Decode
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Step.Export.S3Undef

open IsaWitness.Std.SveV1 (byteDispatchBy bytePath)
public section
open IsaWitness.Std.SveV1
open IsaWitness.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std.Cycle IsaWitness.Std.SimdLength IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.ModelIface.Step.SveV1
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
attribute [local instance] stepSupplier
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 800000

theorem byteDispatch {real : Type} [SailReal real] {key : DeltaKey}
    (p : Program key) (step : Step p) (body : Bool → p.Fields → Prog)
    (casesEq : p.cases = IsaWitness.Forms.Impl.EodCases.cases body key.desc.see [])
    (fields : p.Fields) (x : State) (ready : Ready key x) (matched : MatchesChipFull gb10 x.regs)
    (ram : DataMemoryBacked x) (mem : Mem.Store.MemPremises x) (inv : ExecInvW [] x x)
    (invalid : Bool) (k : Nat → Prog)
    (form : ∀ b, body b fields = withVL fun vl => gate b (EodCases.eodW b
      (if invalid then undefinedBody else checkSVE (k vl))))
    (finish : invalid = false → ∀ u, DataMemoryBacked u → Mem.Store.MemPremises u →
      ExecInvW [] u u → ∀ e t, (k (lengthAt u.regs).toNat).run u = .error (.User e) t →
        e = .Error_ExceptionTaken ()) :
    let s := {x with regs := Register.SEE.set key.desc.see x.regs}
    let result := (__DecodeExecute (real := real) .__A64 (p.encode fields) : SailM Unit) x
    (∃ v, GateFrame s v ∧ BodyPath v result ∧ BeforeEntry v result) ∨
      (invalid = false ∧ ∃ u, GateFrame s u ∧
        result = (k (lengthAt u.regs).toNat).run u) := by
  exact byteDispatchBy p step body casesEq fields x ready matched ram mem inv invalid k form
    finish (fun s result => ∃ v, GateFrame s v ∧ BodyPath v result ∧ BeforeEntry v result)
      (fun b s _ => bytePath k invalid b s)

end CertiFFI.Card.Rules.Std.SveV1
