/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.Dit.EndDefs
@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Model
namespace CertiFFI.Card.Rules.Release.TwoRun.Dit
set_option autoImplicit false

/-- Word-specific results at retirement, relative to the execution input. -/
def Effect (o : Op) (s t : State) : Prop :=
  match o with
  | .save d =>
    t.regs.gpr = (Forms.AddSubShift.writeX64 d
      (0#39 +++ s.regs.PSTATE.DIT +++ 0#24) s.regs).gpr ∧
    t.regs.PSTATE.DIT = s.regs.PSTATE.DIT
  | .restore d =>
    t.regs.PSTATE.DIT = BitVec.access (Forms.AddSubShift.rd64 d s.regs) 24 ∧
    t.regs.gpr = s.regs.gpr
  | .setBit b => t.regs.PSTATE.DIT = b ∧ t.regs.gpr = s.regs.gpr
  | .flags d =>
    let x := Forms.AddSubShift.rd64 d s.regs
    t.regs.PSTATE.DIT = s.regs.PSTATE.DIT ∧ t.regs.gpr = s.regs.gpr ∧
    t.regs.PSTATE.N = BitVec.access x 31 ∧ t.regs.PSTATE.Z = BitVec.access x 30 ∧
    t.regs.PSTATE.C = BitVec.access x 29 ∧ t.regs.PSTATE.V = BitVec.access x 28

/-- Actual execution and the standard A64 user epilogue. Fetch and userMid precede this. -/
def Runs (real : Type) [SailReal real] (o : Op) (s : State) : Prop :=
  (__DecodeExecute (real := real) .__A64 o.word : SailM Unit) s = .ok () (o.result s) ∧
    ∃ t, Retired o s t ∧ Effect o s t

end CertiFFI.Card.Rules.Release.TwoRun.Dit
