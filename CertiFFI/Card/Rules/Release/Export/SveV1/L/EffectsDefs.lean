/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.SveV1.LV2
public import IsaWitness.Cycle.Interface.SveV1.MExit
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.DataVATraceV3

@[expose] public noncomputable section

open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std.UserView
open Leak
set_option autoImplicit false

variable {s f x u z t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} {idx : Int}
    {p : BytePlan}

def LoadEffectsBI (s t : State) (w : BitVec 32) : Prop :=
  let p := planOf s w false true
  (t.regs.PSTATE.EL = EL0 ∧ Observed dataVATraceV3 s t p false p.lanes ∧
    ∀ i < p.vlBits / 8, i ∉ p.lanes →
      ((projRegsSve t).zfull (w.extractLsb' 0 5).toFin).extractLsb' (8 * i) 8 = 0#8) ∨
  TransferFault dataVATraceV3 s t p false ∧ t.regs.PSTATE.EL ≠ EL0 ∧ LoadFacts.entryZ s t

end CertiFFI.Card.Rules.Std.SveV1
