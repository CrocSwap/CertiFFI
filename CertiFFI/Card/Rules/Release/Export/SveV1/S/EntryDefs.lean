/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.SveV1.S
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.DataVATraceV3

@[expose] public noncomputable section

open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std

namespace CertiFFI.Card.Rules.Std.SveV1
open Leak

set_option autoImplicit false

def StoreEffectWith (failed : State → Prop) (s x : State) (w : BitVec 32) (p : BytePlan)
    (res : EStateM.Result (Sail.Error exception) State Unit) : Prop :=
  (∃ t, res = .ok () t ∧ Observed dataVATraceV3 x t p true p.lanes ∧
    (DescDisjoint s → El0PAInjOn s (fun a => a ∈ p.lanes.map p.va) →
      ∀ i ∈ p.lanes, ∀ pa, el0WritePA? s (p.va i) = some pa →
        t.mem.get? pa = some (sourceByte s w p i))) ∨
  ∃ t, res = .error (.User (.Error_ExceptionTaken ())) t ∧
    failed t

def StoreEffect (s x : State) (w : BitVec 32) (p : BytePlan)
    (res : EStateM.Result (Sail.Error exception) State Unit) : Prop :=
  StoreEffectWith (fun t => ∃ n ≤ p.lanes.length,
    Observed dataVATraceV3 x t p true (p.lanes.take n)) s x w p res

end CertiFFI.Card.Rules.Std.SveV1
