/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.ReadAccess
public import IsaWitness.Cycle.Export.UserReadMapping
public import IsaWitness.ModelIface.Step.Export.InstructionData.FlatAccess

@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.ReadReadyView
open IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle IsaWitness.ModelIface.Model
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint)
set_option autoImplicit false

/-- **The statement of `readReady_of_view`.** -/
def ReadReadyOfView : Prop :=
  ∀ (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat) (pair : Bool),
    DataMemoryBacked s → MemPremises s → ReadDescDisjoint s →
    DataLoadAcc acc → AccScope acc → MachineScope s acc →
    (∀ i < n, (el0ReadByte? s (va + BitVec.ofNat 64 i)).isSome) →
    (isAligned va n = false → ∀ i < n, UnalignedReadOk s (va + BitVec.ofNat 64 i)) →
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) → (pair = true → n = 8 ∨ n = 16) →
    ((acc.acqsc || acc.acqpc || acc.relsc) = true → isAligned va n = true) →
    va.toNat + n ≤ 2 ^ 55 →
    Leak.ReadReady s va acc n pair

end CertiFFI.Card.Rules.Release.Export.ReadReadyView
