/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.Class
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Restore
public import IsaWitness.ModelIface.Step.Interface.UserEndFrame

@[expose] public section

namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std

set_option autoImplicit false
namespace V
open IsaWitness.Forms.Impl
end V
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
namespace U

def ux : IsaWitness.Forms.Impl.Forms.MaskImmediate.Fields := ⟨1#1, 1#1, 63#6, 63#6, 8#5, 0#5⟩

end U
namespace P
open CertiFFI.Card.Rules.Release.Export.SvebM1b
end P

/-- The region of an `n`-instruction straight-line body at `base`. -/
def InLine (base : BitVec 64) (n : Nat) (pc : BitVec 64) : Prop :=
  ∃ k, k < n ∧ pc = base + BitVec.ofNat 64 (4 * k)

/-- The straight-line invariant: at index `k` the body invariant, at `ret` the final one. -/
def LineI (base : BitVec 64) (n : Nat) (ret : BitVec 64) (Inv : Nat → State → Prop)
    (Fin : State → Prop) (pc : BitVec 64) (s : State) : Prop :=
  (∃ k, k < n ∧ pc = base + BitVec.ofNat 64 (4 * k) ∧ Inv k s) ∨ (pc = ret ∧ Fin s)

/-- The rank: instructions left. -/
def lineRank (base : BitVec 64) (n : Nat) (pc : BitVec 64) (_ : State) : Nat :=
  n - (pc - base).toNat / 4

section KitHend
end KitHend
end CertiFFI.Card.Rules.Release.Export.SvebM1b
