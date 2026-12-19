/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Translate
set_option autoImplicit false

/-- The EL0 fetch walk of `x` reads only backed, non-device descriptor bytes. -/
def FetchBacked (u : State) (x : BitVec 64) : Prop :=
  ∀ c, cfgAt u x = some c → ∀ a ∈ (translate c
      (memOf u) IsaWitness.Std.UserView.fetchAccess x).reads, ∀ i < 8,
    (u.mem.get? (a + i)).isSome ∧ isMMIO (a + i) = false

/-- **The code image** `img` (length `len`) at `base` in the EL0 views of `u`. -/
def CodeImg (u : State) (base : BitVec 64) (len : Nat) (img : Nat → BitVec 8) : Prop :=
  ∀ i < len, el0ReadByte? u (base + BitVec.ofNat 64 i) = some (img i) ∧
    (el0FetchPA? u (base + BitVec.ofNat 64 i)).isSome ∧ FetchBacked u (base + BitVec.ofNat 64 i)

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
