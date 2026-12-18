/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.Class
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.ModelIface.Arch.Export.S6
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.Internal.S4Proofs.HaltedOff
public import IsaWitness.ModelIface.Arch.Interface.S3Fetch
public import IsaWitness.ModelIface.Arch.Interface.S3Interrupt
public import IsaWitness.ModelIface.Step.Interface.S3SyncEnd

@[expose] public section
open IsaWitness.ModelIface.Model

set_option autoImplicit false
namespace CertiFFI.Card.Rules.Release.Export.CardFetchOk

open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.ModelIface.Arch.S3Fetch

section fetchMapped
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
  [IsaWitness.ModelIface.ModelFacts.ForArch] [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  {inv : InventoryWitnesses} {u : State} {c : Translate.Cfg} {acc : AccessDescriptor}

/-- The fetch translation's all-alternatives-succeed premise at `u`'s PC (the `mapped` arm of
`FetchTranslationOutcome`). -/
abbrev FetchAllOk (u : State) (c : Translate.Cfg) (acc : AccessDescriptor) : Prop :=
  ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc true)
      u.regs._PC).alts,
    ∃ pa a g p, alt.outcome = .ok pa a g p ∧
      (∀ i < 4, Translate.isMMIO (pa + i) = false) ∧ pa + 4 < 2 ^ 56 ∧
      (∀ i < 4, ((Translate.applyUpdate c.ee u.mem alt.update).get? (pa + i)).isSome)

end fetchMapped
end CertiFFI.Card.Rules.Release.Export.CardFetchOk
end
