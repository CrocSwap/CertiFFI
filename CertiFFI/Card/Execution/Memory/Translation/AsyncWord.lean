/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Memory.Translation.AsyncWord
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Execution.Memory.Translation.AsyncRun

open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open IsaWitness.Release.Export.Assumptions (ChipPremises)
open IsaWitness.Release.Export.Proof.Translation (CodeBytesKept WalkBytesKept)
@[expose] public noncomputable section
open OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Std
open IsaWitness.Std.Release
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Translate IsaWitness.Std.Mem IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.User.Translation CertiFFI.Card.Execution.Proof.Translation

namespace CertiFFI.Card.Execution.Std.Release
set_option autoImplicit false
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
variable {s t : State} {acc : AccessDescriptor} {c : Cfg}
variable {canon inv : InventoryWitnesses}

theorem L1CycleStartPremises357S.of_local_change (h : L1CycleStartPremises357S canon inv s c acc)
    (regs : t.regs = s.regs) (kept : WalkBytesKept s t s.regs._PC acc c)
    (code : CodeBytesKept s t c acc) (chip : ChipPremises t) (os : OsMaintainedPremises t) :
    ∃ a, accessOf a true = accessOf acc true ∧ L1CycleStartPremises357S canon inv t c a := by
  obtain ⟨a, eq, hRun⟩ := IsaWitness.Std.Release.RunPremises.of_local_change h.runState regs kept code
  exact ⟨a, eq, chip, os, IsaWitness.Std.Release.WordPremises357S.of_local_change h.word regs kept code eq, hRun⟩

end CertiFFI.Card.Execution.Std.Release
