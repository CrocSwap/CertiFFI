/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Memory.Translation.AsyncRun
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.AsyncScope
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.FetchAccRegs
public import CertiFFI.Card.Execution.Assumptions.Premises
public import IsaWitness.ModelIface.Arch.Export.UserAsync
public import CertiFFI.Card.Execution.Cycle.Export.MemFetchAsync

open IsaWitness.Release.Export.Assumptions (RunPremises)
open IsaWitness.Release.Export.Proof.Translation (CodeBytesKept WalkBytesKept)
@[expose] public noncomputable section
open CertiFFI.Card.Execution.Assumptions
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

theorem RunPremises.fault_of_walk_kept (h : RunPremises s c acc)
    (regs : t.regs = s.regs) (kept : WalkBytesKept s t s.regs._PC acc c)
    {kind : FaultKind} {level : Nat}
    (bad : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
      alt.outcome = .fault kind level)
    (ne : (translate c (memOf s) (accessOf acc true) s.regs._PC).alts ≠ []) :
    ∃ a, accessOf a true = accessOf acc true ∧ RunPremises t c a ∧
      (∃ alt ∈ (translate c (memOf t) (accessOf a true) t.regs._PC).alts,
        alt.outcome = .fault kind level) ∧
      ∀ alt ∈ (translate c (memOf t) (accessOf a true) t.regs._PC).alts,
        alt.outcome = .fault kind level := by
  obtain ⟨a, eq, ht⟩ := IsaWitness.Std.Release.RunPremises.exists_of_walk_kept h regs kept (by
    intro alt ha pa attrs g p ok
    rw [bad alt ha] at ok
    cases ok)
  refine ⟨a, eq, ht, ?_⟩
  rw [regs, eq, kept.walk]
  obtain ⟨alt, ha⟩ := List.exists_mem_of_ne_nil _ ne
  exact ⟨⟨alt, ha, bad alt ha⟩, bad⟩

end CertiFFI.Card.Execution.Std.Release
