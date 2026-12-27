/- SPDX-License-Identifier: Apache-2.0 -/
module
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

theorem RunPremises.exists_of_walk_kept (h : RunPremises s c acc) (regs : t.regs = s.regs)
    (kept : WalkBytesKept s t s.regs._PC acc c)
    (code : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p → ∀ i < 4,
        ((applyUpdate c.ee t.mem alt.update).get? (pa + i)).isSome) :
    ∃ a, accessOf a true = accessOf acc true ∧ RunPremises t c a := by
  have sc : InScope s s.regs._PC acc c := by cases h.tr <;> assumption
  obtain ⟨a, ha, eq, scopeT⟩ :=
    IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.FetchAccRegs.fetchAcc_of_scope h.hacc (IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.AsyncScope.scope_of_walk sc regs kept.walk kept)
  refine ⟨a, eq, ?_⟩
  refine ⟨by rw [regs]; exact h.el0, by rw [regs]; exact h.aarch64,
    by rw [regs]; exact h.seeClean, by rw [regs]; exact h.noTx, ha, ?_, ?_,
    by rw [regs]; exact h.hnoReset, by rw [regs]; exact h.hnoIllegal⟩
  · rw [regs]
    cases h.tr with
    | mapped scope mem ok =>
      refine .mapped scopeT (IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.AsyncScope.memPremises_of_regs mem h.el0 regs) ?_
      rw [eq, kept.walk]
      intro alt halt
      obtain ⟨pa, a, g, p, e, mm, fit, _⟩ := ok alt halt
      exact ⟨pa, a, g, p, e, mm, fit, code alt halt pa a g p e⟩
    | fault k l scope mem fault =>
      refine .fault k l scopeT (IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.AsyncScope.memPremises_of_regs mem h.el0 regs) ?_
      rw [eq, kept.walk]
      exact fault
  · rw [regs, eq, kept.walk]
    exact h.noResidual

theorem RunPremises.of_local_change (h : RunPremises s c acc) (regs : t.regs = s.regs)
    (kept : WalkBytesKept s t s.regs._PC acc c) (code : CodeBytesKept s t c acc) :
    ∃ a, accessOf a true = accessOf acc true ∧ RunPremises t c a := by
  apply RunPremises.exists_of_walk_kept h regs kept
  intro alt ha pa a g p ok i hi
  rw [code.updated ha ok i hi]
  cases h.tr with
  | mapped _ _ allOk =>
    obtain ⟨_, _, _, _, out, _, _, bytes⟩ := allOk alt ha
    rw [ok] at out
    cases out
    exact bytes i hi
  | fault _ _ _ _ allFault => rw [allFault alt ha] at ok; cases ok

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
  obtain ⟨a, eq, ht⟩ := RunPremises.exists_of_walk_kept h regs kept (by
    intro alt ha pa attrs g p ok
    rw [bad alt ha] at ok
    cases ok)
  refine ⟨a, eq, ht, ?_⟩
  rw [regs, eq, kept.walk]
  obtain ⟨alt, ha⟩ := List.exists_mem_of_ne_nil _ ne
  exact ⟨⟨alt, ha, bad alt ha⟩, bad⟩

end CertiFFI.Card.Execution.Std.Release
