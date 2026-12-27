/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Proof.Translation.AsyncCode

open IsaWitness.Release.Export.Proof.Translation (WalkBytesKept)
@[expose] public noncomputable section

/-! # User Lane L3A (M8): `AsyncFault` — faulting fetch preservation under walk-disjoint writes -/

open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.Translate

open IsaWitness.Cycle.Proof.User
open IsaWitness.Cycle.Proof.User.Translation
namespace CertiFFI.Card.Execution.Proof.Translation
set_option autoImplicit false

theorem fault_of_walk_kept [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {s t : State} {c : Cfg} {acc : AccessDescriptor}
    (regs : t.regs = s.regs) (kept : WalkBytesKept s t s.regs._PC acc c)
    {kind : FaultKind} {level : Nat}
    (bad : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
      alt.outcome = .fault kind level)
    (ne : (translate c (memOf s) (accessOf acc true) s.regs._PC).alts ≠ []) :
    (∃ alt ∈ (translate c (memOf t) (accessOf acc true) t.regs._PC).alts,
      alt.outcome = .fault kind level) ∧
    ∀ alt ∈ (translate c (memOf t) (accessOf acc true) t.regs._PC).alts,
      alt.outcome = .fault kind level := by
  rw [regs, kept.walk]
  obtain ⟨alt, ha⟩ := List.exists_mem_of_ne_nil _ ne
  exact ⟨⟨alt, ha, bad alt ha⟩, bad⟩

theorem fault_of_disjoint_writes [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {s t : State} {c : Cfg} {acc : AccessDescriptor} {ws : List (Nat × BitVec 8)}
    (regs : t.regs = s.regs)
    (mem : t.mem = ws.foldl (fun a w => a.insert w.1 w.2) s.mem)
    (desc : ∀ w ∈ ws, ∀ a ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).reads,
      ∀ i < 8, w.1 ≠ a + i)
    {kind : FaultKind} {level : Nat}
    (bad : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
      alt.outcome = .fault kind level)
    (ne : (translate c (memOf s) (accessOf acc true) s.regs._PC).alts ≠ []) :
    (∃ alt ∈ (translate c (memOf t) (accessOf acc true) t.regs._PC).alts,
      alt.outcome = .fault kind level) ∧
    ∀ alt ∈ (translate c (memOf t) (accessOf acc true) t.regs._PC).alts,
      alt.outcome = .fault kind level :=
  fault_of_walk_kept regs (.of_fold mem desc) bad ne

end CertiFFI.Card.Execution.Proof.Translation
