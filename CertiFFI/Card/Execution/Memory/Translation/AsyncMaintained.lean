/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Execution.Memory.Translation.AsyncWord

open IsaWitness.Release.Export.Assumptions (ChipPremises)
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

omit [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts] in
theorem ChipPremises.of_regs_eq (chip : ChipPremises s) (regs : t.regs = s.regs) :
    ChipPremises t := by
  cases s
  cases t
  cases regs
  cases chip
  constructor <;> assumption

omit [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts] in
theorem OsMaintainedPremises.of_regs_eq (os : OsMaintainedPremises s)
    (regs : t.regs = s.regs) (el : s.regs.PSTATE.EL = 0#2)
    (dbg : Debug.Off t) (ram : DataMemoryBacked t) : OsMaintainedPremises t := by
  refine ⟨?_, dbg, ?_, ?_, ?_, IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.AsyncScope.memPremises_of_regs os.memCfg el regs, ?_, ?_, ram⟩
  · rw [regs]; exact os.software
  · unfold Exception.CatchQuiet; rw [regs]; exact os.catchQuiet
  · rw [regs]; exact os.cycleReady
  · rw [regs]; exact os.syncCfg
  · unfold PerfUserAccessOff; rw [regs]; exact os.pmuUserOff
  · rw [regs]; exact os.noStep

theorem L1CycleStartPremises357S.of_local_memory (h : L1CycleStartPremises357S canon inv s c acc)
    (regs : t.regs = s.regs) (kept : WalkBytesKept s t s.regs._PC acc c)
    (code : CodeBytesKept s t c acc) (dbg : Debug.Off t) (ram : DataMemoryBacked t) :
    ∃ a, accessOf a true = accessOf acc true ∧ L1CycleStartPremises357S canon inv t c a :=
  L1CycleStartPremises357S.of_local_change h regs kept code (ChipPremises.of_regs_eq h.chip regs)
    (OsMaintainedPremises.of_regs_eq h.osMaintained regs h.runState.el0 dbg ram)

theorem L1CycleStartPremises357S.of_disjoint_writes {inv : InventoryWitnesses}
    (h : L1CycleStartPremises357S canon inv s c acc) (regs : t.regs = s.regs)
    {ws : List (Nat × BitVec 8)} (mem : t.mem = ws.foldl (fun a w => a.insert w.1 w.2) s.mem)
    (desc : ∀ w ∈ ws, ∀ a ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).reads,
      ∀ i < 8, w.1 ≠ a + i)
    (code : ∀ w ∈ ws, ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p → ∀ i < 4, w.1 ≠ pa + i)
    (dbg : Debug.Off t) (ram : DataMemoryBacked t) :
    ∃ a, accessOf a true = accessOf acc true ∧ L1CycleStartPremises357S canon inv t c a :=
  L1CycleStartPremises357S.of_local_memory h regs (.of_fold mem desc) (.of_fold mem code) dbg ram

theorem L1CycleStartPremises357S.of_disjoint_chain {inv : InventoryWitnesses}
    {c : Cfg} {acc : AccessDescriptor} (f : Nat → State) (n : Nat)
    (h : L1CycleStartPremises357S canon inv (f 0) c acc)
    (step : ∀ j < n, (f (j+1)).regs = (f j).regs ∧
      ∃ ws : List (Nat × BitVec 8),
        (f (j+1)).mem = ws.foldl (fun a w => a.insert w.1 w.2) (f j).mem ∧
        (∀ w ∈ ws, ∀ a ∈ (translate c (memOf (f j)) (accessOf acc true) (f j).regs._PC).reads,
          ∀ i < 8, w.1 ≠ a + i) ∧
        (∀ w ∈ ws, ∀ alt ∈ (translate c (memOf (f j)) (accessOf acc true) (f j).regs._PC).alts,
          ∀ pa a g p, alt.outcome = .ok pa a g p → ∀ i < 4, w.1 ≠ pa + i))
    (dbg : Debug.Off (f n)) (ram : DataMemoryBacked (f n)) :
    ∃ a, accessOf a true = accessOf acc true ∧ L1CycleStartPremises357S canon inv (f n) c a := by
  have preserved : ∀ k ≤ n, (f k).regs = (f 0).regs ∧
      WalkBytesKept (f 0) (f k) (f 0).regs._PC acc c ∧ CodeBytesKept (f 0) (f k) c acc := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨r, d, b⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨r', ws, m, away, code⟩ := step k hk
      rw [r, d.walk] at away code
      refine ⟨r'.trans r, ?_, ?_⟩
      · intro a ha i hi
        rw [m, fold_bytes_outside ws _ (fun w hw => away w hw a ha i hi)]
        exact d a ha i hi
      · intro alt ha pa a g p ok i hi
        rw [m, fold_bytes_outside ws _ (fun w hw => code w hw alt ha pa a g p ok i hi)]
        exact b alt ha pa a g p ok i hi
  obtain ⟨r, d, b⟩ := preserved n (Nat.le_refl n)
  exact L1CycleStartPremises357S.of_local_memory h r d b dbg ram

end CertiFFI.Card.Execution.Std.Release
