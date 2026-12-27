/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.FetchAccMemory
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Execution.Memory.Translation.AsyncMaintained
public import IsaWitness.ModelIface.Arch.Export.UserFetchDraw

open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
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
variable {canon inv : InventoryWitnesses} {s t : State} {acc : AccessDescriptor} {c : Cfg}
    (h : L1CycleStartPremises357S canon inv s c acc) (regs : t.regs = s.regs)
    {ws : List (Nat × BitVec 8)} (mem : t.mem = ws.foldl (fun a w => a.insert w.1 w.2) s.mem)
    (dbg : Debug.Off t) (ram : DataMemoryBacked t)
include h regs dbg ram

theorem L1CycleStartPremises357S.of_same_draw
    (oracle : t.choiceState = s.choiceState)
    (label : t.choiceOcc.getD 769 0 = s.choiceOcc.getD 769 0)
    (walk : WalkBytesKept s t s.regs._PC acc c) (code : CodeBytesKept s t c acc) :
    L1CycleStartPremises357S canon inv t c acc := by
  obtain ⟨a, _, next⟩ := L1CycleStartPremises357S.of_local_memory h regs walk code dbg ram
  have scope : InScope s s.regs._PC acc c := by cases h.runState.tr <;> assumption
  have eq := (IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.FetchAccMemory.ifetchAcc_of_same_draw scope regs oracle label).trans h.runState.hacc
  obtain rfl := Option.some.inj (next.runState.hacc.symm.trans eq)
  exact next

include mem

theorem L1CycleStartPremises357S.of_same_draw_writes
    (oracle : t.choiceState = s.choiceState)
    (label : t.choiceOcc.getD 769 0 = s.choiceOcc.getD 769 0)
    (desc : ∀ w ∈ ws, ∀ a ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).reads,
      ∀ i < 8, w.1 ≠ a + i)
    (code : ∀ w ∈ ws, ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p → ∀ i < 4, w.1 ≠ pa + i) :
    L1CycleStartPremises357S canon inv t c acc :=
  L1CycleStartPremises357S.of_same_draw h regs dbg ram oracle label (.of_fold mem desc) (.of_fold mem code)


end CertiFFI.Card.Execution.Std.Release
