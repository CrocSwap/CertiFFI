/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Execution.Memory.Translation.AsyncMaintained
public import CertiFFI.Card.Execution.Cycle.Export.Visible

open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open IsaWitness.Release.Export.Proof.Translation (CodeBytesKept)
@[expose] public noncomputable section
open OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Std
open IsaWitness.Std.Release
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Translate IsaWitness.Std.Mem IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.User.Translation CertiFFI.Card.Execution.Proof.Translation

open IsaWitness.Std.Leak
namespace CertiFFI.Card.Execution.Std.Release
set_option autoImplicit false
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
variable {s t : State} {acc : AccessDescriptor} {c : Cfg}
variable {canon inv : InventoryWitnesses}

theorem L1CycleStartPremises357S.of_visible_writes
    (h : L1CycleStartPremises357S canon inv s c acc) (regs : t.regs = s.regs)
    {ws : List (Nat × BitVec 8)} (mem : t.mem = ws.foldl (fun a w => a.insert w.1 w.2) s.mem)
    (dbg : Debug.Off t) (ram : DataMemoryBacked t)
    (dis : DescDisjoint s) (visible : ∀ w ∈ ws, ∃ x, el0WritePA? s x = some w.1)
    (code : CodeBytesKept s t c acc) :
    ∃ a, accessOf a true = accessOf acc true ∧ L1CycleStartPremises357S canon inv t c a := by
  have sc : InScope s s.regs._PC acc c := by cases h.runState.tr <;> assumption
  have kept := IsaWitness.Release.Export.Proof.Translation.WalksKept.of_visible dis visible mem
  exact L1CycleStartPremises357S.of_local_memory h regs (kept.reads _ _ sc.cfg (accessOf acc true)) code dbg ram

theorem L1CycleStartPremises357S.of_range
    (h : L1CycleStartPremises357S canon inv s c acc) (regs : t.regs = s.regs)
    {ws : List (Nat × BitVec 8)} (mem : t.mem = ws.foldl (fun a w => a.insert w.1 w.2) s.mem)
    (dbg : Debug.Off t) (ram : DataMemoryBacked t)
    {lo hi : Nat} (inside : ∀ w ∈ ws, lo ≤ w.1 ∧ w.1 < hi)
    (walk : ∀ a ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).reads,
      a + 8 ≤ lo ∨ hi ≤ a)
    (code : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p → pa + 4 ≤ lo ∨ hi ≤ pa) :
    ∃ a, accessOf a true = accessOf acc true ∧ L1CycleStartPremises357S canon inv t c a := by
  refine L1CycleStartPremises357S.of_disjoint_writes h regs mem ?_ ?_ dbg ram
  · intro w hw a ha i hi
    have := inside w hw
    have := walk a ha
    omega
  · intro w hw alt ha pa a g p ok i hi
    have := inside w hw
    have := code alt ha pa a g p ok
    omega

end CertiFFI.Card.Execution.Std.Release
