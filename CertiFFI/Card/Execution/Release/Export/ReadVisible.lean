/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.ReadVisibleFacts
public import IsaWitness.Release.Export.ReadVisible
public import OSWitness.Deploy.Execution.Premises
public import IsaWitness.Cycle.Export.UserReadMap
public import CertiFFI.Card.Execution.Memory.Translation.AsyncSameDrawWrites
public import CertiFFI.Card.Execution.Memory.Translation.AsyncDomain
public import CertiFFI.Card.Execution.Memory.Translation.AsyncRange
public import CertiFFI.Card.Execution.Cycle.Export.AsyncProjection
public import IsaWitness.ModelIface.Step.Interface.S3Undef

open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open IsaWitness.Release.Export.Memory.Translation (visible_read_walk)
open IsaWitness.Memory.Translation (read_frame)
open IsaWitness.Release.Export.Proof.Translation (CodeBytesKept)
@[expose] public noncomputable section
open OSWitness.Deploy.Execution.Assumptions
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Translate IsaWitness.Std.Mem IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.User.Translation CertiFFI.Card.Execution.Proof.Translation IsaWitness.Std.Release CertiFFI.Card.Execution.Std.Release IsaWitness.Std.Leak
open IsaWitness.Cycle.Proof.User.Entry IsaWitness.Release.Export.Proof.Entry

namespace CertiFFI.Card.Execution.Memory.Translation
set_option autoImplicit false
variable {s t : State}

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  {ws : List (Nat × BitVec 8)}

section
variable [ft : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]

end

variable [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
  {acc : AccessDescriptor} {c : Cfg} {canon inv : InventoryWitnesses}

theorem read_visible_start
    (h : L1CycleStartPremises357S canon inv s c acc) (regs : t.regs = s.regs)
    (mem : t.mem = ws.foldl (fun a w => a.insert w.1 w.2) s.mem)
    (dbg : Debug.Off t) (ram : DataMemoryBacked t)
    (dis : ReadDescDisjoint s) (visible : ∀ w ∈ ws, ∃ x, Translate.el0ReadPA? s x = some w.1)
    (code : CodeBytesKept s t c acc) :
    ∃ a, accessOf a true = accessOf acc true ∧ L1CycleStartPremises357S canon inv t c a := by
  have sc : InScope s s.regs._PC acc c := by cases h.runState.tr <;> assumption
  exact L1CycleStartPremises357S.of_local_memory h regs
    (visible_read_walk dis visible mem _ _ sc.cfg (accessOf acc true)) code dbg ram

end CertiFFI.Card.Execution.Memory.Translation
