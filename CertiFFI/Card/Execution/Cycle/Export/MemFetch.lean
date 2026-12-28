/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Assumptions.MemFetch
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.FlatMapFrame
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.FetchReadAgree
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.S3FetchWord
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.WalkFold
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.WalkDisjoint
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.AsyncDesc

/-!
# [X] User Lane L3A core exports (D1044)

Exports `UserMemFetchFacts` instance plus `FlatMapFrame`, `FetchReadAgree`, `S3FetchWord`,
`WalkFold`, `WalkDisjoint`, and `AsyncDesc`.
-/

open IsaWitness.Release.Export.Assumptions (UserMemFetchFacts)
open IsaWitness.Release.Export.Assumptions.UserMemFetchFacts (fetchWord_of_reachExec flatMapFrame_desc flatMapFrame_inj)
open IsaWitness.Release.Export.Assumptions
namespace CertiFFI.Card.Execution.Cycle.Export.MemFetch
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false

public section

theorem userMemFetchFacts_proved
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.Arch.S3Interrupt.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    {canon : InventoryWitnesses} : UserMemFetchFacts canon where
  fetchWord_of_reachExec := fetchWord_of_reachExec
  flatMapFrame_desc := fun hm hc h => descDisjoint_of_cfg hc hm h
  flatMapFrame_inj := fun hm hc h => el0PAInjOn_of_cfg hc hm h

export IsaWitness.Cycle.Proof.User.Translation (
  memOf_eq
  el0Write_of_cfg
  el0WritePA_of_cfg
  el0ReadByte_of_cfg
  descDisjoint_of_cfg
  el0PAInjOn_of_cfg
  descDisjoint_of_regs
  el0PAInjOn_of_regs
  okResult_some
  okResult_fetch_read
  el0FetchByte_eq_read
  fetchWord_of_reachExec
  fold_bytes_outside
  fold_bytes_dom_mono
  applyUpdate_get?_congr
  readWordLE_congr
  reads_subset_data
  async_translate
  async_el0WritePA
  async_inj
)

end

end CertiFFI.Card.Execution.Cycle.Export.MemFetch
