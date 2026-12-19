/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.UserReadMap
public import CertiFFI.Card.Execution.Cycle.Export.MemFetch
public import IsaWitness.ModelIface.Arch.Export.C3
public import IsaWitness.ModelIface.Arch.Interface.S3DcTranslate
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport

@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Std.Release
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Export.C3
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint reads_subset_data)

namespace CertiFFI.Card.Execution.Std.Release
set_option autoImplicit false

theorem cache_update_projection [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [dc : IsaWitness.ModelIface.Arch.S3DcTranslate.Facts]
    [ft : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    {sz : Int} {ad : AddressDescriptor} (scope : DcScope s va acc c)
    (tr : AArch64_TranslateAddress va acc true sz s = .ok ad t)
    (sep : ReadDescDisjoint s) (x : BitVec 64) :
    el0ReadPA? t x = el0ReadPA? s x ∧ el0ReadByte? t x = el0ReadByte? s x := by
  obtain ⟨_, _, eq, _, up, _, regs, mem, _, ev, _⟩ := dc.translateAddress_cache scope sz
  rw [tr] at eq
  cases eq
  cases up with
  | none =>
    have hm : t.mem = s.mem := mem
    have hf : memOf t = memOf s := by unfold memOf; rw [hm]
    unfold el0ReadPA? el0ReadByte?
    rw [ft.cfgAt_regs_only s t x regs, hf, hm]
    exact ⟨rfl, rfl⟩
  | some u =>
    obtain ⟨a, alt, ha, hu⟩ := ev.1 u rfl
    have rd := (walkUpdateIsFlags c (memOf s) a va alt u ha hu).2.1
    exact walkUpdatePreservesEl0Read s t va x a c alt u scope.cfg ha hu regs mem
      (fun pa hp => sep x va c pa scope.cfg hp u.addr (reads_subset_data _ _ _ _ rd))

end CertiFFI.Card.Execution.Std.Release
