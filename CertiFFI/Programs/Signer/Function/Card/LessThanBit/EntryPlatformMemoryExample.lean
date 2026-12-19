/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformMemory
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformWalkExample
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformChipExample
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.UserChainWalk

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatform.WalkExample
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.ModelIface.Arch.L3A.Chain
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessM
open CertiFFI.Programs.Signer.Function.Deploy
set_option autoImplicit false

/-- Check the page and table domains against the synthetic translation
chain itself. No data-memory conclusion is used to select these domains. -/
theorem chainData {u : State} (ram : ModelRam u domain)
    (allCfg : ∀ va, (Translate.cfgAt u va).isSome)
    (chain : ∀ va c, Translate.cfgAt u va = some c →
      ChainLayout c (Translate.memOf u) CertiFFI.Card.Tests.State.W11.tbM
        CertiFFI.Card.Tests.State.W11.tbM 0x20000)
    (little : ∀ k, Translate.runVal (ArmFull.Functions.BigEndian k) u = some false) :
    DataMemoryBacked u := by
  refine dataAt ram (fun base => base < 0x4000) allCfg ?_ ?_ little
  · intro va c hc a d hd i hi
    obtain ⟨l, hl, _, bound, _⟩ := chain_reads (chain va c hc) a va d hd
    unfold CertiFFI.Card.Tests.State.W11.tbM at bound
    refine ⟨.inl (by omega), ?_⟩
    unfold pageBase
    omega
  · intro va c hc a hf alt ha pa attrs ng gp ok
    obtain ⟨lo, high⟩ := chain_ok_page (chain va c hc) ha ok
    have base : pageBase pa = 0x20000 := by unfold pageBase; omega
    rw [base]
    exact ⟨fun i hi => .inr (by omega), fun _ => by decide⟩

set_option maxRecDepth 20000 in
theorem dataExample : DataMemoryBacked stS :=
  chainData memory total layout (fun _ => rfl)

theorem sysExample : SysCfgM stS := by
  apply sysMemoryAt matched
  · rw [seeReset_stS]; exact readDescDisjoint
  · rw [seeReset_stS]; exact memOk.noAlignCheck
  · rw [seeReset_stS]; exact dataExample

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatform.WalkExample
