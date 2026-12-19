/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Tests.TwoRun.CalleeSummary.Push.MachineHyp
/-! D2477. A joint C1 fast Push witness with W11's measured TBI0 setting.
The memory image is generated from the 31 code words and HeapWit's two-cell heap.
The size store belongs to both the trace and the summary's exact footprint. -/
public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export.SveV1Closed CertiFFI.Card.Rules.Release.Export.CalleeSummary
open CertiFFI.Card.Rules.Release.Export.KitMem
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.Push.StateWitT
open IsaWitness.Release IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
attribute [local instance] missingSysValid

private theorem sizeStore :
    (0x100008#64, 8) ∈ HeapWit.eW.stores ∧
    (cfgAt tagged 0x100008#64).any (fun c => c.tbi) ∧
    (el0Write? tagged 0x100008#64).any (fun p => p.1 == 0x22008) ∧
    el0ReadPA? tagged 0x100008#64 = some 0x22008 ∧
    el0ReadPA? tagged 0x0100000000100008#64 = some 0x22008 := by
  unfold el0Write? el0ReadPA?
  rw [show memOf tagged = Machine.b from Machine.mem]
  decide +kernel

private theorem exactFails : ¬ WriteNoAliasX tagged 0x100008#64 8 := by
  obtain ⟨_, _, _, plain, twin⟩ := sizeStore
  intro h
  have inside := h.1 0x0100000000100008#64 (by decide) 0 (by decide) 0x22008 plain twin
  exact absurd inside (by unfold InFootX; decide)

/-- T3 witness (D2498) for C1's exclusive, spare-capacity path.
A citing card claim needs its own evidence. TCR_EL2 is W11's.
The table tree, heap, zero return address and zero TLS are model choices.
The heap pointers are untagged. At the very same size store, the two EL0 reads
reach one PA and distinguish the tag-aware frame from the original exact rule. -/
theorem taggedWitness {real : Type} [SailReal real] [SailReal.Laws real] :
    Hyp I0 rfl real invF (summary 0xaaaad5a40000#64) tagged ∧
    ArmFull.Functions._get_TCR_EL2_Type_TBI0 (ArmFull.Register.TCR_EL2.get tagged.regs) =
      1#1 ∧
    (cfgAt tagged 0x100008#64).any (fun c => c.tbi) ∧
    (0x100008#64, 8) ∈ HeapWit.eW.stores ∧
    (summary 0xaaaad5a40000#64).Footprint tagged 0x100008#64 ∧
    (el0Write? tagged 0x100008#64).any (fun p => p.1 == 0x22008) ∧
    el0ReadPA? tagged 0x100008#64 = some 0x22008 ∧
    el0ReadPA? tagged 0x0100000000100008#64 = some 0x22008 ∧
    WriteNoAlias tagged 0x100008#64 8 ∧ ¬ WriteNoAliasX tagged 0x100008#64 8 := by
  obtain ⟨store, cfg, wr, plain, twin⟩ := sizeStore
  refine ⟨hyp, by decide +kernel, cfg, store, ?_, wr, plain, twin, ?_, exactFails⟩
  · exact ⟨_, rfl, entryOk, initialInv, Or.inr (Or.inr (Or.inr ⟨0, by decide, rfl⟩))⟩
  · have h := wnaTagged _ store
    rw [reset] at h
    exact h

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.Push.StateWitT
