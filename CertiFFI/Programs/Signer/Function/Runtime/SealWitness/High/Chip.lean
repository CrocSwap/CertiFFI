/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.High.Ram
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformHost
public import CertiFFI.Card.Bridge.Chip.Interface.Discharge
public import CertiFFI.Card.Bridge.Chip.Interface.GB10

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.HighWitness
open ArchWitness
open CertiFFI.Card.Interrupt.Entry (HostCfg)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.ModelIface.Model
open IsaWitness.Std.Regime
open IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (witnessPe witnessCore witnessFeatures)
open Sail ArmFull ArmFull.Functions
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatform
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000


theorem core : CoreMatches (gb10.core witnessPe) (start ∅).regs ∧
    CoreMatchesImpdef (gb10.core witnessPe) (start ∅).regs := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro b h
    change some _ = some b at h
    cases h
    unfold IsaWitness.Chip.RegisterBits.holds
    decide +kernel
  · intro b h
    change some _ = some b at h
    cases h
    unfold IsaWitness.Chip.RegisterBits.holds
    decide +kernel
  · intro f v h
    have bound : Sail.Int.toNatChecked (num_of_Feature f) < 259 := by
      cases f <;> decide
    have inv : Feature_of_num (Sail.Int.toNatChecked (num_of_Feature f)) = f := by
      cases f <;> rfl
    change witnessFeatures[Sail.Int.toNatChecked (num_of_Feature f)]! = v
    change witnessCore.implemented f = some v at h
    rw [getElem!_pos witnessFeatures _ bound, witnessFeatures, Vector.getElem_ofFn]
    simp only [inv, h, Option.getD_some]
  · intro n h
    change some 128 = some n at h
    cases h
    decide +kernel
  · intro n h
    change none = some n at h
    cases h

theorem mair : MairEncodingsWellFormed (start ∅).regs := by
  have h : ∀ i : Fin 8, MairByteOk (start ∅).regs (IsaWitness.Std.mairByte (Register.MAIR_EL1.get
      (start ∅).regs) i.val) ∧
      MairByteOk (start ∅).regs (IsaWitness.Std.mairByte (Register.MAIR_EL2.get (start ∅).regs) i.val) ∧
      MairByteOk (start ∅).regs (IsaWitness.Std.mairByte (Register.MAIR_EL3.get (start ∅).regs) i.val) := by
    unfold MairByteOk
    decide +kernel
  exact fun i hi => h ⟨i, hi⟩

theorem census : CensusReady (start ∅).regs := by
  have h : DebugResourcesWellFormed (start ∅).regs ∧ PmuCountersWellFormed (start ∅).regs ∧
      PAMaxWellFormed (start ∅).regs ∧ ZeroBlockWellFormed (start ∅).regs ∧ BrbeRecordsWellFormed (start ∅).regs ∧
      RmeDependencies (start ∅).regs ∧ Res0WalkWellFormed (start ∅).regs ∧ GptConfigWellFormed (start ∅).regs ∧
      RealmEL2 (start ∅).regs := by
    unfold DebugResourcesWellFormed DebugCountOk ZeroBlockWellFormed BrbeRecordsWellFormed
      RmeDependencies Res0WalkWellFormed GptConfigWellFormed RealmEL2
    decide +kernel
  obtain ⟨a,b,c,d,e,f,g,i,j⟩ := h
  exact ⟨a,b,c,d,e,f,g,mair,i,j⟩

theorem chip (m : Memory) : ChipConfAt (start m) := by
  have fw : EntryFirmware (start ∅).regs := by constructor <;> decide +kernel
  have sve : Register.__max_implemented_sveveclen.get (start ∅).regs = 128 := by decide +kernel
  exact chipAt (s := start m) witnessPe core.1 sve fw census

theorem host (m : Memory) : HostCfg (seeReset (start m)) := by
  have fw : EntryFirmware (start ∅).regs := by constructor <;> decide +kernel
  have e : _get_HCR_EL2_Type_E2H (Register.HCR_EL2.get (start ∅).regs) = 1#1 := by decide +kernel
  have t : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get (start ∅).regs) = 1#1 := by decide +kernel
  have i : _get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get (start ∅).regs) = 0#1 := by decide +kernel
  exact hostAt (s := start m) ⟨witnessPe, core⟩ rfl fw.ns e t i

end CertiFFI.Programs.Signer.Runtime.Seal.HighWitness
end
