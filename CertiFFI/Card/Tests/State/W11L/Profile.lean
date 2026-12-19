/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Tests.State.W11L.Backed

@[expose] public noncomputable section
open CertiFFI.Card.Execution.Assumptions
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.Leak IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain
namespace CertiFFI.Card.Tests.State.W11L
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

open IsaWitness.Std.Regime

theorem mair : MairEncodingsWellFormed st.regs := by
  have h : ∀ i : Fin 8, MairByteOk st.regs (IsaWitness.Std.mairByte (Register.MAIR_EL1.get
      st.regs) i.val) ∧
      MairByteOk st.regs (IsaWitness.Std.mairByte (Register.MAIR_EL2.get st.regs) i.val) ∧
      MairByteOk st.regs (IsaWitness.Std.mairByte (Register.MAIR_EL3.get st.regs) i.val) := by
    unfold MairByteOk
    decide +kernel
  exact fun i hi => h ⟨i, hi⟩

theorem census : CensusReady st.regs := by
  have h : DebugResourcesWellFormed st.regs ∧ PmuCountersWellFormed st.regs ∧
      PAMaxWellFormed st.regs ∧ ZeroBlockWellFormed st.regs ∧ BrbeRecordsWellFormed st.regs ∧
      RmeDependencies st.regs ∧ Res0WalkWellFormed st.regs ∧ GptConfigWellFormed st.regs ∧
      RealmEL2 st.regs := by
    unfold DebugResourcesWellFormed DebugCountOk ZeroBlockWellFormed BrbeRecordsWellFormed
      RmeDependencies Res0WalkWellFormed GptConfigWellFormed RealmEL2
    decide +kernel
  obtain ⟨a,b,c,d,e,f,g,i,j⟩ := h
  exact ⟨a,b,c,d,e,f,g,mair,i,j⟩

theorem chip : ChipPremises st := by
  have h : ImplementationParametersWellFormed st.regs ∧ SecurityEncodingValid st.regs ∧
    CycleInterruptEntryConfig st.regs ∧ NonSecureCycle st.regs ∧
    ( featureAt st.regs .FEAT_GCS = false →
    _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get st.regs) = 0#1) ∧
    ( featureAt st.regs .FEAT_LS64_V = true ∨ featureAt st.regs .FEAT_LS64_ACCDATA = true →
    featureAt st.regs .FEAT_LS64 = true) ∧
    ( featureAt st.regs .FEAT_MTE_STORE_ONLY = false) ∧
    ( featureAt st.regs .FEAT_MTE4 = true → featureAt st.regs .FEAT_PAuth2 = true) ∧
    (
    (featureAt st.regs .FEAT_SME = false →
      _get_CPTR_EL3_Type_ESM (Register.CPTR_EL3.get st.regs) = 0#1) ∧
    (featureAt st.regs .FEAT_S1PIE = false → featureAt st.regs .FEAT_S1POE = false →
      _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get st.regs) = 0#1)) := by
    unfold CycleInterruptEntryConfig Exception.EntryLivenessConfig noAArch32Above
      ImplementationParametersWellFormed ValidImplementedVectorLength SecurityEncodingValid
      NonSecureCycle
    decide +kernel
  obtain ⟨imp, sec, interrupt, ns, g, l, m, p, tr⟩ := h
  exact ⟨interrupt.1.1, interrupt.1.2.2.1, imp, sec, census, interrupt, ns, g, l, m, p, tr⟩

end CertiFFI.Card.Tests.State.W11L
