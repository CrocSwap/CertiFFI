/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbIrqBaseState
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness
public import CertiFFI.Card.Tests.State.W11.Debug
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.C2
import CertiFFI.Card.Bridge.Release.Export.SveV1.Step
/-!
# [X] The lessThanBit entry state with an IRQ pending (`stP`) (lane W, export, part 1)

`stP`: surge's `LtbWitness.stC` with a physical GIC interrupt pending (`__GIC_Pending = some
CNTV`, the virtual timer's PPI). Every other register and the memory are `stC`'s. Since
`__GIC_Pending` is no translation-control location, `stP` has `stC`'s EL0 configuration at every
VA (`cfgAt_stP`), hence `stC`'s EL0 views. The register entry facts are re-decided on
`stP.regs` here, so this module and the IRQ cycle (`LtbIrqCycle`) need only `LtbWitness` and build
beside `LtbWitnessSys`/`LtbWitnessStart`; the other entry facts are in `LtbIrqWitness`.
`irqCycle` (in `LtbIrqCycle`): from `stP` the Sail top-level cycle takes the IRQ (`TGE = 1`, so the
interrupt goes to EL2 and is not masked by `PSTATE.I` at EL0) and lands at EL2 in the IRQ vector
slot, with the saved user context `stC`'s user registers and `stC`'s EL0 configuration and memory.
-/
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Release
open CertiFFI.Card.Execution.Memory.Translation IsaWitness.ModelIface.Arch.L3A.Chain
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness (stC)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbIrqWitness
open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Release IsaWitness.Release.Export
set_option autoImplicit false
attribute [local instance] IsaWitness.Std.SveV1.stepSupplier

theorem mem_stP : stP.mem = stC.mem := by simp only [stP]
theorem memOf_stP : memOf stP = memOf stC := by unfold memOf; rw [mem_stP]

/-- `__GIC_Pending` is not a translation-control location: `stP` has `stC`'s EL0 configuration. -/
theorem cfgAt_stP (x : BitVec 64) : cfgAt stP x = cfgAt stC x := by
  refine IsaWitness.Export.C2.cfgAtControlLocal stC stP x ?_
  intro l hl
  have hall : IsaWitness.Std.ArchFacts.translationControlLocs.all
      (fun l => !(Loc.bOption_InterruptID .__GIC_Pending).overlaps l) = true := by
    decide +kernel
  have hno : (Loc.bOption_InterruptID .__GIC_Pending).overlaps l = false := by
    simpa using List.all_eq_true.1 hall l hl
  have h := IsaWitness.Std.Loc.copy_frame (.bOption_InterruptID .__GIC_Pending) l hno
    stP.regs stC.regs
  have e : (Loc.bOption_InterruptID .__GIC_Pending).copy stP.regs stC.regs = stP.regs := by
    simp [Loc.copy, stP, Register.__GIC_Pending]
  rw [e] at h
  exact h l (by simp)

theorem el0ReadByte_stP (x : BitVec 64) : el0ReadByte? stP x = el0ReadByte? stC x := by
  simp only [el0ReadByte?, cfgAt_stP, memOf_stP, mem_stP]
theorem el0FetchPA_stP (x : BitVec 64) : el0FetchPA? stP x = el0FetchPA? stC x := by
  simp only [el0FetchPA?, cfgAt_stP, memOf_stP]
theorem el0ReadPA_stP (x : BitVec 64) : el0ReadPA? stP x = el0ReadPA? stC x := by
  simp only [el0ReadPA?, cfgAt_stP, memOf_stP]
theorem el0Write_stP (x : BitVec 64) : el0Write? stP x = el0Write? stC x := by
  simp only [el0Write?, cfgAt_stP, memOf_stP]

theorem pending : Register.__GIC_Pending.get stP.regs = some .InterruptID_CNTV := by
  simp [stP, Register.__GIC_Pending]

/-! ## Register facts at `stP` -/

section Regs
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Step.S3DcVa
open IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped

theorem pc : stP.regs._PC = 0x80#64 := by decide +kernel
theorem el : stP.regs.PSTATE.EL = 0#2 := by decide +kernel
theorem nRW : stP.regs.PSTATE.nRW = 0#1 := by decide +kernel
theorem btype : stP.regs.PSTATE.BTYPE = 0#2 := by decide +kernel
theorem il : stP.regs.PSTATE.IL = 0#1 := by decide +kernel
theorem btypeNext : Register.BTypeNext.get stP.regs = 0#2 := by decide +kernel
theorem ssbs : stP.regs.PSTATE.SSBS = 1#1 := by decide +kernel
theorem dit : stP.regs.PSTATE.DIT = 0#1 := by decide +kernel

/-- `stP` is already a cycle start (`SEE = -1`). -/
theorem seeReset_stP : seeReset stP = stP := by
  have h : stP.regs.bank_Int .SEE = -1 := by decide +kernel
  have e : Register.SEE.set (-1) stP.regs = stP.regs := by
    simp only [Register.SEE, Regs.ref_Int_set]
    rw [← h, IsaWitness.Std.UserView.LocAlg.regmap_set_self]
  unfold seeReset
  rw [e]

private theorem bttB : (match stP.regs.Branchtypetaken with
    | .BranchType_RESET => false | _ => true) = true := by decide +kernel

theorem bttNotReset : IsaWitness.Std.UserView.BttNotReset stP.regs := by
  unfold IsaWitness.Std.UserView.BttNotReset
  have h := bttB
  intro e
  rw [e] at h
  cases h

private theorem regimeB : (match runVal (TranslationRegime EL0) stP with
    | some .Regime_EL20 => true | _ => false) = true := by decide +kernel

theorem regime : runVal (TranslationRegime EL0) stP = some .Regime_EL20 := by
  have h := regimeB
  cases hr : runVal (TranslationRegime EL0) stP with
  | none => rw [hr] at h; cases h
  | some r => rw [hr] at h; cases r <;> first | rfl | cases h
theorem tge : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get stP.regs) = 1#1 := by decide +kernel
theorem irq : _get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get stP.regs) = 0#1 := by decide +kernel

theorem mair : MairEncodingsWellFormed stP.regs := by
  have h : ∀ i : Fin 8, MairByteOk stP.regs (IsaWitness.Std.mairByte (Register.MAIR_EL1.get
      stP.regs) i.val) ∧
      MairByteOk stP.regs (IsaWitness.Std.mairByte (Register.MAIR_EL2.get stP.regs) i.val) ∧
      MairByteOk stP.regs (IsaWitness.Std.mairByte (Register.MAIR_EL3.get stP.regs) i.val) := by
    unfold MairByteOk
    decide +kernel
  exact fun i hi => h ⟨i, hi⟩

theorem census : CensusReady stP.regs := by
  have h : DebugResourcesWellFormed stP.regs ∧ PmuCountersWellFormed stP.regs ∧
      PAMaxWellFormed stP.regs ∧ ZeroBlockWellFormed stP.regs ∧ BrbeRecordsWellFormed stP.regs ∧
      RmeDependencies stP.regs ∧ Res0WalkWellFormed stP.regs ∧ GptConfigWellFormed stP.regs ∧
      RealmEL2 stP.regs := by
    unfold DebugResourcesWellFormed DebugCountOk ZeroBlockWellFormed BrbeRecordsWellFormed
      RmeDependencies Res0WalkWellFormed GptConfigWellFormed RealmEL2
    decide +kernel
  obtain ⟨a,b,c,d,e,f,g,i,j⟩ := h
  exact ⟨a,b,c,d,e,f,g,mair,i,j⟩

theorem chip : ChipPremises stP := by
  have h : ImplementationParametersWellFormed stP.regs ∧ SecurityEncodingValid stP.regs ∧
    CycleInterruptEntryConfig stP.regs ∧ NonSecureCycle stP.regs ∧
    ( featureAt stP.regs .FEAT_GCS = false →
    _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get stP.regs) = 0#1) ∧
    ( featureAt stP.regs .FEAT_LS64_V = true ∨ featureAt stP.regs .FEAT_LS64_ACCDATA = true →
    featureAt stP.regs .FEAT_LS64 = true) ∧
    ( featureAt stP.regs .FEAT_MTE_STORE_ONLY = false) ∧
    ( featureAt stP.regs .FEAT_MTE4 = true → featureAt stP.regs .FEAT_PAuth2 = true) ∧
    (
    (featureAt stP.regs .FEAT_SME = false →
      _get_CPTR_EL3_Type_ESM (Register.CPTR_EL3.get stP.regs) = 0#1) ∧
    (featureAt stP.regs .FEAT_S1PIE = false → featureAt stP.regs .FEAT_S1POE = false →
      _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get stP.regs) = 0#1)) := by
    unfold CycleInterruptEntryConfig Exception.EntryLivenessConfig noAArch32Above
      ImplementationParametersWellFormed ValidImplementedVectorLength SecurityEncodingValid
      NonSecureCycle
    decide +kernel
  obtain ⟨imp, sec, interrupt, ns, g, l, m, p, tr⟩ := h
  exact ⟨interrupt.1.1, interrupt.1.2.2.1, imp, sec, census, interrupt, ns, g, l, m, p, tr⟩

theorem software : KernelMaintainedCfg stP.regs := by
  have atoms : ∀ a ∈ kernelMaintainedCfgAtoms, a.holds stP.regs = true := by decide +kernel
  refine ⟨atoms, .inr ?_, mair, ?_⟩
  · decide +kernel
  · unfold EL0E0pd1 EL0E0pd1Of; decide +kernel

theorem user : Debug.UserCtx stP :=
  ⟨el, nRW, chip.noAArch32Above, chip.securityEncoding, chip.aa64el0, census.pmuCounters⟩

theorem off : Debug.Off stP := by
  haveI := SveV1.stepSupplier
  refine ⟨?_, ⟨⟨2#32, ?_, rfl, rfl, .inr rfl⟩, ?_, ?_⟩,
    IsaWitness.ModelIface.Step.Export.UserDebugRegisters.speOff_of_regs user chip.nonSecure software, rfl,
    IsaWitness.ModelIface.Step.Export.UserDebugRegisters.brbeOff_of_regs user chip.nonSecure software⟩
  · decide +kernel
  · intro t h
    refine ⟨t, ?_, rfl, rfl, rfl, rfl⟩
    change EStateM.Result.ok (Sail.BitVec.updateSubrange (Register._EDSCR.get t.regs) 30 29
      (BitVec.slice (Register.MDCCSR_EL0.get t.regs) 29 2)) t = _
    rw [h.1]
    congr 1
  · intro t h
    refine ⟨t, ?_, rfl, rfl, rfl, rfl⟩
    change EStateM.Result.ok (Sail.BitVec.updateSubrange (Register._EDECCR.get t.regs) 31 0
      (BitVec.slice (Register.OSECCR_EL1.get t.regs) 0 32)) t = _
    rw [h.1]
    congr 1
  · decide +kernel

end Regs

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbIrqWitness
end
