/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbFaultWitnessState
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness
public import CertiFFI.Card.Tests.State.W11.Debug
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.C2
public import CertiFFI.Card.Rules.Release.Export.S3RebuildStart
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitnessStart
import CertiFFI.Card.Bridge.Release.Export.SveV1.Step
/-!
# [X] A card cycle start whose instruction fetch faults (`stF`) (D2376 V2f witness, part 1)

`stF`: surge's `LtbWitness.stC` with the PC at VA `0x1000` instead of `0x80`. The stage-1 chain of
`stC` maps exactly VA page 0 (one valid level-3 entry, at index 0 of the level-3 table at PA
`0x3000`); the level-3 entry for VA page 1 (index 1, PA `0x3008`) is zero, i.e. invalid. So the
fetch at `0x1000` walks three valid table levels and takes a level-3 translation fault: an invalid
last-level PTE inside a mapped table, the shape of a page the kernel has unmapped for migration
(D2376). Every other register and the memory are `stC`'s; `_PC` is no translation-control
location, so `stF` has `stC`'s EL0 configuration at every VA (`cfgAt_stF`). The register entry
facts are re-decided on `stF.regs`.
-/
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Release
open CertiFFI.Card.Execution.Memory.Translation IsaWitness.ModelIface.Arch.L3A.Chain
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness (stC)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbFaultWitness
open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Release IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
attribute [local instance] IsaWitness.Std.SveV1.stepSupplier

theorem mem_stF : stF.mem = stC.mem := by simp only [stF]
theorem memOf_stF : memOf stF = memOf stC := by unfold memOf; rw [mem_stF]

/-- `_PC` is not a translation-control location: `stF` has `stC`'s EL0 configuration. -/
theorem cfgAt_stF (x : BitVec 64) : cfgAt stF x = cfgAt stC x := by
  refine IsaWitness.Export.C2.cfgAtControlLocal stC stF x ?_
  intro l hl
  have hall : IsaWitness.Std.ArchFacts.translationControlLocs.all
      (fun l => !(Loc.field .«_PC»).overlaps l) = true := by
    decide +kernel
  have hno : (Loc.field .«_PC»).overlaps l = false := by
    simpa using List.all_eq_true.1 hall l hl
  have h := IsaWitness.Std.Loc.copy_frame (.field .«_PC») l hno stF.regs stC.regs
  have e : (Loc.field .«_PC»).copy stF.regs stC.regs = stF.regs := by
    simp [Loc.copy, stF]
  rw [e] at h
  exact h l (by simp)

/-! ## Register facts at `stF` -/

section Regs
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Step.S3DcVa
open IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped

theorem pc : stF.regs._PC = 0x1000#64 := rfl
theorem el : stF.regs.PSTATE.EL = 0#2 := by decide +kernel
theorem nRW : stF.regs.PSTATE.nRW = 0#1 := by decide +kernel
theorem il : stF.regs.PSTATE.IL = 0#1 := by decide +kernel
theorem aligned : stF.regs._PC.toNat % 4 = 0 := by rw [pc]; decide

/-- `stF` is already a cycle start (`SEE = -1`). -/
theorem seeReset_stF : seeReset stF = stF := by
  have h : stF.regs.bank_Int .SEE = -1 := by decide +kernel
  have e : Register.SEE.set (-1) stF.regs = stF.regs := by
    simp only [Register.SEE, Regs.ref_Int_set]
    rw [← h, IsaWitness.Std.UserView.LocAlg.regmap_set_self]
  unfold seeReset
  rw [e]

private theorem bttB : (match stF.regs.Branchtypetaken with
    | .BranchType_RESET => false | _ => true) = true := by decide +kernel

theorem bttNotReset : IsaWitness.Std.UserView.BttNotReset stF.regs := by
  unfold IsaWitness.Std.UserView.BttNotReset
  have h := bttB
  intro e
  rw [e] at h
  cases h

theorem mair : MairEncodingsWellFormed stF.regs := by
  have h : ∀ i : Fin 8, MairByteOk stF.regs (IsaWitness.Std.mairByte (Register.MAIR_EL1.get
      stF.regs) i.val) ∧
      MairByteOk stF.regs (IsaWitness.Std.mairByte (Register.MAIR_EL2.get stF.regs) i.val) ∧
      MairByteOk stF.regs (IsaWitness.Std.mairByte (Register.MAIR_EL3.get stF.regs) i.val) := by
    unfold MairByteOk
    decide +kernel
  exact fun i hi => h ⟨i, hi⟩

theorem census : CensusReady stF.regs := by
  have h : DebugResourcesWellFormed stF.regs ∧ PmuCountersWellFormed stF.regs ∧
      PAMaxWellFormed stF.regs ∧ ZeroBlockWellFormed stF.regs ∧ BrbeRecordsWellFormed stF.regs ∧
      RmeDependencies stF.regs ∧ Res0WalkWellFormed stF.regs ∧ GptConfigWellFormed stF.regs ∧
      RealmEL2 stF.regs := by
    unfold DebugResourcesWellFormed DebugCountOk ZeroBlockWellFormed BrbeRecordsWellFormed
      RmeDependencies Res0WalkWellFormed GptConfigWellFormed RealmEL2
    decide +kernel
  obtain ⟨a,b,c,d,e,f,g,i,j⟩ := h
  exact ⟨a,b,c,d,e,f,g,mair,i,j⟩

theorem chip : ChipPremises stF := by
  have h : ImplementationParametersWellFormed stF.regs ∧ SecurityEncodingValid stF.regs ∧
    CycleInterruptEntryConfig stF.regs ∧ NonSecureCycle stF.regs ∧
    ( featureAt stF.regs .FEAT_GCS = false →
    _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get stF.regs) = 0#1) ∧
    ( featureAt stF.regs .FEAT_LS64_V = true ∨ featureAt stF.regs .FEAT_LS64_ACCDATA = true →
    featureAt stF.regs .FEAT_LS64 = true) ∧
    ( featureAt stF.regs .FEAT_MTE_STORE_ONLY = false) ∧
    ( featureAt stF.regs .FEAT_MTE4 = true → featureAt stF.regs .FEAT_PAuth2 = true) ∧
    (
    (featureAt stF.regs .FEAT_SME = false →
      _get_CPTR_EL3_Type_ESM (Register.CPTR_EL3.get stF.regs) = 0#1) ∧
    (featureAt stF.regs .FEAT_S1PIE = false → featureAt stF.regs .FEAT_S1POE = false →
      _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get stF.regs) = 0#1)) := by
    unfold CycleInterruptEntryConfig Exception.EntryLivenessConfig noAArch32Above
      ImplementationParametersWellFormed ValidImplementedVectorLength SecurityEncodingValid
      NonSecureCycle
    decide +kernel
  obtain ⟨imp, sec, interrupt, ns, g, l, m, p, tr⟩ := h
  exact ⟨interrupt.1.1, interrupt.1.2.2.1, imp, sec, census, interrupt, ns, g, l, m, p, tr⟩

theorem software : KernelMaintainedCfg stF.regs := by
  have atoms : ∀ a ∈ kernelMaintainedCfgAtoms, a.holds stF.regs = true := by decide +kernel
  refine ⟨atoms, .inr ?_, mair, ?_⟩
  · decide +kernel
  · unfold EL0E0pd1 EL0E0pd1Of; decide +kernel

theorem user : Debug.UserCtx stF :=
  ⟨el, nRW, chip.noAArch32Above, chip.securityEncoding, chip.aa64el0, census.pmuCounters⟩

theorem off : Debug.Off stF := by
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

theorem memOk : Mem.Store.MemPremises stF := ⟨rfl, rfl, rfl⟩

theorem cfgScope : CfgScope stF := by unfold stF; exact
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cfgScope

theorem dataBacked : DataMemoryBacked stF := by
  have h := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.dataBacked
  obtain ⟨c1, c2, c3, c4, c5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simpa only [cfgAt_stF, memOf_stF, BackedRam, mem_stF]

theorem maintained : OsMaintainedPremises stF := by
  refine ⟨software, off, ?_, ⟨?_, ?_⟩, ⟨chip.intCfg.1, chip.intCfg.2.2.1, ?_⟩,
    memOk, ?_, rfl, dataBacked⟩
  all_goals first | rfl | decide +kernel

end Regs

/-! ## The faulting fetch at `stF` (VA `0x1000`) -/

section T
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
open IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped

private theorem backed (x : Nat) (h : x < 0x4000 ∨ (0x20000 ≤ x ∧ x < 0x21000)) : BackedRam stF x
    := by
  have hb := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.backed x h
  unfold BackedRam at hb ⊢
  rw [mem_stF]; exact hb

/-- A walk alternative that is a level-3 translation fault. -/
private def faultAlt (alt : Translate.Alt) : Bool :=
  match alt.outcome with
    | .fault k l => k == .translation && l == 3
    | _ => false

private theorem faultAlt_eq {alt : Translate.Alt} (h : faultAlt alt = true) :
    alt.outcome = .fault .translation 3 := by
  unfold faultAlt at h
  split at h
  · rename_i k l ho
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [ho, h.1, h.2]
  · cases h

private def isSomeNS : Option SecurityState → Bool
  | some .SS_NonSecure => true
  | _ => false

private theorem eq_of_isSomeNS {o : Option SecurityState} (h : isSomeNS o = true) :
    o = some .SS_NonSecure := by
  rcases o with _ | ss
  · cases h
  · cases ss <;> first | rfl | cases h

private def isIFetch : AccessType → Bool
  | .AccessType_IFETCH => true
  | _ => false

private abbrev Conj (cc : Translate.Cfg) (aa : AccessDescriptor) : Prop :=
  ((translate cc CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.byteC (accessOf aa true) 0x1000#64).alts.all
      faultAlt = true) ∧
  ((translate cc CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.byteC (accessOf aa true)
      0x1000#64).residuals.isEmpty = true) ∧
  (isIFetch aa.acctype = true) ∧
  (runVal (AlignmentEnforced ()) stF = some false) ∧
  (runVal (AArch64_S1Enabled cc.regime aa.acctype) stF = some true) ∧
  (isSomeNS (some aa.ss) = true) ∧
  (isSomeNS (runVal (CurrentSecurityState ()) stF) = true) ∧
  (runVal (AArch64_GenerateDebugExceptions ()) stF = some true ∨ runVal
      (AArch64_GenerateDebugExceptions ()) stF = some false) ∧
  (runVal (HaltOnBreakpointOrWatchpoint ()) stF = some false) ∧
  (_get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get stF.regs) = 0#1) ∧
  (aa.el = EL0) ∧
  (aa.transactional = false ∧ aa.nonfault = false ∧ aa.firstfault = false ∧ aa.ls64 = false ∧
      aa.tagaccess = false ∧ aa.a32lsmd = false) ∧
  Register.SEE.get stF.regs < 0 ∧ featureAt stF.regs .FEAT_LS64 = false

private def check : Option Translate.Cfg → Option AccessDescriptor → Bool
  | some cc, some aa => decide (Conj cc aa)
  | _, _ => false

private theorem checked : check (cfgAt stF 0x1000#64) (ifetchAcc stF) = true := by decide +kernel

private theorem fetchScope {c : Translate.Cfg} {acc : AccessDescriptor}
    (hc : cfgAt stF 0x1000#64 = some c) (h : Conj c acc) :
    InScope stF 0x1000#64 acc c := by
  obtain ⟨_, _, kind, _, onS1, ss, ns, gen, halt, mde, el, plain, _⟩ := h
  have secure : acc.ss = .SS_NonSecure := Option.some.inj (eq_of_isSomeNS ss)
  have hcC : cfgAt stC 0x1000#64 = some c := by rw [← cfgAt_stF]; exact hc
  refine ⟨hc, el, secure, .inr (.inl ?_), plain, onS1, rfl, rfl, chip.aa64el0,
    chip.noAArch32Above, ?_, rfl, ⟨?_, halt⟩, ?_⟩
  · cases e : acc.acctype <;> rw [e] at kind <;> first | rfl | cases kind
  · rw [secure]; exact eq_of_isSomeNS ns
  · rcases gen with g | g
    · exact ⟨true, g, .inr mde⟩
    · exact ⟨false, g, .inr mde⟩
  · intro a ha i hi
    rw [memOf_stF] at ha
    obtain ⟨l, hl, _, bound, _⟩ :=
      chain_reads (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.layout _ c hcC) _ _ a ha
    unfold CertiFFI.Card.Tests.State.W11.tbM at bound
    obtain ⟨present, mmio⟩ := backed (a + i) (by omega)
    simpa only [isMMIO, Bool.or_eq_false_iff, beq_eq_false_iff_ne] using And.intro present mmio

/-- **The faulting fetch at `stF`.** The fetch configuration is in scope at the PC, and every
alternative of the instruction translation at `0x1000` is a level-3 translation fault (no
UNPREDICTABLE residual). -/
theorem fault0 : ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc stF = some acc ∧
    Translate.InScope stF stF.regs._PC acc c ∧
    (∀ alt ∈ (translate c (memOf stF) (accessOf acc true) stF.regs._PC).alts,
      alt.outcome = .fault .translation 3) ∧
    (translate c (memOf stF) (accessOf acc true) stF.regs._PC).residuals = [] := by
  have h := checked
  cases hc : cfgAt stF 0x1000#64 <;> rw [hc] at h
  · cases h
  rename_i c
  cases ha : ifetchAcc stF <;> rw [ha] at h
  · cases h
  rename_i acc
  have facts : Conj c acc := of_decide_eq_true h
  have hm : memOf stF = CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.byteC := by
    rw [memOf_stF]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.mem
  refine ⟨c, acc, rfl, by rw [pc]; exact fetchScope hc facts, ?_, ?_⟩
  · intro alt halt
    rw [hm, pc] at halt
    exact faultAlt_eq (List.all_eq_true.mp facts.1 alt halt)
  · rw [hm, pc]
    exact List.isEmpty_iff.mp facts.2.1

end T

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbFaultWitness
end
