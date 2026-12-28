/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Entry.LiveForm
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Initial
public import CertiFFI.Card.Interrupt.Entry.RegisterSites
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Arch.Start
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformAlignment
public import CertiFFI.Card.Rules.Release.Export.CT0Frame
public import CertiFFI.Card.Interrupt.FetchAt
public import CertiFFI.Card.Bridge.Release.Export.SveV1.Step
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.PairText
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.Start

/-! The start state is ready to fetch and run `mov x0, x1`. -/

@[expose] public noncomputable section
open CertiFFI.Card.Interrupt.Entry
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne
open CertiFFI CertiFFI.Programs.Signer.Runtime.Seal
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open IsaWitness.Std (State)

/-- `s0` over any memory; the register file does not depend on it. -/
abbrev mk (m : Memory) : State := edit (initial .seal m) pcA (Vector.ofFn pairX)
theorem s0_mk : s0 = mk memory := rfl

section C1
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
theorem core : CoreMatches (gb10.core witnessPe) (mk ∅).regs ∧
    CoreMatchesImpdef (gb10.core witnessPe) (mk ∅).regs := by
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

theorem mair : MairEncodingsWellFormed (mk ∅).regs := by
  have h : ∀ i : Fin 8, MairByteOk (mk ∅).regs
      (IsaWitness.Std.mairByte (if IsaWitness.Std.Leak.WalkRegime.host0R (mk ∅).regs then
        Register.MAIR_EL2.get (mk ∅).regs else Register.MAIR_EL1.get (mk ∅).regs) i.val) :=
        by
    unfold MairByteOk
    decide +kernel
  exact fun i hi => h ⟨i, hi⟩

theorem census : CensusReady (mk ∅).regs := by
  have h : DebugResourcesWellFormed (mk ∅).regs ∧ PmuCountersWellFormed (mk ∅).regs ∧
      PAMaxWellFormed (mk ∅).regs ∧ ZeroBlockWellFormed (mk ∅).regs ∧
        BrbeRecordsWellFormed (mk ∅).regs ∧
      RmeDependencies (mk ∅).regs ∧ Res0WalkWellFormed (mk ∅).regs ∧
        GptConfigWellFormed (mk ∅).regs ∧
      RealmEL2 (mk ∅).regs := by
    unfold DebugResourcesWellFormed DebugCountOk ZeroBlockWellFormed BrbeRecordsWellFormed
      RmeDependencies Res0WalkWellFormed GptConfigWellFormed RealmEL2
    decide +kernel
  obtain ⟨a,b,c,d,e,f,g,i,j⟩ := h
  exact ⟨a,b,c,d,e,f,g,mair,i,j⟩

theorem chip (m : Memory) : ChipConfAt (mk m) := by
  have fw : EntryFirmware (mk ∅).regs := by constructor <;> decide +kernel
  have sve : Register.__max_implemented_sveveclen.get (mk ∅).regs = 128 := by decide +kernel
  exact chipAt (s := mk m) witnessPe core.1 sve fw census

theorem host (m : Memory) : HostCfg (seeReset (mk m)) := by
  have fw : EntryFirmware (mk ∅).regs := by constructor <;> decide +kernel
  have e : _get_HCR_EL2_Type_E2H (Register.HCR_EL2.get (mk ∅).regs) = 1#1 := by decide +kernel
  have t : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get (mk ∅).regs) = 1#1 := by decide +kernel
  have i : _get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get (mk ∅).regs) = 0#1 := by decide +kernel
  exact hostAt (s := mk m) ⟨witnessPe, core⟩ rfl fw.ns e t i

end C1

section C2
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open Sail ArmFull ArmFull.Functions
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
theorem reset (m : Memory) : seeReset (mk m) = mk m := by
  have h : (mk m).regs.bank_Int .SEE = -1 := rfl
  have e : Register.SEE.set (-1) (mk m).regs = (mk m).regs := by
    simp only [Register.SEE, Regs.ref_Int_set]
    rw [← h, LocAlg.regmap_set_self]
  unfold seeReset
  rw [e]

theorem emulator (m : Memory) : ModelEmulatorOff (mk m) := by
  have h : ModelEmulatorOff (mk ∅) := by unfold ModelEmulatorOff; decide +kernel
  exact h

theorem user (m : Memory) : IsaWitness.Release.Export.CycleKeepsUserOk.userP (mk m) := by
  have h : IsaWitness.Release.Export.CycleKeepsUserOk.userP (mk ∅) := by unfold IsaWitness.Release.Export.CycleKeepsUserOk.userP; decide +kernel
  exact h

theorem entryRun (m : Memory) : IsaWitness.Release.Export.S3RebuildStart.EntryRun (mk m) := by
  have taken : (match (mk ∅).regs.Branchtypetaken with
    | .BranchType_RESET => false | _ => true) = true := by decide +kernel
  have hb : BttNotReset (mk ∅).regs := by
    intro h
    rw [h] at taken
    cases taken
  have neg : Register.SEE.get (mk ∅).regs < 0 := by decide +kernel
  exact ⟨rfl, rfl, neg, .inr rfl, hb, rfl⟩

end C2

section C3
open IsaWitness.Release.Export.Assumptions
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.Leak IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
open IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Step.S3DcVa IsaWitness.Std.Regime
theorem software : KernelMaintainedCfg (mk ∅).regs := by
  have atoms : ∀ a ∈ kernelMaintainedCfgAtoms, a.holds (mk ∅).regs = true := by decide +kernel
  refine ⟨atoms, .inr ?_, mair, ?_⟩
  · decide +kernel
  · unfold EL0E0pd1 EL0E0pd1Of; decide +kernel

private theorem fixed (m : Memory) : (mk m).regs = (mk ∅).regs := rfl

theorem off (m : Memory) : Debug.Off (mk m) := by
  have hw := (chip m).chip
  rw [reset] at hw
  haveI := SveV1.stepSupplier
  have user : Debug.UserCtx (mk m) :=
    ⟨rfl, rfl, hw.noAArch32Above, hw.securityEncoding, hw.aa64el0, census.pmuCounters⟩
  refine ⟨?_, ⟨⟨2#32, ?_, rfl, rfl, .inr rfl⟩, ?_, ?_⟩,
    IsaWitness.ModelIface.Step.Export.UserDebugRegisters.speOff_of_regs user hw.nonSecure software,
      rfl,
    IsaWitness.ModelIface.Step.Export.UserDebugRegisters.brbeOff_of_regs user hw.nonSecure software⟩
  · rw [fixed m]; decide +kernel
  · intro t h
    refine ⟨t, ?_, rfl, rfl, rfl, rfl⟩
    change EStateM.Result.ok (Sail.BitVec.updateSubrange (Register._EDSCR.get t.regs) 30 29
      (BitVec.slice (Register.MDCCSR_EL0.get t.regs) 29 2)) t = _
    rw [h.1]
    congr 1 <;> rw [fixed m] <;> decide +kernel
  · intro t h
    refine ⟨t, ?_, rfl, rfl, rfl, rfl⟩
    change EStateM.Result.ok (Sail.BitVec.updateSubrange (Register._EDECCR.get t.regs) 31 0
      (BitVec.slice (Register.OSECCR_EL1.get t.regs) 0 32)) t = _
    rw [h.1]
    congr 1 <;> rw [fixed m] <;> decide +kernel
  · rw [fixed m]; decide +kernel

theorem maintained (m : Memory) (backed : DataMemoryBacked (mk m)) :
    OsMaintainedPremises (mk m) := by
  have hw := (chip m).chip
  rw [reset] at hw
  have regime := host m
  rw [reset] at regime
  have clear : _get_SCTLR_EL2_Type_A (Register.SCTLR_EL2.get (mk ∅).regs) = 0#1 := by decide +kernel
  have aligned : runVal (AlignmentEnforced ()) (mk m) = some false := by
    rw [CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatform.alignmentAt regime rfl
      hw.noAArch32Above, fixed m, clear]
    rfl
  have perf : PerfUserAccessOff (mk ∅) := by unfold PerfUserAccessOff; decide +kernel
  refine ⟨software, off m, ?_, ⟨?_, ?_⟩, ⟨hw.intCfg.1, hw.intCfg.2.2.1, ?_⟩,
    ⟨rfl, rfl, aligned⟩, perf, rfl, backed⟩
  all_goals first | rfl | (rw [fixed m]; decide +kernel)

end C3

section C4
set_option autoImplicit false
open IsaWitness.Release IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.ModelIface.Model
open IsaWitness.Std.Leak
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Sail ArmFull ArmFull.Functions
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
theorem memEq : memOf s0 = memOf (stateOf ProgramWitness.Boot.«seal») := by
  unfold memOf; rw [s0_mem]
theorem cfgEq (v : BitVec 64) : cfgAt s0 v = cfgAt state v :=
  IsaWitness.Release.Export.S3RebuildCfg.cfgAt_of_agree (agree_edit (ls :=
    IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs) state.regs pcA (Vector.ofFn pairX)
    (by decide +kernel) (by decide +kernel)) v
theorem s0_reset : seeReset s0 = s0 := reset memory
theorem s0_chip : IsaWitness.Release.Export.Assumptions.ChipPremises s0 := by
  have h := (chip memory).chip
  rwa [reset] at h
theorem s0_little (k : AccessType) : runVal (BigEndian k) s0 = some false := by
  haveI := IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
  haveI := SveV1.stepSupplier
  have now := entryRun memory
  have old := ArchWitness.entryRun (bt := .seal) memory
  have ch := (ArchWitness.chip (bt := .seal) memory).chip
  rw [ArchWitness.reset] at ch
  exact IsaWitness.Release.Export.S3RebuildMem.littleEndian_of_agree (agree_edit (ls :=
    IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs) state.regs pcA (Vector.ofFn pairX)
    (by decide +kernel) (by decide +kernel))
    ⟨old.el0,old.aarch64,ch.noAArch32Above,ch.aa64el0⟩
    ⟨now.el0,now.aarch64,s0_chip.noAArch32Above,s0_chip.aa64el0⟩ (dataBacked (bt :=
      .seal)).littleEndian k
theorem s0_data : DataMemoryBacked s0 :=
  IsaWitness.Release.Export.S3RebuildMem.dataBacked_of_taken (dataBacked (bt := .seal)) cfgEq (takenInv_edit _ _ _) s0_little

end C4

section C5
set_option autoImplicit false
open IsaWitness.Release IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.ModelIface.Model
open IsaWitness.Std.Leak
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Sail ArmFull ArmFull.Functions
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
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
  (isIFetch aa.acctype = true) ∧
  (runVal (AlignmentEnforced ()) s0 = some false) ∧
  (runVal (AArch64_S1Enabled cc.regime aa.acctype) s0 = some true) ∧
  (isSomeNS (some aa.ss) = true) ∧
  (isSomeNS (runVal (CurrentSecurityState ()) s0) = true) ∧
  (runVal (AArch64_GenerateDebugExceptions ()) s0 = some true ∨ runVal
      (AArch64_GenerateDebugExceptions ()) s0 = some false) ∧
  (runVal (HaltOnBreakpointOrWatchpoint ()) s0 = some false) ∧
  (_get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s0.regs) = 0#1) ∧
  (aa.el = EL0) ∧
  (aa.transactional = false ∧ aa.nonfault = false ∧ aa.firstfault = false ∧ aa.ls64 = false ∧
      aa.tagaccess = false ∧ aa.a32lsmd = false) ∧
  Register.SEE.get s0.regs < 0 ∧ featureAt s0.regs .FEAT_LS64 = false

private def check : Option Translate.Cfg → Option AccessDescriptor → Bool
  | some cc, some aa => decide (Conj cc aa)
  | _, _ => false

private theorem checked : check (cfgAt s0 pcA) (ifetchAcc s0) = true := by decide +kernel

private theorem fetchScope {c : Translate.Cfg} {acc : AccessDescriptor}
    (hc : cfgAt s0 pcA = some c) (h : Conj c acc) :
    InScope s0 pcA acc c := by
  obtain ⟨kind, _, onS1, ss, ns, gen, halt, mde, el, plain, _⟩ := h
  have secure : acc.ss = .SS_NonSecure := Option.some.inj (eq_of_isSomeNS ss)
  have hw := (chip memory).chip
  rw [reset] at hw
  refine ⟨hc, el, secure, .inr (.inl ?_), plain, onS1, rfl, rfl, hw.aa64el0,
    hw.noAArch32Above, ?_, rfl, ⟨?_, halt⟩, ?_⟩
  · cases e : acc.acctype <;> rw [e] at kind <;> first | rfl | cases kind
  · rw [secure]; exact eq_of_isSomeNS ns
  · rcases gen with g | g
    · exact ⟨true, g, .inr mde⟩
    · exact ⟨false, g, .inr mde⟩
  · intro a ha i hi
    rw [memEq] at ha
    have bound := reads (bt := .seal) ((cfgEq _).symm.trans hc) _ a ha
    obtain ⟨present, mmio⟩ := backed (bt := .seal) (x := a + i) (.inl (by unfold tables; omega))
    rw [← s0_mem] at present
    simpa only [isMMIO, Bool.or_eq_false_iff, beq_eq_false_iff_ne] using And.intro present mmio

theorem s0_cfg : ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc s0 = some acc ∧
    Translate.InScope s0 s0.regs._PC acc c ∧ c.oaBits < 56 := by
  have h := checked
  cases hc : cfgAt s0 pcA <;> rw [hc] at h
  · cases h
  rename_i c
  cases ha : ifetchAcc s0 <;> rw [ha] at h
  · cases h
  rename_i acc
  have props : Conj c acc := of_decide_eq_true h
  obtain ⟨d,hd,low,_⟩ := lowConfig (bt := .seal) (v := pcA) (by decide +kernel)
  rw [← cfgEq, hc] at hd
  cases hd
  exact ⟨c,acc,rfl,fetchScope hc props,low.oa.2⟩

end C5
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne
