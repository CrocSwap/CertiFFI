/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.JointVectorJump
import IsaWitness.Base.Tools.InputDecide
import IsaWitness.Release.Export.SveV1.Step

/-! The start state of PlatformStart.lean, but with vector instructions switched on (both FPEN bits of CPACR_EL1): for an example call of a function that uses vector registers. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Platform.Linked
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.ModelIface.Model
open IsaWitness.Release.Instruction.Translation IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Tree IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
open OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Release.Export.Assumptions.ChipPremises
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Step.S3DcVa
namespace Fp
def state [d : SynCore.Input] (m : Mapping) (entry : BitVec 64) : State :=
  let s := @CertiFFI.Card.Entry.CallSafety.Platform.Linked.state d m entry
  { s with regs := Register.CPACR_EL1.set (0x300000#64) s.regs }

variable [d : SynCore.Input] (m : Mapping) (entry : BitVec 64)

theorem enabled : Simd.Enabled (state m entry) := by
  constructor
  · intro _; input_decide
  · input_decide
  · input_decide
  · input_decide
  · intro h; exact absurd h (by input_decide)

theorem chip : IsaWitness.Release.Export.Assumptions.ChipPremises (state m entry) := by
  have chip := SynCore.Placed.chip entry
  exact ⟨chip.aa64el0, chip.noAArch32Above, chip.implementationParameters, chip.securityEncoding,
    ⟨chip.census.debugResources,chip.census.pmuCounters,chip.census.paMax,chip.census.zeroBlock,chip.census.brbeRecords,chip.census.rmeDependencies,
      ⟨chip.census.encoding.res0Walk,chip.census.encoding.mairEncodings,chip.census.encoding.gptConfig,chip.census.encoding.realmEL2⟩⟩, chip.intCfg, chip.nonSecure, chip.gcsEnRes0, chip.ls64Dep, chip.noMteStoreOnly,
    chip.mte4PAuth2, chip.el3SysTrapRes0⟩

theorem sameCfg (v : BitVec 64) : cfgAt (state m entry) v = cfgAt (Linked.state m entry) v := by
  refine IsaWitness.Release.Export.WalkCongr.cfgAt_eq_of_walkRegsEq_closed
    (s1 := state m entry) (s2 := Linked.state m entry)
    ⟨rfl, rfl, rfl, rfl, ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
     fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ v
  intro reg hr
  have ne : reg ≠ .CPACR_EL1 := by intro eq; subst reg; cases hr
  simp [state, Register.CPACR_EL1, Regs.ref_BitVec_64_set, ne]

theorem software : KernelMaintainedCfg (state m entry).regs := by
  have h := SynCore.Placed.software entry
  refine ⟨?_,h.edscrNonDebug,h.mair,h.e0pd1⟩
  unfold Ctx.Holds
  input_decide

theorem off : Debug.Off (state m entry) := by
  haveI := SveV1.stepSupplier
  have user : Debug.UserCtx (state m entry) :=
    ⟨rfl, rfl, (SynCore.Placed.chip entry).noAArch32Above, (SynCore.Placed.chip entry).securityEncoding, (SynCore.Placed.chip entry).aa64el0, (SynCore.Placed.census entry).pmuCounters⟩
  refine ⟨?_, ⟨⟨2#32, ?_, rfl, rfl, .inr rfl⟩, ?_, ?_⟩,
    IsaWitness.ModelIface.Step.Export.UserDebugRegisters.speOff_of_regs user (SynCore.Placed.chip entry).nonSecure (software m entry), rfl,
    IsaWitness.ModelIface.Step.Export.UserDebugRegisters.brbeOff_of_regs user (SynCore.Placed.chip entry).nonSecure (software m entry)⟩
  · input_decide
  · intro t h
    refine ⟨t, ?_, rfl, rfl, rfl, rfl⟩
    change EStateM.Result.ok (Sail.BitVec.updateSubrange (Register._EDSCR.get t.regs) 30 29
      (BitVec.slice (Register.MDCCSR_EL0.get t.regs) 29 2)) t = _
    rw [h.1]
    congr 1 <;> input_decide
  · intro t h
    refine ⟨t, ?_, rfl, rfl, rfl, rfl⟩
    change EStateM.Result.ok (Sail.BitVec.updateSubrange (Register._EDECCR.get t.regs) 31 0
      (BitVec.slice (Register.OSECCR_EL1.get t.regs) 0 32)) t = _
    rw [h.1]
    congr 1 <;> input_decide
  · input_decide

theorem memOk : Mem.Store.MemPremises (state m entry) := ⟨rfl, rfl, by input_decide⟩

theorem cfgScope : CfgScope (state m entry) := by unfold CfgScope; input_decide

theorem backed (hm : m.checked = true) : DataMemoryBacked (state m entry) := by
  have h := Mapping.dataBacked (d := d) hm entry
  constructor
  · simp only [sameCfg]; exact h.cfg
  · simp only [sameCfg]; exact h.walkBacked
  · simp only [sameCfg]; exact h.pageBacked
  · simp only [sameCfg]; exact h.tablesProtected
  · intro k; input_decide

theorem maintained (hm : m.checked = true) : OsMaintainedPremises (state m entry) := by
  refine ⟨(software m entry), (off m entry), ?_, ⟨?_, ?_⟩, ⟨(SynCore.Placed.chip entry).intCfg.1, (SynCore.Placed.chip entry).intCfg.2.2.1, ?_⟩,
    (memOk m entry), ?_, rfl, (backed m entry hm)⟩
  all_goals first | rfl | input_decide | (unfold PerfUserAccessOff; input_decide)

theorem reset : seeReset (state m entry) = state m entry := by
  have h : (state m entry).regs.bank_Int .SEE = -1 := by input_decide
  have e : Register.SEE.set (-1) (state m entry).regs = (state m entry).regs := by
    simp only [Register.SEE, Regs.ref_Int_set]
    rw [← h, IsaWitness.Std.UserView.LocAlg.regmap_set_self]
  unfold seeReset
  rw [e]

theorem entryRun : IsaWitness.Release.Export.S3RebuildStart.EntryRun (state m entry) :=
  ⟨SynCore.el, by input_decide, by input_decide, by input_decide, SynCore.bttNotReset, SynCore.il⟩

theorem userP : IsaWitness.Release.Export.CycleKeepsUserOk.userP (state m entry) := by
  unfold IsaWitness.Release.Export.CycleKeepsUserOk.userP
  input_decide

theorem emu : ModelEmulatorOff (state m entry) := by unfold ModelEmulatorOff; input_decide

private def isSomeNS : Option SecurityState → Bool
  | some .SS_NonSecure => true
  | _ => false


omit d in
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
  (runVal (AlignmentEnforced ()) (state m entry) = some false) ∧
  (runVal (AArch64_S1Enabled cc.regime aa.acctype) (state m entry) = some true) ∧
  (isSomeNS (some aa.ss) = true) ∧
  (isSomeNS (runVal (CurrentSecurityState ()) (state m entry)) = true) ∧
  (runVal (AArch64_GenerateDebugExceptions ()) (state m entry) = some true ∨ runVal
      (AArch64_GenerateDebugExceptions ()) (state m entry) = some false) ∧
  (runVal (HaltOnBreakpointOrWatchpoint ()) (state m entry) = some false) ∧
  (_get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get (state m entry).regs) = 0#1) ∧
  (aa.el = EL0) ∧
  (aa.transactional = false ∧ aa.nonfault = false ∧ aa.firstfault = false ∧ aa.ls64 = false ∧
      aa.tagaccess = false ∧ aa.a32lsmd = false) ∧
  Register.SEE.get (state m entry).regs < 0 ∧ featureAt (state m entry).regs .FEAT_LS64 = false

private def check : Option Translate.Cfg → Option AccessDescriptor → Bool
  | some cc, some aa => decide (Conj m entry cc aa ∧ cc.oaBits < 56)
  | _, _ => false

private theorem checkOK : check m entry (cfgAt (state m entry) 0x48#64) (ifetchAcc (state m entry)) = true := by
  rw [sameCfg, Mapping.cfg]
  input_decide

private theorem fetchScope (hm : m.checked = true) {c : Translate.Cfg} {acc : AccessDescriptor}
    (hc : cfgAt (state m entry) entry = some c) (h : Conj m entry c acc) :
    InScope (state m entry) entry acc c := by
  obtain ⟨kind, _, onS1, ss, ns, gen, halt, mde, el, plain, _⟩ := h
  have secure : acc.ss = .SS_NonSecure := Option.some.inj (eq_of_isSomeNS ss)
  refine ⟨hc, el, secure, .inr (.inl ?_), plain, onS1, rfl, rfl, (SynCore.Placed.chip entry).aa64el0,
    (SynCore.Placed.chip entry).noAArch32Above, ?_, rfl, ⟨?_, halt⟩, ?_⟩
  · cases e : acc.acctype <;> rw [e] at kind <;> first | rfl | cases kind
  · rw [secure]; exact eq_of_isSomeNS ns
  · rcases gen with g | g
    · exact ⟨true, g, .inr mde⟩
    · exact ⟨false, g, .inr mde⟩
  · intro a ha i hi
    obtain ⟨present, mmio⟩ := Mapping.walkBacked hm (by rw [← sameCfg]; exact hc) ha i hi
    simpa only [state, isMMIO, Bool.or_eq_false_iff, beq_eq_false_iff_ne] using And.intro present mmio

/-- The entry's fetch configuration: in scope at the PC, output size below 56 bits. -/
theorem cfg0 (hm : m.checked = true)
    (half : cfgAt (state m entry) entry = cfgAt (state m entry) 0x48#64) : ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc (state m entry) = some acc ∧
    Translate.InScope (state m entry) (state m entry).regs._PC acc c ∧ c.oaBits < 56 := by
  have h := checkOK m entry
  cases hc : cfgAt (state m entry) 0x48#64 <;> rw [hc] at h
  · cases h
  rename_i c
  cases ha : ifetchAcc (state m entry) <;> rw [ha] at h
  · cases h
  rename_i acc
  have facts : Conj m entry c acc ∧ c.oaBits < 56 := of_decide_eq_true h
  exact ⟨c, acc, rfl, fetchScope m entry hm (half.trans hc) facts.1, facts.2⟩

end Fp
end CertiFFI.Card.Entry.CallSafety.Platform.Linked
end
