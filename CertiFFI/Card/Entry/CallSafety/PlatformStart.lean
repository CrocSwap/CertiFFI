/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.PlatformTree
import IsaWitness.Base.Tools.InputDecide
import IsaWitness.Release.Export.SveV1.Step

/-! Reuse the placed register configuration. Rebuild the state-dependent
conditions with the checked tree, including the fetch descriptor reads. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Platform.Linked
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.ModelIface.Model
open IsaWitness.Release.Instruction.Translation IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Tree IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
open CertiFFI.Card.Execution.Assumptions
open CertiFFI.Card.Execution.Assumptions.ChipPremises
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Step.S3DcVa
namespace Mapping
variable [d : SynCore.Input] (m : Mapping) (entry : BitVec 64)

theorem off : Debug.Off (state m entry) := by
  haveI := SveV1.stepSupplier
  have user : Debug.UserCtx (state m entry) :=
    ⟨rfl, rfl, (SynCore.Placed.chip entry).noAArch32Above, (SynCore.Placed.chip entry).securityEncoding, (SynCore.Placed.chip entry).aa64el0, (SynCore.Placed.census entry).pmuCounters⟩
  refine ⟨?_, ⟨⟨2#32, ?_, rfl, rfl, .inr rfl⟩, ?_, ?_⟩,
    IsaWitness.ModelIface.Step.Export.UserDebugRegisters.speOff_of_regs user (SynCore.Placed.chip entry).nonSecure (SynCore.Placed.software entry), rfl,
    IsaWitness.ModelIface.Step.Export.UserDebugRegisters.brbeOff_of_regs user (SynCore.Placed.chip entry).nonSecure (SynCore.Placed.software entry)⟩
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

theorem maintained (hm : m.checked = true) : OsMaintainedPremises (state m entry) := by
  refine ⟨(SynCore.Placed.software entry), (off m entry), ?_, ⟨?_, ?_⟩, ⟨(SynCore.Placed.chip entry).intCfg.1, (SynCore.Placed.chip entry).intCfg.2.2.1, ?_⟩,
    (memOk m entry), ?_, rfl, (dataBacked hm entry)⟩
  all_goals first | rfl | input_decide | (unfold PerfUserAccessOff; input_decide)

theorem reset : seeReset (state m entry) = state m entry := by
  have h : (state m entry).regs.bank_Int .SEE = -1 := by input_decide
  have e : Register.SEE.set (-1) (state m entry).regs = (state m entry).regs := by
    simp only [Register.SEE, Regs.ref_Int_set]
    rw [← h, IsaWitness.Std.UserView.LocAlg.regmap_set_self]
  unfold seeReset
  rw [e]

theorem entryRun : CertiFFI.Card.Rules.Release.Export.S3RebuildStart.EntryRun (state m entry) :=
  ⟨SynCore.el, by input_decide, by input_decide, by input_decide, SynCore.bttNotReset, SynCore.il⟩

theorem userP : CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk.userP (state m entry) := by
  unfold CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk.userP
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
  rw [cfg]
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
    obtain ⟨present, mmio⟩ := walkBacked hm hc ha i hi
    simpa only [isMMIO, Bool.or_eq_false_iff, beq_eq_false_iff_ne] using And.intro present mmio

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

end Mapping
end CertiFFI.Card.Entry.CallSafety.Platform.Linked
end
