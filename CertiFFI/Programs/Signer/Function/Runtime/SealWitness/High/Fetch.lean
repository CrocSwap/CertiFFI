/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.High.Inverse
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.High.Maintained
import CertiFFI.Card.Rules.Release.Export.CT0Frame
import CertiFFI.Card.Rules.Release.Export.SveV1Closed

@[expose] public noncomputable section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.Seal.HighWitness
open ArchWitness
open IsaWitness.Release IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.ModelIface.Model
open CertiFFI.Card.Execution.Memory.Translation IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Sail ArmFull ArmFull.Functions
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
def entryPC : BitVec 64 := up (ProgramWitness.bias + Facts.ct.envelope)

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
  (runVal (AlignmentEnforced ()) stateH = some false) ∧
  (runVal (AArch64_S1Enabled cc.regime aa.acctype) stateH = some true) ∧
  (isSomeNS (some aa.ss) = true) ∧
  (isSomeNS (runVal (CurrentSecurityState ()) stateH) = true) ∧
  (runVal (AArch64_GenerateDebugExceptions ()) stateH = some true ∨ runVal
      (AArch64_GenerateDebugExceptions ()) stateH = some false) ∧
  (runVal (HaltOnBreakpointOrWatchpoint ()) stateH = some false) ∧
  (_get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get stateH.regs) = 0#1) ∧
  (aa.el = EL0) ∧
  (aa.transactional = false ∧ aa.nonfault = false ∧ aa.firstfault = false ∧ aa.ls64 = false ∧
      aa.tagaccess = false ∧ aa.a32lsmd = false) ∧
  Register.SEE.get stateH.regs < 0 ∧ featureAt stateH.regs .FEAT_LS64 = false

private def check : Option Translate.Cfg → Option AccessDescriptor → Bool
  | some cc, some aa => decide (Conj cc aa)
  | _, _ => false

private theorem checked : check (cfgAt stateH entryPC) (ifetchAcc stateH) = true := by decide +kernel

private theorem fetchScope {c : Translate.Cfg} {acc : AccessDescriptor}
    (hc : cfgAt stateH entryPC = some c) (h : Conj c acc) :
    InScope stateH entryPC acc c := by
  obtain ⟨kind, _, onS1, ss, ns, gen, halt, mde, el, plain, _⟩ := h
  have secure : acc.ss = .SS_NonSecure := Option.some.inj (eq_of_isSomeNS ss)
  have hw := (chip memH).chip
  rw [reset] at hw
  refine ⟨hc, el, secure, .inr (.inl ?_), plain, onS1, rfl, rfl, hw.aa64el0,
    hw.noAArch32Above, ?_, rfl, ⟨?_, halt⟩, ?_⟩
  · cases e : acc.acctype <;> rw [e] at kind <;> first | rfl | cases kind
  · rw [secure]; exact eq_of_isSomeNS ns
  · rcases gen with g | g
    · exact ⟨true, g, .inr mde⟩
    · exact ⟨false, g, .inr mde⟩
  · intro a ha i hi
    have bound := reads hc _ a ha
    obtain ⟨present, mmio⟩ := backed (x := a + i) (.inl (by unfold tables; omega))
    simpa only [isMMIO, Bool.or_eq_false_iff, beq_eq_false_iff_ne] using And.intro present mmio

theorem cfg : ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc stateH = some acc ∧
    Translate.InScope stateH stateH.regs._PC acc c ∧ c.oaBits < 56 := by
  have h := checked
  cases hc : cfgAt stateH entryPC <;> rw [hc] at h
  · cases h
  rename_i c
  cases ha : ifetchAcc stateH <;> rw [ha] at h
  · cases h
  rename_i acc
  have props : Conj c acc := of_decide_eq_true h
  obtain ⟨d,hd,low,_⟩ := lowConfig (v := entryPC) (by decide +kernel)
  rw [hc] at hd
  cases hd
  exact ⟨c,acc,rfl,fetchScope hc props,low.oa.2⟩

end CertiFFI.Programs.Signer.Runtime.Seal.HighWitness
end
