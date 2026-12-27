/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Tests.State.W11.GoodCode
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Tests.State.W11.Debug

open IsaWitness.Release.Export.Assumptions (RunPremises)
@[expose] public noncomputable section
open CertiFFI.Card.Execution.Assumptions
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.Leak IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain
namespace CertiFFI.Card.Tests.State.W11
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

open IsaWitness.Std.Cycle.Proof
private def goodAlt (alt : Translate.Alt) : Bool :=
  alt.update.isNone && match alt.outcome with
    | .ok pa _ _ _ => pa == 0x20000
    | _ => false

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
  ((translate cc byte (accessOf aa true) 0#64).alts.all goodAlt = true) ∧
  ((translate cc byte (accessOf aa true) 0#64).residuals.isEmpty = true) ∧
  (isIFetch aa.acctype = true) ∧
  (runVal (AlignmentEnforced ()) st = some false) ∧
  (runVal (AArch64_S1Enabled cc.regime aa.acctype) st = some true) ∧
  (isSomeNS (some aa.ss) = true) ∧
  (isSomeNS (runVal (CurrentSecurityState ()) st) = true) ∧
  (runVal (AArch64_GenerateDebugExceptions ()) st = some true ∨ runVal
      (AArch64_GenerateDebugExceptions ()) st = some false) ∧
  (runVal (HaltOnBreakpointOrWatchpoint ()) st = some false) ∧
  (_get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get st.regs) = 0#1) ∧
  (aa.el = EL0) ∧
  (aa.transactional = false ∧ aa.nonfault = false ∧ aa.firstfault = false ∧ aa.ls64 = false ∧
      aa.tagaccess = false ∧ aa.a32lsmd = false) ∧
  Register.SEE.get st.regs < 0 ∧ featureAt st.regs .FEAT_LS64 = false

private def check : Option Translate.Cfg → Option AccessDescriptor → Bool
  | some cc, some aa => decide (Conj cc aa)
  | _, _ => false

private theorem checked : check (cfgAt st 0#64) (ifetchAcc st) = true := by decide +kernel

private theorem fetchScope {c : Translate.Cfg} {acc : AccessDescriptor}
    (hc : cfgAt st 0#64 = some c) (h : Conj c acc) :
    InScope st 0#64 acc c := by
  obtain ⟨_, _, kind, _, onS1, ss, ns, gen, halt, mde, el, plain, _⟩ := h
  have secure : acc.ss = .SS_NonSecure := Option.some.inj (eq_of_isSomeNS ss)
  refine ⟨hc, el, secure, .inr (.inl ?_), plain, onS1, rfl, rfl, chip.aa64el0,
    chip.noAArch32Above, ?_, rfl, ⟨?_, halt⟩, ?_⟩
  · cases e : acc.acctype <;> rw [e] at kind <;> first | rfl | cases kind
  · rw [secure]; exact eq_of_isSomeNS ns
  · rcases gen with g | g
    · exact ⟨true, g, .inr mde⟩
    · exact ⟨false, g, .inr mde⟩
  · intro a ha i hi
    obtain ⟨l, hl, _, bound, _⟩ := chain_reads (layout _ c hc) _ _ a ha
    unfold tbM at bound
    obtain ⟨present, mmio⟩ := backed (a + i) (by omega)
    simpa only [isMMIO, Bool.or_eq_false_iff, beq_eq_false_iff_ne] using And.intro present mmio

theorem fetch : ∃ c acc, RunPremises st c acc ∧ GoodCode c acc ∧
    featureAt st.regs .FEAT_LS64 = false := by
  have h := checked
  cases hc : cfgAt st 0#64 <;> rw [hc] at h
  · cases h
  rename_i c
  cases ha : ifetchAcc st <;> rw [ha] at h
  · cases h
  rename_i acc
  have facts : Conj c acc := of_decide_eq_true h
  have scope := fetchScope hc facts
  obtain ⟨good, residual, _, _, _, _, _, _, _, _, _, _, see, ls⟩ := facts
  have ok : GoodCode c acc := by
    intro alt ht
    rw [mem] at ht
    have bits := List.all_eq_true.mp good alt ht
    unfold goodAlt at bits
    obtain ⟨upd, dst⟩ := Bool.and_eq_true_iff.mp bits
    refine ⟨Option.isNone_iff_eq_none.mp upd, ?_⟩
    split at dst
    · rename_i pa a g p eq
      have := beq_iff_eq.mp dst
      exact ⟨a,g,p, by rw [eq, this]⟩
    · cases dst
  refine ⟨c, acc, ⟨rfl, rfl, see, .inl chip.intCfg.2.2.1, ha,
    .mapped scope memOk ?_, ?_, ?_, rfl⟩, ok, ls⟩
  · intro alt ht
    obtain ⟨none, a,g,p,out⟩ := ok alt ht
    refine ⟨0x20000,a,g,p,out,fun i hi => (backed _ (by omega)).2,by decide,?_⟩
    rw [none]
    exact fun i hi => (backed _ (by omega)).1
  · rw [mem]
    exact List.isEmpty_iff.mp residual
  · intro e; cases e

end CertiFFI.Card.Tests.State.W11
