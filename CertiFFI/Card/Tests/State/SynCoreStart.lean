/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Assumptions.Premises
import IsaWitness.Base.Tools.InputDecide
public import CertiFFI.Card.Tests.State.SynCoreSys
public import CertiFFI.Card.Rules.Release.Export.S3RebuildStart
/-!
# Single-transfer entry facts

Establish the start conditions at the original address and at other low entry PCs.
-/

@[expose] public noncomputable section
open CertiFFI.Card.Execution.Assumptions
open CertiFFI.Card.Execution.Assumptions.ChipPremises
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open CertiFFI.Card.Rules.Release.Export.S3RebuildStart
open CertiFFI.Card.Rules.Release.Export.SynCore.Input
open CertiFFI.Card.Tests.State.W11
set_option autoImplicit false
namespace CertiFFI.Card.Rules.Release.Export.SynCore
variable [d : Input]
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.ModelIface.Model
open IsaWitness.Release.Instruction.Translation IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Sail ArmFull ArmFull.Functions

private theorem backed (x : Nat) (h : x < 0x4000 ∨ (0x20000 ≤ x ∧ x < 0x21000)) :
    BackedRam stS x :=
  backed_F ⟨x, h⟩

private theorem layout (va : BitVec 64) (c : Cfg) (hc : cfgAt stS va = some c) :
    ChainLayout c (memOf stS) CertiFFI.Card.Tests.State.W11.tbM CertiFFI.Card.Tests.State.W11.tbM 0x20000 :=
  layout_F ⟨(va, c), hc⟩

section B
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
open IsaWitness.Std.Cycle.Proof

/-- `stS` is already a cycle start (`SEE = -1`). -/
theorem seeReset_stS : seeReset stS = stS := by
  have h : stS.regs.bank_Int .SEE = -1 := by input_decide
  have e : Register.SEE.set (-1) stS.regs = stS.regs := by
    simp only [Register.SEE, Regs.ref_Int_set]
    rw [← h, IsaWitness.Std.UserView.LocAlg.regmap_set_self]
  unfold seeReset
  rw [e]

private theorem bttB : (match stS.regs.Branchtypetaken with
    | .BranchType_RESET => false | _ => true) = true := by input_decide

theorem bttNotReset : IsaWitness.Std.UserView.BttNotReset stS.regs := by
  unfold IsaWitness.Std.UserView.BttNotReset
  have h := bttB
  intro e
  rw [e] at h
  cases h

theorem entryRun : CertiFFI.Card.Rules.Release.Export.S3RebuildStart.EntryRun stS :=
  ⟨el, by input_decide, by input_decide, by input_decide, bttNotReset, il⟩

theorem userP : CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk.userP stS := by
  unfold CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk.userP; input_decide

theorem emu : ModelEmulatorOff stS := by unfold ModelEmulatorOff; input_decide

private theorem regimeB : (match runVal (TranslationRegime EL0) stS with
    | some .Regime_EL20 => true | _ => false) = true := by input_decide

theorem regime : runVal (TranslationRegime EL0) stS = some .Regime_EL20 := by
  have h := regimeB
  cases hr : runVal (TranslationRegime EL0) stS with
  | none => rw [hr] at h; cases h
  | some r => rw [hr] at h; cases r <;> first | rfl | cases h
theorem tge : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get stS.regs) = 1#1 := by input_decide
theorem irq : _get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get stS.regs) = 0#1 := by input_decide

namespace Placed
variable (entry : BitVec 64)

theorem reset : seeReset (state entry) = state entry := by
  have h : (state entry).regs.bank_Int .SEE = -1 := by input_decide
  have e : Register.SEE.set (-1) (state entry).regs = (state entry).regs := by
    simp only [Register.SEE, Regs.ref_Int_set]
    rw [← h, IsaWitness.Std.UserView.LocAlg.regmap_set_self]
  unfold seeReset
  rw [e]

theorem entryRun : CertiFFI.Card.Rules.Release.Export.S3RebuildStart.EntryRun (state entry) :=
  ⟨el, by input_decide, by input_decide, by input_decide, bttNotReset, il⟩

theorem userP : CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk.userP (state entry) := by
  unfold CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk.userP
  input_decide

theorem emu : ModelEmulatorOff (state entry) := by unfold ModelEmulatorOff; input_decide

end Placed

private def goodAlt (alt : Translate.Alt) : Bool :=
  alt.update.isNone && match alt.outcome with
    | .ok pa _ _ _ => pa == 0x20048
    | _ => false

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

namespace Placed
variable (entry : BitVec 64)

private abbrev Conj (cc : Translate.Cfg) (aa : AccessDescriptor) : Prop :=
  ((translate cc byteC (accessOf aa true) 0x48#64).alts.all goodAlt = true) ∧
  ((translate cc byteC (accessOf aa true) 0x48#64).residuals.isEmpty = true) ∧
  (isIFetch aa.acctype = true) ∧
  (runVal (AlignmentEnforced ()) (state entry) = some false) ∧
  (runVal (AArch64_S1Enabled cc.regime aa.acctype) (state entry) = some true) ∧
  (isSomeNS (some aa.ss) = true) ∧
  (isSomeNS (runVal (CurrentSecurityState ()) (state entry)) = true) ∧
  (runVal (AArch64_GenerateDebugExceptions ()) (state entry) = some true ∨ runVal
      (AArch64_GenerateDebugExceptions ()) (state entry) = some false) ∧
  (runVal (HaltOnBreakpointOrWatchpoint ()) (state entry) = some false) ∧
  (_get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get (state entry).regs) = 0#1) ∧
  (aa.el = EL0) ∧
  (aa.transactional = false ∧ aa.nonfault = false ∧ aa.firstfault = false ∧ aa.ls64 = false ∧
      aa.tagaccess = false ∧ aa.a32lsmd = false) ∧
  Register.SEE.get (state entry).regs < 0 ∧ featureAt (state entry).regs .FEAT_LS64 = false

private def check : Option Translate.Cfg → Option AccessDescriptor → Bool
  | some cc, some aa => decide (Conj entry cc aa ∧ cc.oaBits < 56)
  | _, _ => false

private theorem checked : check entry (cfgAt (state entry) 0x48#64) (ifetchAcc (state entry)) = true := by
  rw [cfgAt_state, cfgBase]
  cases d with | mk _ _ _ w _ => cases w <;> input_decide

private theorem fetchScope {c : Translate.Cfg} {acc : AccessDescriptor}
    (hc : cfgAt (state entry) entry = some c) (h : Conj entry c acc) :
    InScope (state entry) entry acc c := by
  obtain ⟨_, _, kind, _, onS1, ss, ns, gen, halt, mde, el, plain, _⟩ := h
  have secure : acc.ss = .SS_NonSecure := Option.some.inj (eq_of_isSomeNS ss)
  refine ⟨hc, el, secure, .inr (.inl ?_), plain, onS1, rfl, rfl, (chip entry).aa64el0,
    (chip entry).noAArch32Above, ?_, rfl, ⟨?_, halt⟩, ?_⟩
  · cases e : acc.acctype <;> rw [e] at kind <;> first | rfl | cases kind
  · rw [secure]; exact eq_of_isSomeNS ns
  · rcases gen with g | g
    · exact ⟨true, g, .inr mde⟩
    · exact ⟨false, g, .inr mde⟩
  · intro a ha i hi
    rw [cfgAt_state] at hc
    rw [memOf_state] at ha
    obtain ⟨l, hl, _, bound, _⟩ := chain_reads (layout _ c hc) _ _ a ha
    unfold CertiFFI.Card.Tests.State.W11.tbM at bound
    have hb : BackedRam (state entry) (a + i) := (backed_state entry _).mpr (backed _ (by omega))
    obtain ⟨present, mmio⟩ := hb
    simpa only [isMMIO, Bool.or_eq_false_iff, beq_eq_false_iff_ne] using And.intro present mmio

/-- The entry's fetch configuration: in scope at the PC, output size below 56 bits. -/
theorem cfg0
    (half : cfgAt (state entry) entry = cfgAt (state entry) 0x48#64) : ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc (state entry) = some acc ∧
    Translate.InScope (state entry) (state entry).regs._PC acc c ∧ c.oaBits < 56 := by
  have h := checked entry
  cases hc : cfgAt (state entry) 0x48#64 <;> rw [hc] at h
  · cases h
  rename_i c
  cases ha : ifetchAcc (state entry) <;> rw [ha] at h
  · cases h
  rename_i acc
  have facts : Conj entry c acc ∧ c.oaBits < 56 := of_decide_eq_true h
  exact ⟨c, acc, rfl, fetchScope entry (half.trans hc) facts.1, facts.2⟩

end Placed

theorem cfg0 : ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc stS = some acc ∧
    Translate.InScope stS stS.regs._PC acc c ∧ c.oaBits < 56 := by
  rw [← Placed.origin]
  exact Placed.cfg0 _ rfl

/-- Every walk read of every VA hits backed RAM (the table pages). -/
private theorem readsBacked (va : BitVec 64) (c : Cfg) (hc : cfgAt stS va = some c) (acc : Access) :
    ∀ a ∈ (translate c (memOf stS) acc va).reads, ∀ i < 8,
      (stS.mem.get? (a + i)).isSome ∧ isMMIO (a + i) = false := by
  intro a ha i hi
  obtain ⟨l, hl, _, bound, _⟩ := chain_reads (layout va c hc) _ _ a ha
  unfold CertiFFI.Card.Tests.State.W11.tbM at bound
  exact backed (a + i) (by omega)

/-- **D-READDESCDISJ at `stS`.** Every EL0-readable PA lies in the code page, above every walk
read (the table pages). -/
theorem Placed.readDescDisjoint (entry : BitVec 64) :
    IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (Placed.state entry) := by
  intro x y c pa hc hp a ha i hi
  rw [Placed.cfgAt_state] at hc
  rw [Placed.memOf_state] at ha
  obtain ⟨l, hl, _, bound, _⟩ := chain_reads (layout y c hc) _ _ a ha
  unfold CertiFFI.Card.Tests.State.W11.tbM at bound
  unfold el0ReadPA? at hp
  rw [Placed.cfgAt_state, Placed.memOf_state] at hp
  cases hx : cfgAt stS x with
  | none => rw [hx] at hp; cases hp
  | some d =>
    rw [hx] at hp
    change (okResult (translate d (memOf stS) readAccess x)).bind
      (fun p => some p.1) = some pa at hp
    unfold okResult at hp
    split at hp
    · rename_i p attrs ng gp upd he
      cases hp
      have hm : (⟨.ok p attrs ng gp, upd⟩ : Alt) ∈ (translate d (memOf stS) readAccess x).alts :=
        by rw [he]; exact List.mem_singleton_self _
      have hpage := chain_ok_page (layout x d hx) hm rfl
      omega
    · cases hp

theorem readDescDisjoint : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint stS := by
  rw [← Placed.origin]
  exact Placed.readDescDisjoint _

end B
end CertiFFI.Card.Rules.Release.Export.SynCore
