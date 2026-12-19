/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbIrqBase
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitnessStart
import CertiFFI.Card.Bridge.Release.Export.SveV1.Step
/-!
# [X] The lessThanBit entry facts at `stP` (lane W, export, part 1b)

The entry facts of `LtbIrqBase`'s `stP` that do not only read registers: `EntryRun`, `userP`, the
emulator flag and `CfgScope` (the last three transported from `stC`'s, since `stP` differs only in
`__GIC_Pending`), the memory backing, the kernel-maintained premises, and the translation-side facts
(walk backing, `ReadDescDisjoint`, `NormalLeaf`, the card range's EL0 bytes, transported through
`cfgAt_stP` and `memOf_stP`; the fetch configuration at the PC, decided on `stP`).
-/
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Release
open CertiFFI.Card.Execution.Memory.Translation IsaWitness.ModelIface.Arch.L3A.Chain
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness (stC)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbIrqWitness
open IsaWitness.Release IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
attribute [local instance] IsaWitness.Std.SveV1.stepSupplier

section Regs
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Step.S3DcVa
open IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped

theorem entryRun : CertiFFI.Card.Rules.Release.Export.S3RebuildStart.EntryRun stP :=
  ⟨el, by decide +kernel, by decide +kernel, by decide +kernel, bttNotReset, il⟩

theorem userP : CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk.userP stP := by
  unfold stP; exact LtbWitness.userP

theorem emu : ModelEmulatorOff stP := by unfold stP; exact LtbWitness.emu

theorem memOk : Mem.Store.MemPremises stP := ⟨rfl, rfl, rfl⟩

theorem cfgScope : CfgScope stP := by unfold stP; exact LtbWitness.cfgScope

theorem dataBacked : DataMemoryBacked stP := by
  have h := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.dataBacked
  obtain ⟨c1, c2, c3, c4, c5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simpa only [cfgAt_stP, memOf_stP, BackedRam, mem_stP]

theorem maintained : OsMaintainedPremises stP := by
  refine ⟨software, off, ?_, ⟨?_, ?_⟩, ⟨chip.intCfg.1, chip.intCfg.2.2.1, ?_⟩,
    memOk, ?_, rfl, dataBacked⟩
  all_goals first | rfl | decide +kernel

end Regs


/-! ## The translation-side entry facts at `stP` (by `cfgAt_stP`, `memOf_stP`, `mem_stP`) -/

section T
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
open IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped

theorem backed (x : Nat) (h : x < 0x4000 ∨ (0x20000 ≤ x ∧ x < 0x21000)) : BackedRam stP x := by
  have hb := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.backed x h
  unfold BackedRam at hb ⊢
  rw [mem_stP]; exact hb

/-- Every walk read of every VA hits backed RAM (the table pages). -/
theorem readsBacked (va : BitVec 64) (c : Cfg) (hc : cfgAt stP va = some c) (acc : Access) :
    ∀ a ∈ (translate c (memOf stP) acc va).reads, ∀ i < 8,
      (stP.mem.get? (a + i)).isSome ∧ isMMIO (a + i) = false := by
  rw [cfgAt_stP] at hc
  rw [memOf_stP, mem_stP]
  exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.readsBacked va c hc acc

/-- **D-READDESCDISJ at `stP`.** -/
theorem readDescDisjoint : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint stP := by
  intro x y c pa hc hp
  rw [cfgAt_stP] at hc
  rw [el0ReadPA_stP] at hp
  rw [memOf_stP]
  exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.readDescDisjoint x y c pa hc hp

/-- **D-NORMALLEAF on the card range at `stP`.** -/
theorem normalLeaf (i : Nat) (hi : i < 0x180) :
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf stP (BitVec.ofNat 64 i) := by
  intro c hc
  rw [cfgAt_stP] at hc
  rw [memOf_stP]
  exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.normalLeaf i hi c hc

theorem readByte (i : Nat) (hi : i < 0x180) :
    el0ReadByte? stP (BitVec.ofNat 64 i) =
      some (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.pageByte i) ∧
      (el0FetchPA? stP (BitVec.ofNat 64 i)).isSome := by
  rw [el0ReadByte_stP, el0FetchPA_stP]
  exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.readByte i hi

private def goodAlt (alt : Translate.Alt) : Bool :=
  alt.update.isNone && match alt.outcome with
    | .ok pa _ _ _ => pa == 0x20080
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
  ((translate cc CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.byteC (accessOf aa true) 0x80#64).alts.all
      goodAlt = true) ∧
  ((translate cc CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.byteC (accessOf aa true)
      0x80#64).residuals.isEmpty = true) ∧
  (isIFetch aa.acctype = true) ∧
  (runVal (AlignmentEnforced ()) stP = some false) ∧
  (runVal (AArch64_S1Enabled cc.regime aa.acctype) stP = some true) ∧
  (isSomeNS (some aa.ss) = true) ∧
  (isSomeNS (runVal (CurrentSecurityState ()) stP) = true) ∧
  (runVal (AArch64_GenerateDebugExceptions ()) stP = some true ∨ runVal
      (AArch64_GenerateDebugExceptions ()) stP = some false) ∧
  (runVal (HaltOnBreakpointOrWatchpoint ()) stP = some false) ∧
  (_get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get stP.regs) = 0#1) ∧
  (aa.el = EL0) ∧
  (aa.transactional = false ∧ aa.nonfault = false ∧ aa.firstfault = false ∧ aa.ls64 = false ∧
      aa.tagaccess = false ∧ aa.a32lsmd = false) ∧
  Register.SEE.get stP.regs < 0 ∧ featureAt stP.regs .FEAT_LS64 = false

private def check : Option Translate.Cfg → Option AccessDescriptor → Bool
  | some cc, some aa => decide (Conj cc aa)
  | _, _ => false

private theorem checked : check (cfgAt stP 0x80#64) (ifetchAcc stP) = true := by decide +kernel

private theorem fetchScope {c : Translate.Cfg} {acc : AccessDescriptor}
    (hc : cfgAt stP 0x80#64 = some c) (h : Conj c acc) :
    InScope stP 0x80#64 acc c := by
  obtain ⟨_, _, kind, _, onS1, ss, ns, gen, halt, mde, el, plain, _⟩ := h
  have secure : acc.ss = .SS_NonSecure := Option.some.inj (eq_of_isSomeNS ss)
  have hcC : cfgAt stC 0x80#64 = some c := by rw [← cfgAt_stP]; exact hc
  refine ⟨hc, el, secure, .inr (.inl ?_), plain, onS1, rfl, rfl, chip.aa64el0,
    chip.noAArch32Above, ?_, rfl, ⟨?_, halt⟩, ?_⟩
  · cases e : acc.acctype <;> rw [e] at kind <;> first | rfl | cases kind
  · rw [secure]; exact eq_of_isSomeNS ns
  · rcases gen with g | g
    · exact ⟨true, g, .inr mde⟩
    · exact ⟨false, g, .inr mde⟩
  · intro a ha i hi
    rw [memOf_stP] at ha
    obtain ⟨l, hl, _, bound, _⟩ :=
      chain_reads (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.layout _ c hcC) _ _ a ha
    unfold CertiFFI.Card.Tests.State.W11.tbM at bound
    obtain ⟨present, mmio⟩ := backed (a + i) (by omega)
    simpa only [isMMIO, Bool.or_eq_false_iff, beq_eq_false_iff_ne] using And.intro present mmio

/-- The entry's fetch configuration at `stP`: in scope at the PC, output size below 56 bits. -/
theorem cfg0 : ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc stP = some acc ∧
    Translate.InScope stP stP.regs._PC acc c ∧ c.oaBits < 56 := by
  have h := checked
  cases hc : cfgAt stP 0x80#64 <;> rw [hc] at h
  · cases h
  rename_i c
  cases ha : ifetchAcc stP <;> rw [ha] at h
  · cases h
  rename_i acc
  have facts : Conj c acc := of_decide_eq_true h
  have h0 : CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.chkC 0x80 (cfgAt stC 0#64) = true :=
    List.all_eq_true.mp CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.chkAll 0x80
      (List.mem_range.mpr (by decide))
  rw [← CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cfgAt_low 0x80 (by decide)] at h0
  change CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.chkC 0x80 (cfgAt stC 0x80#64) = true at h0
  rw [← cfgAt_stP, hc] at h0
  simp only [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.chkC, Bool.and_eq_true, decide_eq_true_eq] at h0
  exact ⟨c, acc, rfl, by rw [pc]; exact fetchScope hc facts, h0.2⟩

end T

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbIrqWitness
end
