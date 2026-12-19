/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0ReadyRegs
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Fetch
import CertiFFI.Card.Bridge.Release.Export.SveV1.Step
/-!
# [X] CT0's fetch readiness at the two witness states (CT0 non-vacuity, part 3)

`fetchReady_stK`: `FetchReady pubMem (stK k)` (CT0's `CC-TR-CODEPUB` fetch precondition) for
every public set `pubMem` containing the table pages (`< 0x4000`) and the card's first word
(PA `0x20080..0x20083`). The fetch at the PC goes to PA `0x20080` with no update; the walk is
`stC`'s (`translate_stK`, `tablesPublic_stK`); the fetch-time queries (`ifetchAcc`, stage 1 on,
security state, debug quiet) are decided on each state.
-/
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Release
open CertiFFI.Card.Execution.Memory.Translation IsaWitness.ModelIface.Arch.L3A.Chain
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness (stC byteC)
open IsaWitness.ModelIface.Step.TwoRun (fetchInstrRegs)
open IsaWitness.Std.Regime IsaWitness.Std.Mem
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
open IsaWitness.Release IsaWitness.Release.Export
set_option autoImplicit false
attribute [local instance] IsaWitness.Std.SveV1.stepSupplier
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

/-- The walk at `stK k` (no register update) is `stC`'s. -/
theorem translate_stK (k : Bool) (va : BitVec 64) (c : Cfg) (hc : cfgAt stC va = some c)
    (acc : Access) : translate c (memOf (stK k)) acc va = translate c (memOf stC) acc va := by
  have tba : IsaWitness.Std.ArchFacts.TableBytesAgree stC (stK k) va := by
    intro c' acc' hc' a ha i hi
    exact (memOf_low k _ (by
      obtain ⟨l, hl, _, bound, _⟩ := chain_reads (LtbWitness.layout va c' hc') _ _ a ha
      unfold CertiFFI.Card.Tests.State.W11.tbM at bound
      omega)).symm
  have hctl : Agree IsaWitness.Std.ArchFacts.translationControlLocs stC.regs (stK k).regs :=
    ctl_regsK
  exact (IsaWitness.Export.C2.translationStable stC (stK k) va hctl tba).2.1 c acc hc

private def isIFetch : AccessType → Bool
  | .AccessType_IFETCH => true
  | _ => false

private def isNS : SecurityState → Bool
  | .SS_NonSecure => true
  | _ => false

private def isSomeNS : Option SecurityState → Bool
  | some .SS_NonSecure => true
  | _ => false

private def isEL20 : Regime → Bool
  | .Regime_EL20 => true
  | _ => false

/-- The fetch-time facts at `stK k`, as one Boolean. -/
private def chk (k : Bool) : Bool :=
  match cfgAt stC 0x80#64, ifetchAcc (stK k) with
  | some cc, some aa =>
    (match okResult (translate cc byteC fetchAccess 0x80#64) with
      | some (pa, u) => pa == 0x20080 && u.isNone
      | none => false) &&
    isEL20 cc.regime && isIFetch aa.acctype && isNS aa.ss && (aa.el == EL0) &&
    !aa.transactional && !aa.nonfault && !aa.firstfault && !aa.ls64 && !aa.tagaccess &&
    !aa.a32lsmd &&
    (runVal (AArch64_S1Enabled cc.regime aa.acctype) (stF k) == some true) &&
    isSomeNS (runVal (CurrentSecurityState ()) (stF k)) &&
    (runVal (AArch64_GenerateDebugExceptions ()) (stF k)).isSome &&
    (runVal (HaltOnBreakpointOrWatchpoint ()) (stF k) == some false)
  | _, _ => false

private theorem chkT : chk true = true := by decide +kernel
private theorem chkF : chk false = true := by decide +kernel
private theorem chk_all (k : Bool) : chk k = true := by
  cases k
  · exact chkF
  · exact chkT

/-! ## Register facts after the fetch's register update (shared) -/

theorem regs_stF (k : Bool) : (stF k).regs = regsF := rfl

theorem elF : regsF.PSTATE.EL = 0#2 := by decide +kernel
theorem nRWF : regsF.PSTATE.nRW = 0#1 := by decide +kernel
theorem aa64F : featureAt regsF .FEAT_AA64EL0 = true := by decide +kernel
theorem noA32F : featureAt regsF .FEAT_AA32EL1 = false ∧ featureAt regsF .FEAT_AA32EL2 = false ∧
    featureAt regsF .FEAT_AA32EL3 = false := by decide +kernel
theorem noSpeF : Register.SPESampleInFlight.get regsF = false := by decide +kernel
theorem mdeF : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get regsF) = 0#1 := by decide +kernel

/-! ## Register facts at entry (shared) -/

theorem no32K : noAArch32Above regsK := by unfold noAArch32Above; decide +kernel
private theorem nsB : isNS (security0 regsK) = true := by decide +kernel
theorem nsK : security0 regsK = .SS_NonSecure := by
  have h := nsB
  revert h
  cases security0 regsK <;> intro h <;> first | rfl | cases h
theorem ssK : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get regsK) = 0#1 := by decide +kernel
theorem mdeK : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get regsK) = 0#1 := by decide +kernel
theorem hdeK : _get_EDSCR_Type_HDE (Register._EDSCR.get regsK) = 0#1 := by decide +kernel
theorem tlbK : Register.__tlb_enabled.get regsK = false := by decide +kernel
theorem rmeK : featureAt regsK .FEAT_RME = false := by decide +kernel
theorem lse2K : featureAt regsK .FEAT_LSE2 = true := by decide +kernel

private theorem inRam (x : Nat) (h : x < 0x4000 ∨ (0x20000 ≤ x ∧ x < 0x21000)) :
    x ∈ CertiFFI.Card.Tests.State.W11.ram := (CertiFFI.Card.Tests.State.W11.in_ram x).mpr h

private theorem present (k : Bool) (x : Nat) (h : x < 0x4000 ∨ (0x20000 ≤ x ∧ x < 0x21000)) :
    ((stK k).mem.get? x).isSome := by
  rw [lookup, ite_eq_left (inRam x h)]; rfl

/-- **CT0's fetch readiness at both witness states** (`CC-TR-CODEPUB`), for every public set
containing the table pages and the card's first word. -/
theorem fetchReady_stK (k : Bool) (pubMem : Nat → Prop)
    (hp : ∀ pa, pa < 0x4000 ∨ (0x20080 ≤ pa ∧ pa < 0x20084) → pubMem pa) :
    IsaWitness.Release.TwoRun.FetchReady pubMem (stK k) := by
  have h := chk_all k
  unfold chk at h
  split at h
  rotate_left
  · cases h
  rename_i cc aa hc ha
  rcases hR : okResult (translate cc byteC fetchAccess 0x80#64) with _ | ⟨pa, u⟩ <;>
    rw [hR] at h
  · simp at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, el20⟩, kind⟩, ns⟩, ael⟩, tr⟩, nf⟩, ff⟩, ls⟩, tag⟩, a32⟩,
    s1⟩, cur⟩, gen⟩, halt⟩ := h
  have secure : aa.ss = .SS_NonSecure := by
    cases e : aa.ss <;> rw [e] at ns <;> first | rfl | cases ns
  have hcur : runVal (CurrentSecurityState ()) (stF k) = some aa.ss := by
    rw [secure]
    revert cur
    cases runVal (CurrentSecurityState ()) (stF k) with
    | none => intro c; cases c
    | some ss => intro c; cases ss <;> first | rfl | cases c
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp gen
  refine ⟨by rw [regs_stK, pc]; decide, nRW, il, el, no32K, (chip k).securityEncoding, nsK, ssK,
    mdeK, hdeK, tlbK, rmeK, lse2K, tablesPublic_stK k pubMem (fun pa h => hp pa (.inl h)),
    aa, cc, 0x20080, none, ha, ?_, ?_, ?_, ?_, ?_⟩
  · cases e : aa.acctype <;> rw [e] at kind <;> first | rfl | cases kind
  · cases e : cc.regime <;> rw [e] at el20 <;> first | rfl | cases el20
  · rw [regs_stK, pc]
    change Translate.InScope (stF k) 0x80#64 aa cc
    refine ⟨by rw [cfgAt_fetch]; exact hc, ael, secure, .inr (.inl ?_), ⟨tr, nf, ff, ls, tag, a32⟩,
      s1, elF, nRWF, aa64F, noA32F, hcur, noSpeF, ⟨⟨g, hg, .inr mdeF⟩, halt⟩, ?_⟩
    · cases e : aa.acctype <;> rw [e] at kind <;> first | rfl | cases kind
    · intro a ha' i hi
      rw [translate_fetch k _ cc hc] at ha'
      obtain ⟨l, hl, _, bound, _⟩ := chain_reads (LtbWitness.layout _ cc hc) _ _ a ha'
      unfold CertiFFI.Card.Tests.State.W11.tbM at bound
      have hx : (a + i) >>> 16 = 0 := by rw [Nat.shiftRight_eq_div_pow]; omega
      refine ⟨by rw [mem_stF]; exact present k _ (.inl (by omega)), ?_, ?_⟩ <;> rw [hx] <;> decide
  · rw [regs_stK, pc, translate_stK k _ cc hc, LtbWitness.mem]; exact hR
  · intro i hi
    refine ⟨(LtbWitness.backed (0x20080 + i) (.inr ⟨by omega, by omega⟩)).2, hp _ (.inr
      ⟨by omega, by omega⟩), ?_⟩
    simpa [applyUpdate] using present k (0x20080 + i) (.inr ⟨by omega, by omega⟩)

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
end
