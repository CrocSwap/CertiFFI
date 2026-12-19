/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Entry
import CertiFFI.Card.Bridge.Release.Export.SveV1.Step
/-!
# [X] The card's view facts at the two CT0 witness states (CT0 O16, part 2)

The EL0 views of `LtbCt0Witness.stK k` the card's start and its view invariant (`XView`) take:
the EL0 read and fetch PAs are `stC`'s (`el0ReadPA_stK`, `el0FetchPA_stK`), hence
`ReadDescDisjoint`, `NormalLeaf` on the card range, the code bytes at every card word
(`codeAt_stK`), backed walk reads, and the fetch configuration at the PC (`cfg0_stK`, decided on
each state).
-/
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Release
open CertiFFI.Card.Execution.Memory.Translation IsaWitness.ModelIface.Arch.L3A.Chain
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness (stC byteC pageByte)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
open IsaWitness.Release IsaWitness.Release.Export
set_option autoImplicit false
attribute [local instance] IsaWitness.Std.SveV1.stepSupplier
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

theorem el0ReadPA_stK (k : Bool) (x : BitVec 64) : el0ReadPA? (stK k) x = el0ReadPA? stC x := by
  unfold el0ReadPA?
  rw [cfgAt_stK]
  cases hc : cfgAt stC x with
  | none => simp only [Option.bind_eq_bind, Option.bind_none]
  | some c => simp only [Option.bind_eq_bind, Option.bind_some]; rw [translate_stK k x c hc]

theorem el0FetchPA_stK (k : Bool) (x : BitVec 64) :
    el0FetchPA? (stK k) x = el0FetchPA? stC x := by
  unfold el0FetchPA?
  rw [cfgAt_stK]
  cases hc : cfgAt stC x with
  | none => simp only [Option.bind_eq_bind, Option.bind_none]
  | some c => simp only [Option.bind_eq_bind, Option.bind_some]; rw [translate_stK k x c hc]

theorem readDescDisjoint_stK (k : Bool) :
    IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (stK k) := by
  intro x y c pa hc hp a ha i hi
  rw [cfgAt_stK] at hc
  rw [el0ReadPA_stK] at hp
  rw [translate_stK k y c hc] at ha
  exact LtbWitness.readDescDisjoint x y c pa hc hp a ha i hi

theorem normalLeaf_stK (k : Bool) (i : Nat) (hi : i < 0x180) :
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (stK k) (BitVec.ofNat 64 i) := by
  intro c hc level a d t hl
  rw [cfgAt_stK] at hc
  rw [translate_stK k _ c hc] at hl
  exact LtbWitness.normalLeaf i hi c hc level a d t hl

/-- Every walk read at `stK k` (any access) is backed RAM, outside MMIO. -/
theorem readsBacked_stK (k : Bool) (va : BitVec 64) (c : Cfg) (hc : cfgAt (stK k) va = some c)
    (acc : Access) : ∀ a ∈ (translate c (memOf (stK k)) acc va).reads, ∀ i < 8,
      ((stK k).mem.get? (a + i)).isSome ∧ isMMIO (a + i) = false := by
  intro a ha i hi
  rw [cfgAt_stK] at hc
  rw [translate_stK k va c hc] at ha
  obtain ⟨h1, h2⟩ := LtbWitness.readsBacked va c hc acc a ha i hi
  exact ⟨by rw [present_iff]; exact h1, h2⟩

/-- The page byte above the secret limbs is `stC`'s. -/
theorem secByte_code (k : Bool) (o : Nat) (h : 0x80 ≤ o) : secByte k o = pageByte o := by
  have a : o ≠ 0x08 := by omega
  have b : o ≠ 0x48 := by omega
  simp only [secByte, a, b, ite_false]

/-- **The card range's code bytes at `stK k`**: VA `i ∈ [0x80, 0x180)` reads `pageByte i` and is
fetchable. -/
theorem codeByte_stK (k : Bool) (i : Nat) (h0 : 0x80 ≤ i) (hi : i < 0x180) :
    el0ReadByte? (stK k) (BitVec.ofNat 64 i) = some (pageByte i) ∧
      (el0FetchPA? (stK k) (BitVec.ofNat 64 i)).isSome := by
  refine ⟨by rw [readByte_stK k i hi, secByte_code k i h0], ?_⟩
  rw [el0FetchPA_stK]
  exact (LtbWitness.readByte i hi).2

/-! ## The fetch configuration at the PC -/

private def isIFetch : AccessType → Bool
  | .AccessType_IFETCH => true
  | _ => false

private def isSomeNS : Option SecurityState → Bool
  | some .SS_NonSecure => true
  | _ => false

private def isNS : SecurityState → Bool
  | .SS_NonSecure => true
  | _ => false

/-- The fetch-time facts at `stK k` (`InScope`'s run-dependent fields), as one Boolean. -/
private def chkE (k : Bool) : Bool :=
  match cfgAt stC 0x80#64, ifetchAcc (stK k) with
  | some cc, some aa =>
    isIFetch aa.acctype && isNS aa.ss && (aa.el == EL0) && decide (cc.oaBits < 56) &&
    !aa.transactional && !aa.nonfault && !aa.firstfault && !aa.ls64 && !aa.tagaccess &&
    !aa.a32lsmd &&
    (runVal (AArch64_S1Enabled cc.regime aa.acctype) (stK k) == some true) &&
    isSomeNS (runVal (CurrentSecurityState ()) (stK k)) &&
    (runVal (AArch64_GenerateDebugExceptions ()) (stK k)).isSome &&
    (runVal (HaltOnBreakpointOrWatchpoint ()) (stK k) == some false)
  | _, _ => false

private theorem chkET : chkE true = true := by decide +kernel
private theorem chkEF : chkE false = true := by decide +kernel
private theorem chkE_all (k : Bool) : chkE k = true := by
  cases k
  · exact chkEF
  · exact chkET

private theorem aa64K : featureAt regsK .FEAT_AA64EL0 = true := by decide +kernel
private theorem noA32K : featureAt regsK .FEAT_AA32EL1 = false ∧
    featureAt regsK .FEAT_AA32EL2 = false ∧ featureAt regsK .FEAT_AA32EL3 = false := by
  decide +kernel
private theorem noSpeK : Register.SPESampleInFlight.get regsK = false := by decide +kernel

/-- **The entry's fetch configuration at `stK k`**: in scope at the PC, output size below 56
bits. -/
theorem cfg0_stK (k : Bool) : ∃ (c : Translate.Cfg) (acc : AccessDescriptor),
    ifetchAcc (stK k) = some acc ∧ Translate.InScope (stK k) (stK k).regs._PC acc c ∧
      c.oaBits < 56 := by
  have h := chkE_all k
  unfold chkE at h
  split at h
  rotate_left
  · cases h
  rename_i cc aa hc ha
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨kind, ns⟩, ael⟩, oa⟩, tr⟩, nf⟩, ff⟩, ls⟩, tag⟩, a32⟩, s1⟩, cur⟩, gen⟩,
    halt⟩ := h
  have secure : aa.ss = .SS_NonSecure := by
    cases e : aa.ss <;> rw [e] at ns <;> first | rfl | cases ns
  have hcur : runVal (CurrentSecurityState ()) (stK k) = some aa.ss := by
    rw [secure]
    revert cur
    cases runVal (CurrentSecurityState ()) (stK k) with
    | none => intro c; cases c
    | some ss => intro c; cases ss <;> first | rfl | cases c
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp gen
  refine ⟨cc, aa, ha, ?_, oa⟩
  rw [regs_stK, pc]
  refine ⟨by rw [cfgAt_stK]; exact hc, ael, secure, .inr (.inl ?_), ⟨tr, nf, ff, ls, tag, a32⟩,
    s1, el, nRW, aa64K, noA32K, hcur, noSpeK, ⟨⟨g, hg, .inr mdeK⟩, halt⟩, ?_⟩
  · cases e : aa.acctype <;> rw [e] at kind <;> first | rfl | cases kind
  · intro a ha' i hi
    obtain ⟨h1, h2⟩ := readsBacked_stK k _ cc (by rw [cfgAt_stK]; exact hc) _ a ha' i hi
    refine ⟨h1, ?_, ?_⟩ <;> intro e <;> unfold isMMIO at h2 <;> simp_all

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
end
