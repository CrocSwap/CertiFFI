/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.GprLoadAccess
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Ready
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0View
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Scope
public import CertiFFI.Card.Bridge.Release.TwoRun.LdpScope
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.DecodeNoErrRetWitness
import CertiFFI.Card.Bridge.Release.Export.SveV1.Step
/-!
# [X] The LDP read scope at the CT0 witness states (`ldpScope_stK`, D2049 for `LdpScope`)

`ldpScope_stK`: `LdpScope pubMem va (stK k)` at the four LDP data VAs of the card at its witness
entry (`x0 = 0`, `x1 = 0x40`: VAs `0x08`, `0x18`, `0x48`, `0x58`, i.e. `pa + 8`, `pa + 24`,
`pb + 8`, `pb + 24`) for every public set `pubMem` containing the table pages. Every EL0 read of
VA `i < 0x180` is the single result PA `0x20000 + i` with no access-flag update
(`LtbWitness.chkC`), so each 8-byte half of the 16-byte read (none of the four is in one aligned
quantity) is in scope at the unchanged state. The run-dependent facts (`AArch64_S1Enabled`, the
security state, debug quiet, the EL0 regime, `AlignmentEnforced`) are decided on each state;
`StepReady` is `retDecodeNoErr_nonvacuous`'s. The LdpScope conjunct of CT0's `ltbS` at word 0 is
thus satisfiable at the card's entry (OPEN ledger L4, `docs/ct/CT0-O9B-LDP-OPEN.md`).
-/
open IsaWitness.Release.Export.GprLoadAccess (accessOf_load)
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Release
open IsaWitness.ModelIface.Arch.L3A.Chain
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness (stC byteC)
open IsaWitness.Release.TwoRun IsaWitness.Release.TwoRun.LdpScope
open IsaWitness.Std.Mem.Store (MemPremises)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
open IsaWitness.Release.Export.GprLoadAccess
open IsaWitness.Release IsaWitness.Release.Export
set_option autoImplicit false
attribute [local instance] IsaWitness.Std.SveV1.stepSupplier
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

/-- A single successful result: every alternative is it. -/
theorem alts_of_okResult {r : Result} {pa : Nat} {u : Option LeafUpdate}
    (h : okResult r = some (pa, u)) :
    ∀ alt ∈ r.alts, (∃ a g p, alt.outcome = .ok pa a g p) ∧ alt.update = u := by
  unfold okResult at h
  split at h
  · rename_i pa' a' g' p' u' heq
    cases h
    intro alt halt
    rw [heq, List.mem_singleton] at halt
    subst halt
    exact ⟨⟨a', g', p', rfl⟩, rfl⟩
  · cases h

/-- The EL0 data read of VA `i < 0x180` at `stK k`: one result, PA `0x20000 + i`, no update. -/
theorem readAlt_stK (k : Bool) (i : Nat) (hi : i < 0x180) (c : Cfg)
    (hc : cfgAt (stK k) (BitVec.ofNat 64 i) = some c) :
    ∀ alt ∈ (translate c (memOf (stK k)) ⟨false, true, false, true⟩ (BitVec.ofNat 64 i)).alts,
      (∃ a g p, alt.outcome = .ok (0x20000 + i) a g p) ∧ alt.update = none := by
  rw [cfgAt_stK] at hc
  rw [translate_stK k _ c hc, LtbWitness.mem]
  have hk : LtbWitness.chkC i (cfgAt stC (BitVec.ofNat 64 i)) = true := by
    rw [LtbWitness.cfgAt_low i hi]
    exact List.all_eq_true.mp LtbWitness.chkAll i (List.mem_range.mpr hi)
  rw [hc] at hk
  simp only [LtbWitness.chkC, Bool.and_eq_true] at hk
  obtain ⟨⟨hk, -⟩, -⟩ := hk
  rcases hR : okResult (translate c byteC ⟨false, true, false, true⟩ (BitVec.ofNat 64 i))
    with _ | ⟨pa, u⟩
  · rw [hR] at hk; cases hk
  rw [hR] at hk
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hk
  obtain ⟨rfl, rfl⟩ := hk
  exact alts_of_okResult hR

/-- No leaf update leaves the state as it is. -/
theorem applyUpdate_none_state (ee : Bool) (s : State) :
    ({ s with mem := applyUpdate ee s.mem none } : State) = s := rfl

/-- The code page is backed RAM outside MMIO. -/
theorem codePage_stK (k : Bool) (x : Nat) (h0 : 0x20000 ≤ x) (h1 : x < 0x21000) :
    isMMIO x = false ∧ ((stK k).mem.get? x).isSome := by
  have hx : x >>> 16 = 2 := by rw [Nat.shiftRight_eq_div_pow]; omega
  refine ⟨by simp only [isMMIO, hx]; decide, ?_⟩
  rw [lookup, ite_eq_left ((CertiFFI.Card.Tests.State.W11.in_ram x).mpr (.inr ⟨h0, h1⟩))]
  rfl

private def isSomeNS : Option SecurityState → Bool
  | some .SS_NonSecure => true
  | _ => false

private def isEL20 : Regime → Bool
  | .Regime_EL20 => true
  | _ => false

private def isSomeEL20 : Option Regime → Bool
  | some .Regime_EL20 => true
  | _ => false

/-- The load-time facts at `stK k`, as one Boolean. -/
private def chkL (k : Bool) : Bool :=
  match cfgAt stC 0#64 with
  | some cc =>
    isEL20 cc.regime &&
    (runVal (AArch64_S1Enabled cc.regime .AccessType_GPR) (stK k) == some true) &&
    isSomeNS (runVal (CurrentSecurityState ()) (stK k)) &&
    (runVal (AArch64_GenerateDebugExceptions ()) (stK k)).isSome &&
    (runVal (HaltOnBreakpointOrWatchpoint ()) (stK k) == some false) &&
    isSomeEL20 (runVal (TranslationRegime EL0) (stK k)) &&
    (runVal (AlignmentEnforced ()) (stK k) == some false)
  | none => false

private theorem chkLT : chkL true = true := by decide +kernel
private theorem chkLF : chkL false = true := by decide +kernel
private theorem chkL_all (k : Bool) : chkL k = true := by
  cases k
  · exact chkLF
  · exact chkLT

/-- The load-time facts at `stK k`, unpacked. -/
theorem loadFacts (k : Bool) : ∃ cc, cfgAt stC 0#64 = some cc ∧
    cc.regime = .Regime_EL20 ∧
    runVal (AArch64_S1Enabled cc.regime .AccessType_GPR) (stK k) = some true ∧
    runVal (CurrentSecurityState ()) (stK k) = some .SS_NonSecure ∧
    (∃ g, runVal (AArch64_GenerateDebugExceptions ()) (stK k) = some g) ∧
    runVal (HaltOnBreakpointOrWatchpoint ()) (stK k) = some false ∧
    runVal (TranslationRegime EL0) (stK k) = some .Regime_EL20 ∧
    runVal (AlignmentEnforced ()) (stK k) = some false := by
  have h := chkL_all k
  unfold chkL at h
  split at h
  · rename_i cc hc
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨el, s1⟩, cur⟩, gen⟩, halt⟩, reg⟩, al⟩ := h
    refine ⟨cc, hc, ?_, s1, ?_, Option.isSome_iff_exists.mp gen, halt, ?_, al⟩
    · revert el; cases cc.regime <;> intro el <;> first | rfl | cases el
    · revert cur
      cases runVal (CurrentSecurityState ()) (stK k) with
      | none => intro c; cases c
      | some ss => intro c; cases ss <;> first | rfl | cases c
    · revert reg
      cases runVal (TranslationRegime EL0) (stK k) with
      | none => intro c; cases c
      | some g => intro c; cases g <;> first | rfl | cases c
  · cases h

private theorem aa64L : featureAt regsK .FEAT_AA64EL0 = true := by decide +kernel
private theorem noA32L : featureAt regsK .FEAT_AA32EL1 = false ∧
    featureAt regsK .FEAT_AA32EL2 = false ∧ featureAt regsK .FEAT_AA32EL3 = false := by
  decide +kernel
private theorem noSpeL : Register.SPESampleInFlight.get regsK = false := by decide +kernel

/-- An EL0 GPR load of VA `i < 0x180` is in scope at `stK k`, for every descriptor built from
registers meeting `AccRegsOk`. -/
theorem inScope_load_stK (k : Bool) (i : Nat) (hi : i < 0x180) (tag : Bool)
    (D : AccessDescriptor) (r : Regs) (hr : AccRegsOk r) (c : Cfg)
    (hc : cfgAt (stK k) (BitVec.ofNat 64 i) = some c) :
    InScope (stK k) (BitVec.ofNat 64 i) (Mem.accGPR0 .MemOp_LOAD false false tag D r) c := by
  obtain ⟨cc, hcc, _, s1, cur, ⟨g, hg⟩, halt, _, _⟩ := loadFacts k
  have ec : c = cc := by
    rw [cfgAt_stK, LtbWitness.cfgAt_low i hi, hcc] at hc
    exact (Option.some.inj hc).symm
  subst ec
  have hss : (Mem.accGPR0 .MemOp_LOAD false false tag D r).ss = .SS_NonSecure := hr.1
  refine ⟨hc, rfl, hss, .inl rfl, ⟨hr.2, rfl, rfl, rfl, rfl, rfl⟩, s1, ?_, ?_, ?_, ?_,
    by rw [hss]; exact cur, ?_, ⟨⟨g, hg, .inr ?_⟩, halt⟩, ?_⟩
  · rw [regs_stK]; exact el
  · rw [regs_stK]; exact nRW
  · rw [regs_stK]; exact aa64L
  · rw [regs_stK]; exact noA32L
  · rw [regs_stK]; exact noSpeL
  · rw [regs_stK]; exact mdeK
  · intro a ha j hj
    obtain ⟨h1, h2⟩ := readsBacked_stK k _ c hc _ a ha j hj
    simp only [isMMIO, Bool.or_eq_false_iff] at h2
    refine ⟨h1, ?_, ?_⟩
    · intro e; simp [e] at h2
    · intro e; simp [e] at h2

/-- `AccRegsOk` at the witness registers. -/
theorem accRegsOk_stK (k : Bool) : AccRegsOk (stK k).regs := by
  rw [regs_stK]
  exact ⟨nsK, by unfold Mem.tmeFlag; decide +kernel⟩

/-- **The LDP read domain at `stK k`**: a 16-byte tag-checked read of VA `i` (8-aligned, inside
the card range) is in scope, one quantity or two halves. -/
theorem pairAligned_stK (k : Bool) (i : Nat) (h8 : i % 8 = 0) (hi : i + 16 ≤ 0x180) (tag : Bool)
    (hva₂ : Sail.BitVec.addInt (BitVec.ofNat 64 i) ((16 / 2 : Nat) : Int) =
      BitVec.ofNat 64 (i + 8)) :
    PairAlignedInScopeAtP (BitVec.ofNat 64 i) 16 tag (stK k) := by
  obtain ⟨cc, hcc, -⟩ := loadFacts k
  have hc : ∀ j, j < 0x180 → cfgAt (stK k) (BitVec.ofNat 64 j) = some cc := fun j hj => by
    rw [cfgAt_stK, LtbWitness.cfgAt_low j hj, hcc]
  have hiN : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨by simp only [IsaWitness.Std.Mem.Store.isAligned, hiN, beq_iff_eq]; omega,
    fun D r hr => ⟨fun _ => ?_, fun _ => ?_⟩⟩
  · refine ⟨cc, inScope_load_stK k i (by omega) tag D r hr cc (hc i (by omega)),
      fun alt halt pa a g p hok => ?_⟩
    rw [accessOf_load] at halt
    obtain ⟨⟨a', g', p', ho⟩, hu⟩ := readAlt_stK k i (by omega) cc (hc i (by omega)) alt halt
    rw [ho] at hok; cases hok
    rw [hu]
    refine ⟨fun j hj => (codePage_stK k _ (by omega) (by omega)).1, by omega,
      fun j hj => (codePage_stK k _ (by omega) (by omega)).2⟩
  · refine ⟨cc, cc, inScope_load_stK k i (by omega) tag D r hr cc (hc i (by omega)),
      fun alt halt pa a g p hok => ?_, fun alt₁ halt₁ => ?_⟩
    · rw [accessOf_load] at halt
      obtain ⟨⟨a', g', p', ho⟩, hu⟩ := readAlt_stK k i (by omega) cc (hc i (by omega)) alt halt
      rw [ho] at hok; cases hok
      rw [hu]
      refine ⟨fun j hj => (codePage_stK k _ (by omega) (by omega)).1, by omega,
        fun j hj => (codePage_stK k _ (by omega) (by omega)).2⟩
    · rw [accessOf_load] at halt₁
      obtain ⟨-, hu₁⟩ := readAlt_stK k i (by omega) cc (hc i (by omega)) alt₁ halt₁
      have e : ({ stK k with mem := applyUpdate cc.ee (stK k).mem alt₁.update } : State) =
          stK k := by rw [hu₁]; exact applyUpdate_none_state _ _
      intro va₂ s'
      have hs' : s' = stK k := e
      have hv : va₂ = BitVec.ofNat 64 (i + 8) := hva₂
      rw [hs', hv]
      refine ⟨inScope_load_stK k (i + 8) (by omega) tag D r hr cc (hc (i + 8) (by omega)),
        fun alt halt pa a g p hok => ?_⟩
      rw [accessOf_load] at halt
      obtain ⟨⟨a', g', p', ho⟩, hu⟩ :=
        readAlt_stK k (i + 8) (by omega) cc (hc (i + 8) (by omega)) alt halt
      rw [ho] at hok; cases hok
      rw [hu]
      refine ⟨fun j hj => (codePage_stK k _ (by omega) (by omega)).1, by omega,
        fun j hj => (codePage_stK k _ (by omega) (by omega)).2⟩

/-- The walk reads at `stK k` are the table pages. -/
theorem tablesPublicK (k : Bool) (pubMem : Nat → Prop) (hp : ∀ pa, pa < 0x4000 → pubMem pa) :
    TablesPublic pubMem (stK k) := by
  intro va c acc hc a ha i hi
  rw [cfgAt_stK] at hc
  rw [translate_stK k va c hc] at ha
  obtain ⟨l, hl, _, bound, _⟩ := chain_reads (LtbWitness.layout va c hc) _ _ a ha
  unfold CertiFFI.Card.Tests.State.W11.tbM at bound
  exact hp _ (by omega)

private def isT16 : __InstrEnc → Bool
  | .__T16 => true
  | _ => false

private theorem t16L : isT16 regsK.__ThisInstrEnc = false := by decide +kernel

/-- `LoadReady` at `stK k`. -/
theorem loadReady_stK (k : Bool) (pubMem : Nat → Prop) (hp : ∀ pa, pa < 0x4000 → pubMem pa) :
    LoadReady pubMem (stK k) := by
  obtain ⟨-, -, -, -, -, -, -, reg, al⟩ := loadFacts k
  have hstep := (CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.retDecodeNoErr_nonvacuous k).2.1
  refine ⟨tablesPublicK k pubMem hp, reg, by rw [regs_stK]; exact mdeK,
    by rw [regs_stK]; exact hdeK, by rw [regs_stK]; exact tlbK, by rw [regs_stK]; exact rmeK,
    ⟨by rw [regs_stK]; exact lse2K, by rw [regs_stK]; decide +kernel, al⟩,
    ⟨⟨hstep, ?_⟩, ?_, by rw [regs_stK]; exact noTme, by rw [regs_stK]; decide +kernel,
      by rw [regs_stK]; intro h; have t := t16L; rw [h] at t; cases t⟩⟩
  · rw [regs_stK]; unfold NonSecureCycle; decide +kernel
  · rw [regs_stK]; exact (chip k).intCfg.1

/-- **`LdpScope` at the card's entry** (D2049 for `LdpScope`), at each of the four LDP VAs. -/
theorem ldpScope_stK (k : Bool) (pubMem : Nat → Prop) (hp : ∀ pa, pa < 0x4000 → pubMem pa)
    (va : BitVec 64) (hva : va = 0x08#64 ∨ va = 0x18#64 ∨ va = 0x48#64 ∨ va = 0x58#64) :
    LdpScope pubMem va (stK k) := by
  refine ⟨loadReady_stK k pubMem hp, accRegsOk_stK k, ?_⟩
  rcases hva with rfl | rfl | rfl | rfl
  · exact pairAligned_stK k 0x08 rfl (by omega) true (by decide +kernel)
  · exact pairAligned_stK k 0x18 rfl (by omega) true (by decide +kernel)
  · exact pairAligned_stK k 0x48 rfl (by omega) true (by decide +kernel)
  · exact pairAligned_stK k 0x58 rfl (by omega) true (by decide +kernel)

/-- `ldpScope_stK` at CT0's public memory (everything off the secret limbs, `secK`). -/
theorem ldpScope_stK_ct0 (k : Bool) (va : BitVec 64)
    (hva : va = 0x08#64 ∨ va = 0x18#64 ∨ va = 0x48#64 ∨ va = 0x58#64) :
    LdpScope (fun p => ¬ secK p) va (stK k) :=
  ldpScope_stK k _ (fun pa h => by unfold secK; omega) va hva

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
end
