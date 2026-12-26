/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3Pac.Body
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.C2
public import CertiFFI.Card.Bridge.Release.Instruction.Translation.TreeDisjoint
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
public import IsaWitness.Base.Tools.InputDecide
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.Release.Export.SveV1.Step
public import IsaWitness.Release.Export.WalkCongr
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3Pac.Prefix
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.Leak.Walk.Regime
public import CertiFFI.Card.Walk.OpStepNop
public import IsaWitness.Release.Export.UserSveReached
public import IsaWitness.ModelIface.Step.Export.UserPacFail
public import OSWitness.Standard.V1CallLinuxDefs
public import IsaWitness.ModelIface.Arch.Export.S3PacWpDet
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3Pac.StripWindow
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Forms.Internal.PacAddressQueries
public import CertiFFI.Card.Walk.Pac.Signed

/-! Where the signature bits lie, as a function of the control registers alone. -/
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ## Which layout a user state has, and that it stays the same -/
namespace CertiFFI.Card.Walk.Pac
set_option autoImplicit false
set_option linter.unusedSectionVars false
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.ModelIface.Step.S3Pac
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.ModelIface.Arch.S3PacWpDet IsaWitness.Std.Regime
open CertiFFI.Card.Rules.Release.Export
variable [IsaWitness.ModelIface.Step.StepFacts] [hWpDet : IsaWitness.ModelIface.Arch.S3PacWpDet.Facts]

/-! ### Runs that return and keep the registers -/
/-- `m` returns from `s` with a value in `P` and keeps the registers. -/
def RetP {α : Type} (m : SailM α) (s : State) (P : α → Prop) : Prop :=
  ∃ v t, m s = .ok v t ∧ t.regs = s.regs ∧ P v

theorem retP_bind {α β : Type} {m : SailM α} {f : α → SailM β} {s : State} {P : α → Prop} {Q : β → Prop}
    (h : RetP m s P) (k : ∀ v t, P v → t.regs = s.regs → RetP (f v) t Q) : RetP (m >>= f) s Q := by
  obtain ⟨v, t, hr, ht, hp⟩ := h
  obtain ⟨w, u, hr', hu, hq⟩ := k v t hp ht
  exact ⟨w, u, by simp only [bind, EStateM.bind, hr]; exact hr', hu.trans ht, hq⟩
theorem retP_bindT {α β : Type} {m : SailM α} {f : α → SailM β} {s : State} {Q : β → Prop}
    (h : RetP m s (fun _ => True)) (k : ∀ v t, t.regs = s.regs → RetP (f v) t Q) : RetP (m >>= f) s Q :=
  retP_bind h fun v t _ ht => k v t ht
theorem retP_pure {α : Type} (v : α) (s : State) {P : α → Prop} (h : P v) : RetP (pure v : SailM α) s P := ⟨v, s, rfl, rfl, h⟩
theorem retP_pstate (s : State) : RetP (readReg Register.PSTATE) s (fun p => p = s.regs.PSTATE) := ⟨_, s, rfl, rfl, rfl⟩

theorem security0_nonSecure {r : Regs} (h : NonSecureCycle r) : IsaWitness.Std.Mem.security0 r = .SS_NonSecure := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold IsaWitness.Std.Mem.security0
  simp [h1, h2]
  exact h3

/-- Is the top byte ignored for instruction addresses of user code? A function of the control registers. -/
noncomputable def ignored (r : Regs) : Bool :=
  let v : BitVec 1 × BitVec 1 :=
    if LdstKit.regime0 r == EL1 then
      (_get_TCR_EL1_Type_TBI0 (Register.TCR_EL1.get r), _get_TCR_EL1_Type_TBID0 (Register.TCR_EL1.get r))
    else if featureAt r .FEAT_VHE && IsaWitness.Std.Leak.WalkRegime.host0R r then
      (_get_TCR_EL2_Type_TBI0 (Register.TCR_EL2.get r), _get_TCR_EL2_Type_TBID0 (Register.TCR_EL2.get r))
    else (_get_TCR_EL2_Type_TBI (Register.TCR_EL2.get r), _get_TCR_EL2_Type_TBID (Register.TCR_EL2.get r))
  v.1 == 1#1 && v.2 == 0#1

/-- What the user must have for the signing instructions: an ordinary user state, and the published algorithm. -/
structure Signs (t : State) (c : Translate.Cfg) : Prop where
  el0 : t.regs.PSTATE.EL = EL0
  no32 : noAArch32Above t.regs
  aa64 : featureAt t.regs .FEAT_AA64EL0 = true
  enc : SecurityEncodingValid t.regs
  ns : NonSecureCycle t.regs
  cfg : cfgAt t 0#64 = some c
  pauth : featureAt t.regs .FEAT_PAuth = true
  imp : featureAt t.regs .FEAT_PACIMP = false
  q3 : featureAt t.regs .FEAT_PACQARMA3 = true

theorem same_rmt {s t : State} (h : (t.regs, t.mem, t.tags) = (s.regs, s.mem, s.tags)) : SameS s t :=
  ⟨congrArg (fun p => p.1) h, congrArg (fun p => p.2.1) h, congrArg (fun p => p.2.2) h⟩

theorem regime_fst (s : State) (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    (s1Regime0 s).1 = LdstKit.regime0 s.regs := by
  have a := SveV1Closed.modelFacts_ForArch.Model_Regime.s1Regime0_run s
  have b := SveV1Closed.modelFacts_ForArch.Kit_LoadStore_Align.s1Regime0_run' s h32 h64
  have := a.symm.trans b
  injection this

theorem tbi_value (a : BitVec 64) (s : State) (h55 : a.getLsbD 55 = false) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) (hp : featureAt s.regs .FEAT_PAuth = true) :
    (effTbi0 a true s).1 = BitVec.ofBool (ignored s.regs) := by
  have b : bit55 a = false := by
    have := half_bit a 55 (by omega) h55
    unfold bit55; rw [this]; rfl
  have r : (tbiPre s).1 = LdstKit.regime0 s.regs := regime_fst _ h32 h64
  have hreg : LdstKit.regime0 s.regs = EL1 ∨ LdstKit.regime0 s.regs = EL2 := by
    unfold LdstKit.regime0; split <;> simp
  have hr : (elUsing (tbiPre s).1 (tbiPre s).2).2.regs = s.regs := by rw [SveV1Closed.modelFacts_ForArch.Model_Regime.elUsing_regs]; simp [tbiPre, SveV1Closed.modelFacts_ForArch.Model_Regime.s1Regime0_regs, _root_.IsaWitness.Std.Regime.bump_regs]
  have hh := IsaWitness.Std.Leak.WalkRegime.host0_fst (elUsing (tbiPre s).1 (tbiPre s).2).2
  rw [hr] at hh
  have fin : ∀ x y : BitVec 1, (if (x == 1#1 && y == 0#1) = true then (1#1 : BitVec 1) else 0#1) = BitVec.ofBool (x == 1#1 && y == 0#1) := by
    decide
  unfold effTbi0 tbiPair ignored
  simp only [b, hp, r] at hh ⊢
  rcases hreg with e | e <;> rw [e] at hh ⊢
  · simp only [show (EL1 == EL1) = true by decide, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.false_or, Bool.or_false]
    exact fin _ _
  · simp only [show (EL2 == EL1) = false by decide, show (EL2 == EL2) = true by decide, ↓reduceIte, Bool.false_eq_true,
      Bool.not_true, Bool.false_or, Bool.or_false]
    cases hv : featureAt s.regs .FEAT_VHE
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]; exact fin _ _
    · simp only [↓reduceIte, Bool.true_and, hh]
      cases IsaWitness.Std.Leak.WalkRegime.host0R s.regs
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact fin _ _
      · simp only [↓reduceIte]; exact fin _ _

/-- The lowest signature bit is `64 - TxSZ` of the translation setup. (The proof of the library's
`bottomPACBit_window`, with the value kept.) -/
theorem bottom_value (s0 s : State) (hs : s.regs = s0.regs) (el0 : s0.regs.PSTATE.EL = EL0) (no32 : noAArch32Above s0.regs)
    (enc : SecurityEncodingValid s0.regs) (ns : NonSecureCycle s0.regs) {c : Translate.Cfg} (hc : cfgAt s0 0#64 = some c) :
    RetP (CalculateBottomPACBit 0#1) s (fun b => b = 64 - (c.txsz : Int) ∧ 12 ≤ c.txsz ∧ c.txsz ≤ 48) := by
  obtain ⟨wp0, hf⟩ := _root_.IsaWitness.Std.Translate.Proof.cfgAt_facts hc
  have hReg : EvalTo (TranslationRegime EL0) s0 c.regime := SveV1Closed.arch_ArchFacts_Translate_WpDet.EvalTo_ofDetH (hWpDet.regime0_det s0) hf.regime rfl
  have hWp := hWpDet.wp_det hf (s0 := s0) rfl
  obtain ⟨mn, mx, hmn, hmx, hlo, hhi⟩ := hf.txsz
  have hz := hf.zero
  simp only [Bool.and_eq_true, beq_iff_eq] at hz
  obtain ⟨⟨⟨⟨⟨⟨hd128, hds⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hz
  rw [hd128] at hmn
  unfold runVal at hmn hmx
  rw [minTx_run] at hmn
  rw [maxTx_run] at hmx
  simp only [Option.some.injEq] at hmn hmx
  subst hmn hmx
  unfold CalculateBottomPACBit
  refine retP_bind (retP_pstate s) fun p t hp ht => ?_
  subst hp
  have ht0 : t.regs = s0.regs := ht.trans hs
  rw [hs, el0]
  obtain ⟨u, hu, hFu⟩ := hReg t ht0
  refine retP_bind (P := fun r => r = c.regime) ⟨c.regime, u, hu, hFu.1, rfl⟩ fun r u' hr hu' => ?_
  subst hr
  have hu's : u'.regs = s0.regs := hu'.trans ht0
  have hsec : CurrentSecurityState () u' =
      .ok (IsaWitness.Std.Mem.security0 u'.regs) (skipState (IsaWitness.Std.Mem.security0Sites u'.regs) u') := by
    unfold CurrentSecurityState
    exact SveV1Closed.modelFacts_ForArch.Kit_Memory_Internal_AccDescEL0.securityStateAtEL_run' _ (hu's ▸ el0) u' (hu's ▸ no32) (hu's ▸ enc)
  rw [hu's, security0_nonSecure ns] at hsec
  refine retP_bind (P := fun x => x = SecurityState.SS_NonSecure) ⟨_, _, hsec, _root_.IsaWitness.Std.skipState_regs _ _, rfl⟩ fun ss v hss hv => ?_
  subst hss
  have hvs : v.regs = s0.regs := hv.trans hu's
  obtain ⟨w, t', hw, hFw, hproj⟩ := hWp v hvs
  refine retP_bind (P := fun w => _root_.IsaWitness.ModelIface.Arch.S3PacWpDet.wpProj w = _root_.IsaWitness.ModelIface.Arch.S3PacWpDet.wpProj wp0) ⟨w, t', by rw [show Sail.BitVec.replicateBits (0#1) 64 = 0#64 by decide]; exact hw, hFw.1, hproj⟩ fun w' t'' hp' ht'' => ?_
  simp only [Prod.mk.injEq] at hp'
  obtain ⟨htgx, htx, -, -, -, -, -, -, -, -, -, -, hd, hds', -, -, -, -, -⟩ := hp'
  have hts : t''.regs = s0.regs := ht''.trans hvs
  have hEff : AArch64_PACEffectiveTxSZ c.regime w' t'' = .ok w'.txsz t'' := by
    refine pacEffectiveTxSZ_window c.regime w' t'' (hd.trans hd128) ?_ ?_
    · rw [hts, htgx, hds', htx]; exact hlo
    · rw [hts, htgx, htx]; exact hhi
  refine retP_bind (P := fun x => x = w'.txsz) ⟨_, _, hEff, rfl, rfl⟩ fun x t3 hx _ => ?_
  subst hx
  refine retP_pure _ _ ?_
  have a := minTx_ge s0.regs wp0.tgx wp0.ds
  have b := maxTx_le s0.regs wp0.tgx
  rw [hf.txszEq, htx]
  refine ⟨rfl, ?_, ?_⟩ <;> omega

theorem skip_mem (ks : List Nat) (s : State) : (skipState ks s).mem = s.mem := by
  induction ks generalizing s with | nil => rfl | cons k ks ih => exact ih (bumpState k s)
theorem skip_tags (ks : List Nat) (s : State) : (skipState ks s).tags = s.tags := by
  induction ks generalizing s with | nil => rfl | cons k ks ih => exact ih (bumpState k s)

/-- **Every such user state has a layout**, given by the control registers. -/
theorem layout {t : State} {c : Translate.Cfg} (S : Signs t c) : Layout t (64 - c.txsz) (ignored t.regs) := by
  obtain ⟨b, -, -, -, -, b1, b2⟩ := bottom_value t t rfl S.el0 S.no32 S.enc S.ns S.cfg
  refine ⟨by omega, by omega, S.el0, S.imp, S.q3, ?_, ?_, ?_, ?_, ?_⟩
  · intro a s h55 h
    have r := SveV1Closed.modelFacts_ForArch.Model_Regime.effTbi0_run a true s (SveV1Closed.modelFacts_ForArch.Model_Regime.effTbiOk_of s (by rw [h.1]; exact S.no32))
    rw [tbi_value a s h55 (by rw [h.1]; exact S.no32) (by rw [h.1]; exact S.aa64) (by rw [h.1]; exact S.pauth), h.1] at r
    exact ⟨_, r, same_trans h (same_rmt (effTbi_rmt _ _ _ _ _ _ r))⟩
  · intro a s h
    obtain ⟨u, r, -⟩ := effectiveMTX_instr_el0 a s (by rw [h.1]; exact S.no32)
    exact ⟨u, r, same_trans h (same_rmt (effMtx_rmt _ _ _ _ _ _ r))⟩
  · intro s h
    have q : RetP (PtrHasUpperAndLowerAddRanges ()) s (fun _ => True) := by
      unfold PtrHasUpperAndLowerAddRanges
      refine retP_bind (retP_pstate s) fun p s1 hp h1 => ?_
      subst hp
      rw [h.1, S.el0]
      obtain ⟨_, hf⟩ := _root_.IsaWitness.Std.Translate.Proof.cfgAt_facts S.cfg
      have hReg : EvalTo (TranslationRegime EL0) t c.regime := SveV1Closed.arch_ArchFacts_Translate_WpDet.EvalTo_ofDetH (hWpDet.regime0_det t) hf.regime rfl
      obtain ⟨u, hu, hFu⟩ := hReg s1 (h1.trans h.1)
      exact retP_bindT ⟨c.regime, u, hu, hFu.1, trivial⟩ fun _ _ _ => retP_pure _ _ trivial
    obtain ⟨v, u, r, -, -⟩ := q
    exact ⟨v, u, r, same_trans h (same_rmt (ptrRanges_rmt _ _ _ _ r))⟩
  · intro s h
    have r : S1TranslationRegime__1 () s = .ok (LdstKit.regime0 s.regs) (skipState (LdstKit.regime0Sites s.regs) s) := by
      unfold S1TranslationRegime__1
      refine run_bind (show readReg Register.PSTATE s = .ok s.regs.PSTATE s from rfl) ?_
      rw [h.1, S.el0, ← h.1]
      exact SveV1Closed.modelFacts_ForArch.Kit_LoadStore_Align.s1Regime0_run' s (by rw [h.1]; exact S.no32) (by rw [h.1]; exact S.aa64)
    rw [h.1] at r
    refine ⟨_, r, ?_, ?_, ?_⟩
    · rw [_root_.IsaWitness.Std.skipState_regs, h.1]
    · rw [← h.2.1]; exact skip_mem _ _
    · exact (skip_tags _ _).trans h.2.2
  · intro s h
    obtain ⟨b, u, r, -, e, -, -⟩ := bottom_value t s h.1 S.el0 S.no32 S.enc S.ns S.cfg
    have : b = ((64 - c.txsz : Nat) : Int) := by omega
    subst this
    exact ⟨u, r, same_trans h (same_rmt (bottomPAC_rmt _ _ _ _ r))⟩

/-! ## The pair at the level of the two calls PACIASP and AUTIASP make -/

/-- Signing at one user state, checking at a later one with the same control registers and key: the old address. -/
theorem sign_then_check {t t' : State} {c : Translate.Cfg} (S : Signs t c) (S' : Signs t' c) (p y : BitVec 64) (K : BitVec 128)
    (same : ignored t'.regs = ignored t.regs) (num : BitVec 1) (user : ∀ i, 64 - c.txsz ≤ i → p.getLsbD i = false) :
    ∃ x, Ends t (AddPAC p y K false) t x ∧ Ends t' (Auth x y K false num false) t' p :=
  ⟨signed (64 - c.txsz) (ignored t.regs) p y K, add_signed (layout S) p y K user,
    auth_signed (same ▸ layout S') p y K num user⟩
end CertiFFI.Card.Walk.Pac
end
