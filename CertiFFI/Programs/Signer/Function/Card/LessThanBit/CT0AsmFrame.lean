/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmCore
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WLdpClose
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Scope
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.ObsKeepFacts
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpFactsObs

/-! # `LessThanBit.CT0AsmFrame`: `ct0V_of_words`'s `hfrR`/`hfrF` at the card's decode labels

The decode label `ltbD k` across the cycle's bookkeeping prefix (`CT0T6.ObsKeep`), given
`WordCore (words k)` at the new state: `LtbCoreM` from `WordCore` (debug, user, features), the
view (`ViewKeep`: code image, limb PAs) and `BookFree` registers (`WalkBaseM`: every walk register
is `BookFree`); `ReadyCfg` by `ObsKeepFacts`; `x0`/`x1`, `PC`, `SEE` spelled out in `ObsKeep`;
the `LDP` words' read facts by `LdpFactsObs`, the RET word's BRBE by `featureAt_of_obsKeep`. -/

open IsaWitness.Release.Export.TwoRunRegAgree (agree_bank32 agree_bankOptIrq agree_bankVecBool32)
@[expose] public section
open Sail ArmFull IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun
open IsaWitness.Release.Export.TwoRunRegAgree
open CertiFFI.Programs.Signer.Function.Card.LessThanBit CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WAluX
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WLdpT CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmWords
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmCore
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmFrame
set_option autoImplicit false

open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6 (ObsKeep WordCore BookFree)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.ObsKeepFacts

theorem bf {l : Loc} (h : BookFree l = true) {s t : State} (hk : ObsKeep s t) :
    Agree [l] s.regs t.regs := fun l' hl => by
  rw [List.mem_singleton.mp hl]; exact hk.out l h

set_option maxRecDepth 100000 in
theorem walkLocs_bookFree : ∀ l ∈ CT0CenLocs.walkLocs, BookFree l = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- `WalkBaseM` across the bookkeeping prefix: every walk register is `BookFree`. -/
theorem walkBaseM_obs {r0 : Regs} {s t : State} (hk : ObsKeep s t) (hW : WalkBaseM r0 s) :
    WalkBaseM r0 t :=
  CT0Scope.walkBaseM_keep hW (fun l hl => hk.out l (walkLocs_bookFree l hl))
    (agree_bank32 (bf (by decide +kernel) hk) (List.mem_singleton_self _)).symm
    (agree_bankVecBool32 (bf (by decide +kernel) hk) (List.mem_singleton_self _)).symm
    (agree_bankVecBool32 (bf (by decide +kernel) hk) (List.mem_singleton_self _)).symm
    (agree_bankOptIrq (bf (by decide +kernel) hk) (List.mem_singleton_self _)).symm
    (agree_bankOptIrq (bf (by decide +kernel) hk) (List.mem_singleton_self _)).symm

variable {base pa pb : BitVec 64} {sec : Nat → Prop} {r0 : Regs}

theorem gpr_eq {s t : State} (hk : ObsKeep s t) : t.regs.gpr = s.regs.gpr :=
  Vector.ext fun i hi => hk.gpr ⟨i, hi⟩

/-- `LtbCoreM` across the bookkeeping prefix, `WordCore` at the new state. -/
theorem ltbCoreM_obs {w : BitVec 32} {s t : State} (hk : ObsKeep s t) (wc : WordCore w t)
    (h : LtbCoreM base pa pb sec r0 s) : LtbCoreM base pa pb sec r0 t := by
  have hv := CertiFFI.Card.Rules.Release.Export.CT0AluCard.ViewKeep.ofInt hk.view
  obtain ⟨hcode, hwb, hla, hlb, -, -, -, -, -, -, -, hprof, -, -⟩ := h
  exact ⟨fun j hj => hv.code _ _ _ _ _ (hcode j hj), walkBaseM_obs hk hwb,
    CT0WLdpClose.limbPAs_view hv hla, CT0WLdpClose.limbPAs_view hv hlb, wc.off, wc.user, wc.nmi,
    wc.quiet, wc.tme, wc.btt, wc.edesr,
    ⟨wc.btype, (featureAt_of_obsKeep hk _).trans hprof.2⟩, wc.icntr, wc.emu⟩

theorem ltbIX_obs {k : Nat} {w : BitVec 32} {s t : State} (hk : ObsKeep s t) (wc : WordCore w t)
    (h : ltbIX base pa pb sec r0 k s) : ltbIX base pa pb sec r0 k t := by
  refine ⟨⟨ltbCoreM_obs hk wc h.1.1, fun hk' => ?_⟩,
    implParams_of_obsKeep hk h.2.1, census_of_obsKeep hk h.2.2.1, wc.ns⟩
  rw [gpr_eq hk]; exact h.1.2 hk'

/-- `kindI k` across a frame keeping `ltbIX k`, the `LDP` read facts and `FEAT_BRBE`. -/
theorem kindI_map {k : Nat} {s t : State}
    (fX : ltbIX base pa pb sec r0 k s → ltbIX base pa pb sec r0 k t)
    (fL : ∀ x, LdpX sec x s → LdpX sec x t)
    (fB : featureAt t.regs .FEAT_BRBE = featureAt s.regs .FEAT_BRBE)
    (h : kindI base pa pb sec r0 k s) : kindI base pa pb sec r0 k t := by
  by_cases e0 : k = 0
  · subst e0; exact ⟨fX h.1, fL _ h.2⟩
  by_cases e1 : k = 1
  · subst e1; exact ⟨fX h.1, fL _ h.2⟩
  by_cases e12 : k = 12
  · subst e12; exact ⟨fX h.1, fL _ h.2⟩
  by_cases e15 : k = 15
  · subst e15; exact ⟨fX h.1, fL _ h.2⟩
  by_cases e34 : k = 34
  · subst e34; exact ⟨fX h.1, fB.trans h.2⟩
  rw [kindI, if_neg e0, if_neg e1, if_neg e12, if_neg e15, if_neg e34] at h ⊢
  exact fX h

/-- The decode label across the bookkeeping prefix. -/
theorem ltbD_obs {k : Nat} {s t : State} (hk : ObsKeep s t) (wc : WordCore (words k) t)
    (henc : t.regs.«__ThisInstrEnc» ≠ .__T16)
    (fL : ∀ x, LdpX sec x s → LdpX sec x t)
    (h : (ltbD base pa pb sec r0 k).sinv s) : (ltbD base pa pb sec r0 k).sinv t := by
  refine ⟨⟨kindI_map (ltbIX_obs hk wc) fL (featureAt_of_obsKeep hk _) h.1.1, ?_, ?_⟩,
    wc.sep, henc⟩
  · rw [hk.pc]; exact h.1.2.1
  · rw [hk.see]; exact h.1.2.2

theorem va_eq {s t : State} (hk : ObsKeep s t) (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields) :
    IsaWitness.Release.TwoRun.LdpReadOk.ldpVA x t.regs =
      IsaWitness.Release.TwoRun.LdpReadOk.ldpVA x s.regs := by
  simp only [IsaWitness.Release.TwoRun.LdpReadOk.ldpVA, IsaWitness.Forms.Impl.Forms.AddSubShift.rd64,
    gpr_eq hk]


/-- **`hfrR`** at the card's decode labels. -/
theorem ltbD_frR : ∀ k, k < 35 → ∀ s t, (ltbD base pa pb sec r0 k).sinv s → ObsKeep s t →
    t.mem = s.mem →
    (t.regs.«__ThisInstrEnc» = s.regs.«__ThisInstrEnc» ∨ t.regs.«__ThisInstrEnc» = .__A64) →
    WordCore (words k) t → (ltbD base pa pb sec r0 k).sinv t := by
  intro k _ s t h hk hm he wc
  have henc : t.regs.«__ThisInstrEnc» ≠ .__T16 := by
    rcases he with e | e
    · rw [e]; exact h.2.2
    · rw [e]; intro c; cases c
  exact ltbD_obs hk wc henc (fun x hx =>
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpFactsObs.ldpReadFacts_obsKeep hk hm he h.2.2 wc (va_eq hk x) hx) h

/-- **`hfrF`** at the card's decode labels. -/
theorem ltbD_frF : ∀ k, k < 35 → ∀ s t (c : Translate.Cfg) pa' upd,
    (ltbD base pa pb sec r0 k).sinv s → ObsKeep s t →
    Translate.cfgAt { s with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs s.regs none }
      s.regs._PC = some c →
    Translate.okResult (Translate.translate c (Translate.memOf s) UserView.fetchAccess
      s.regs._PC) = some (pa', upd) →
    t.regs = IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs s.regs
      (IsaWitness.ModelIface.Step.TwoRun.fetchInstrGp
        (Translate.translate c (Translate.memOf s) UserView.fetchAccess s.regs._PC)) →
    t.mem = Translate.applyUpdate c.ee s.mem upd → WordCore (words k) t →
    (ltbD base pa pb sec r0 k).sinv t := by
  intro k _ s t c pa' upd h hk hc hok htr htm wc
  have henc : t.regs.«__ThisInstrEnc» ≠ .__T16 := by
    rw [htr, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpFactsObs.fetchInstrRegs_enc]; exact h.2.2
  exact ltbD_obs hk wc henc (fun x hx =>
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpFactsObs.ldpReadFacts_fetchObs hk hc hok htr htm h.2.2 wc
      (va_eq hk x) hx) h

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmFrame
