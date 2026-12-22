/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.Internal.PropsWalk
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleFetchPair
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.FetchPairHDE
public import IsaWitness.Release.Export.SveV1.Step

/-! Paired instruction fetch with agreement on walk-relevant debug state. -/

public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Leak
open IsaWitness.Std.Regime IsaWitness.Std.UserView IsaWitness.ModelIface.Step.TwoRun
open ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 8192

/-! ## Closed (0 `[StepFacts]`) `WalkRegsEqHDE` & `Debug.Off` helpers -/

/-- Closed `cfgAt` congruence over `WalkRegsEqHDE` (0 `[StepFacts]`). -/
theorem cfgAt_eq_of_walkRegsEqHDE_closed {s₁ s₂ : State}
    (hw : WalkCongr.WalkRegsEqHDE s₁.regs s₂.regs) (va : BitVec 64) :
    cfgAt s₁ va = cfgAt s₂ va := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  exact cfgAt_eq_of_walkRegsEqHDE hw va

/-- Closed `EDSCR.HDE = 0#1` from `Debug.Off` (0 `[StepFacts]`). -/
theorem edscr_hde_zero_of_debugOff_closed {s : State} (h : IsaWitness.Std.Debug.Off s) :
    _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1 := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  exact WalkCongr.edscr_hde_zero_of_debugOff h

/-- Closed `EDSCR.HDE` equality from `Debug.Off` on both runs (0 `[StepFacts]`). -/
theorem edscr_hde_eq_of_debugOff_closed {s s' : State}
    (h1 : IsaWitness.Std.Debug.Off s) (h2 : IsaWitness.Std.Debug.Off s') :
    _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) =
      _get_EDSCR_Type_HDE (Register._EDSCR.get s'.regs) := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  exact WalkCongr.edscr_hde_eq_of_debugOff h1 h2

/-- Closed `edscrNonHalted = true` from `Debug.Off` (0 `[StepFacts]`). -/
theorem edscr_nonHalted_of_debugOff_closed {s : State} (h : IsaWitness.Std.Debug.Off s) :
    WalkCongr.edscrNonHalted (Register._EDSCR.get s.regs) = true := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  exact WalkCongr.edscr_nonHalted_of_debugOff h

/-- Closed `edscrNonHalted` equality from `Debug.Off` on both runs (0 `[StepFacts]`). -/
theorem edscr_nonHalted_eq_of_debugOff_closed {s s' : State}
    (h1 : IsaWitness.Std.Debug.Off s) (h2 : IsaWitness.Std.Debug.Off s') :
    WalkCongr.edscrNonHalted (Register._EDSCR.get s.regs) =
      WalkCongr.edscrNonHalted (Register._EDSCR.get s'.regs) := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  exact WalkCongr.edscr_nonHalted_eq_of_debugOff h1 h2

/-! ## O11-HDE: `WalkRegsEqHDE` fetch pairing -/

/-- O11-HDE non-vacuous per-step fetch pairing on `SLow S s₁ s₂ ∧ WalkRegsEqHDE s₁.regs s₂.regs`:
weakens `sFetchPairAt_walkPair` so `_EDSCR` need only agree on `EDSCR.HDE` (bit 14) and
`edscrNonHalted` (bits [5:0] ∈ {1, 2}), leaving `EDSCR.PipeAdv` (bit 25) and bits 30:29 free.
Preserves both `SLow S t₁ t₂` and `WalkRegsEqHDE t₁.regs t₂.regs` across `__FetchInstr`. -/
theorem sFetchPairAt_walkPairHDE {S : SLab}
    (hpcPub : Loc.field ._PC ∈ S.lab.pub)
    (hfetch : ∀ s, S.sinv s → FetchReady S.lab.pubMem s)
    (hinvF : ∀ r gp, S.lab.inv r → S.lab.inv (fetchInstrRegs r gp))
    (hsinvF : ∀ s t (c : Cfg) pa upd, S.sinv s →
      cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c →
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd) →
      t.regs = fetchInstrRegs s.regs
        (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)) →
      t.mem = applyUpdate c.ee s.mem upd → t.choiceState = s.choiceState → S.sinv t)
    {s₁ s₂ : State} (hs : SLow S s₁ s₂)
    (hwregs : WalkCongr.WalkRegsEqHDE s₁.regs s₂.regs) :
    ∃ (w : BitVec 32) (t₁ t₂ : State) (es₁ es₂ : List Event),
      (__FetchInstr s₁.regs._PC : SailM (__InstrEnc × BitVec 32)) s₁ = .ok (.__A64, w) t₁ ∧
      (__FetchInstr s₂.regs._PC : SailM (__InstrEnc × BitVec 32)) s₂ = .ok (.__A64, w) t₂ ∧
      t₁.events.toList = s₁.events.toList ++ es₁ ∧
      t₂.events.toList = s₂.events.toList ++ es₂ ∧
      es₁.map eraseValue = es₂.map eraseValue ∧
      SLow S t₁ t₂ ∧ WalkCongr.WalkRegsEqHDE t₁.regs t₂.regs := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have hpcEq : s₁.regs._PC = s₂.regs._PC := by
    have h := congrArg Regs._PC (hs.1.regs (Loc.field ._PC) hpcPub)
    simpa [Loc.copy] using h
  have hf₁ := hfetch s₁ hs.2.1
  have hf₂ := hfetch s₂ hs.2.2
  obtain ⟨acc₁, c₁, pa₁, upd₁, hacc₁, hifetch₁, hreg₁, hI₁, hok₁, hcode₁⟩ := hf₁.inScope
  obtain ⟨acc₂, c₂, _, _, hacc₂, _, _, hI₂, _, _⟩ := hf₂.inScope
  have hcfgEq : c₁ = c₂ := by
    have hwN := WalkCongr.walkRegsEqHDE_fetchInstrRegs hwregs none
    have hce := cfgAt_eq_of_walkRegsEqHDE
      (s₁ := { s₁ with regs := fetchInstrRegs s₁.regs none })
      (s₂ := { s₂ with regs := fetchInstrRegs s₂.regs none }) hwN s₁.regs._PC
    have h1 := hI₁.cfg
    have h2 : cfgAt { s₂ with regs := fetchInstrRegs s₂.regs none } s₁.regs._PC = some c₂ := by
      rw [hpcEq]; exact hI₂.cfg
    rw [h1, h2] at hce
    exact Option.some.inj hce
  subst hcfgEq
  have hI₂' : InScope { s₂ with regs := fetchInstrRegs s₂.regs none } s₁.regs._PC acc₂ c₁ := by
    rw [hpcEq]; exact hI₂
  have htab : ∀ a ∈ (translate c₁ (memOf s₁) fetchAccess s₁.regs._PC).reads,
      ∀ i < 8, S.lab.pubMem (a + i) :=
    hf₁.tables s₁.regs._PC c₁ fetchAccess hI₁.cfg
  obtain ⟨w, t₁, t₂, es₁, es₂, hfi₁, hfi₂, hev₁, hev₂, hevEq, htregs₁, htregs₂,
      htcs₁, htcs₂, htocc, htmem₁, htmem₂⟩ :=
    fetchInstr_pair_weakHDE hpcEq hf₁.aligned hf₁.a64 hf₂.a64 hf₁.legal hf₂.legal hf₁.el0 hf₂.el0
      hf₁.no32 hf₂.no32 hf₁.secValid hf₂.secValid hf₁.nonSecure hf₂.nonSecure
      hf₁.ssOff hf₂.ssOff hacc₁ hacc₂ hreg₁ hf₁.mdeOff hf₁.hdeOff hf₁.tlbOff hf₁.rmeOff
      hwregs hs.1.choice hs.1.occ hs.1.mem htab hifetch₁ hI₁ hI₂' hf₁.lse2On hf₂.lse2On
      hok₁ hcode₁
  have htrEq : translate c₁ (memOf s₂) fetchAccess s₂.regs._PC =
      translate c₁ (memOf s₁) fetchAccess s₁.regs._PC := by
    rw [← hpcEq]
    refine IsaWitness.Std.Translate.readSetLocal c₁ fetchAccess s₁.regs._PC (memOf s₁) (memOf s₂)
      fun a ha i hi => ?_
    simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    rw [hs.1.mem (a + i) (htab a ha i hi)]
  let gp := fetchInstrGp (translate c₁ (memOf s₁) fetchAccess s₁.regs._PC)
  refine ⟨w, t₁, t₂, es₁, es₂, hfi₁, hfi₂, hev₁, hev₂, hevEq, ?_, ?_⟩
  · refine ⟨⟨?_, htcs₁.trans (hs.1.choice.trans htcs₂.symm), htocc, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [htregs₁, htregs₂]; exact agree_fetchInstrRegs hs.1.regs gp
    · intro a ha
      rw [htmem₁, htmem₂]
      exact applyUpdate_get?_agree hs.1.mem upd₁ a ha
    · rw [htregs₁]; exact hinvF s₁.regs gp hs.1.inv
    · rw [htregs₂]; exact hinvF s₂.regs gp hs.1.inv'
    · exact hsinvF s₁ t₁ c₁ pa₁ upd₁ hs.2.1 hI₁.cfg hok₁ htregs₁ htmem₁ htcs₁
    · exact hsinvF s₂ t₂ c₁ pa₁ upd₁ hs.2.2 hI₂.cfg (htrEq ▸ hok₁) (htrEq ▸ htregs₂) htmem₂ htcs₂
  · rw [htregs₁, htregs₂]
    exact WalkCongr.walkRegsEqHDE_fetchInstrRegs hwregs gp

/-- O11-HDE `SFetchPairAt` discharge using `WalkRegsEqHDE` instead of `WalkRegsEq`. -/
theorem sFetchPairAt_discharged_ok_weakHDE {S : SLab}
    (hpcPub : Loc.field ._PC ∈ S.lab.pub)
    (hwregs : ∀ s₁ s₂, SLow S s₁ s₂ → WalkCongr.WalkRegsEqHDE s₁.regs s₂.regs)
    (hfetch : ∀ s, S.sinv s → FetchReady S.lab.pubMem s)
    (hinvF : ∀ r gp, S.lab.inv r → S.lab.inv (fetchInstrRegs r gp))
    (hsinvF : ∀ s t (c : Cfg) pa upd, S.sinv s →
      cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c →
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd) →
      t.regs = fetchInstrRegs s.regs
        (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)) →
      t.mem = applyUpdate c.ee s.mem upd → t.choiceState = s.choiceState → S.sinv t) :
    SFetchPairAt eraseValue S S S (fun _ => True) := by
  intro s₁ s₂ hs
  obtain ⟨w, t₁, t₂, es₁, es₂, hfi₁, hfi₂, hev₁, hev₂, hevEq, hslow, _⟩ :=
    sFetchPairAt_walkPairHDE hpcPub hfetch hinvF hsinvF hs (hwregs s₁ s₂ hs)
  unfold SPairAt
  rw [hfi₁, hfi₂]
  exact ⟨⟨rfl, trivial⟩, ⟨es₁, es₂, hev₁, hev₂, hevEq⟩, hslow⟩

/-- Convenience specialization of `sFetchPairAt_discharged_ok_weakHDE` for `cyclePubE`. -/
theorem sFetchPairAt_cyclePubE_ok_weakHDE {S : SLab} (hS : S.lab.pub = cyclePubE)
    (hwregs : ∀ s₁ s₂, SLow S s₁ s₂ → WalkCongr.WalkRegsEqHDE s₁.regs s₂.regs)
    (hfetch : ∀ s, S.sinv s → FetchReady S.lab.pubMem s)
    (hinvF : ∀ r gp, S.lab.inv r → S.lab.inv (fetchInstrRegs r gp))
    (hsinvF : ∀ s t (c : Cfg) pa upd, S.sinv s →
      cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c →
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd) →
      t.regs = fetchInstrRegs s.regs
        (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)) →
      t.mem = applyUpdate c.ee s.mem upd → t.choiceState = s.choiceState → S.sinv t) :
    SFetchPairAt eraseValue S S S (fun _ => True) :=
  sFetchPairAt_discharged_ok_weakHDE (hS ▸ cyclePubE_pc) hwregs hfetch hinvF hsinvF

end CertiFFI.Card.Rules.Release.TwoRun
