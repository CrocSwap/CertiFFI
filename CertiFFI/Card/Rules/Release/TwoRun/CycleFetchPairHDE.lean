/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunCycleFetchPairHDE
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.Internal.PropsWalk
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleFetchPair
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.FetchPairHDE
public import IsaWitness.Release.Export.SveV1.Step

/-! Paired instruction fetch with agreement on walk-relevant debug state. -/

open IsaWitness.Release.TwoRun (sFetchPairAt_walkPairHDE)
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

/-- Closed `edscrNonHalted = true` from `Debug.Off` (0 `[StepFacts]`). -/
theorem edscr_nonHalted_of_debugOff_closed {s : State} (h : IsaWitness.Std.Debug.Off s) :
    WalkCongr.edscrNonHalted (Register._EDSCR.get s.regs) = true := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  exact WalkCongr.edscr_nonHalted_of_debugOff h

/-! ## O11-HDE: `WalkRegsEqHDE` fetch pairing -/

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
