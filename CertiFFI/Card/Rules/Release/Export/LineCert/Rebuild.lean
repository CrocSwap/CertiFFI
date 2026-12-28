/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.CodeFetchView
public import CertiFFI.Card.Rules.Release.Export.S3Rebuild
public import CertiFFI.Card.Rules.Release.Export.SvebCardKit
public import IsaWitness.Release.Export.SvebSiteFrameFacts
public import CertiFFI.Card.Rules.Release.Export.LineCert.Defs
public import CertiFFI.Card.Rules.Release.Export.S3RebuildMem
public import CertiFFI.Card.Rules.Release.Export.S3RebuildStart
public import CertiFFI.Card.Rules.Release.Export.SvebBtypeEnd
public import IsaWitness.Release.Export.SvebCanon
public import CertiFFI.Card.Rules.Release.Export.SvebNextCfg
public import IsaWitness.Release.Export.SvebLeafFlags
public import IsaWitness.Release.Export.SvebCycleTaken
public import CertiFFI.Card.Rules.Release.Export.SvebEnvRebuild
public import CertiFFI.Card.Rules.Release.Export.SvebViewKeep
public import IsaWitness.Release.Export.SvebSiteMemFacts
/-!
# `Release.Export.LineCert.Rebuild`: `Ready k` → `Ready (k+1)` across one user cycle, any line

the example’s `Rebuild.start_of_ready` / `ready_of_start` / `rebuild_of_next`, with the card's
`words`, length `35`, `Site` and `Inv` as parameters (`words`, `n`, `Site`, `Regs`). Per index the
caller supplies: the word's rebuild obligation (`hav`, over `rebuildAvoid ++ btLocs`), a non-ERET
word (`hw`), the next word's facts (`hN`) and the next site from the rebuilt `Start` with
`BTYPE = 0` (`hS`). `site_reg` discharges `hS` at register-form indices.
-/
open IsaWitness.Release.Export.CodeFetchView (fetchWord_of_code)
open IsaWitness.Release.Export.S3Rebuild (NextWordFacts)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (btLocs eretTop formAvoidsOkPL_append_left next_btypeNext next_btype_s3)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.S3Rebuild (Start)
open IsaWitness.Release.Export.SvebM1b (canon_eq_full)
@[expose] public section
open IsaWitness.Release.Export.CodeFetchView
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open IsaWitness.Release.Export.S3Rebuild.NextWordFacts
open IsaWitness.Release.Export.S3Rebuild.Start
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.S3RebuildMem
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release.Export.CodeFetchView IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg CertiFFI.Card.Rules.Release.Export.S3RebuildStart
open IsaWitness.Std.Release

namespace CertiFFI.Card.Rules.Release.Export.LineCert
open IsaWitness.Release.Export.CodeFetchView (codeWord)
set_option linter.unusedSectionVars false
set_option autoImplicit false

section Main
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
  [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)
  (words : Nat → BitVec 32) (Site : Nat → State → Prop)

/-- `Ready k` at `seeReset s` is a rebuild `Start` at `s` fetching `words k`. -/
theorem start_of_ready (k : Nat) (s : State)
    (h : Ready I hI (real := real) inv words Site k (seeReset s)) :
    ∃ (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
      Start real inv s c acc (words k) sF := by
  obtain ⟨c, acc, H, hcs, hWR, hRS, -, -, -, hRT, hK, hP, ⟨sF, hf⟩, -, -, -, -⟩ := h
  rw [canon_eq_full I hI] at H
  exact ⟨c, acc, sF, ⟨H, hcs, hWR, hRS, hRT, hf, hK, hP⟩⟩

/-- A rebuild `Start` at `t` fetching `words k`, with the next-word facts and the site, is
`Ready k` at `seeReset t`. -/
theorem ready_of_start (k : Nat) (t : State)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State} {e0 e1 e2 e3 : BitVec 8}
    (B : Start real inv t c acc (codeWord e0 e1 e2 e3) sF) (hw : codeWord e0 e1 e2 e3 = words k)
    (N : NextWordFacts inv (seeReset t) e0 e1 e2 e3)
    (hsite : Site k (seeReset t))
    (hbn : Register.BTypeNext.get (seeReset t).regs = 0#2)
    (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Ready I hI (real := real) inv words Site k (seeReset t) := by
  have H := B.H
  rw [← canon_eq_full I hI] at H
  refine ⟨c, acc, H, B.hcs, B.hWR, B.hRS, ?_, B.H.ready.el0, hsite, B.hRT, B.hK, B.hP,
    ⟨sF, hw ▸ B.hfetch⟩, hw ▸ fetchWord_of_code N.hcode, N.hal, hbn, (fun c' hc' => by
      obtain ⟨c0, a0, ha0, hin, hoa⟩ := N.hcfg
      rw [hin.cfg] at hc'
      cases hc'
      exact hoa), hbt⟩
  intro w' sF' h
  rw [B.hfetch] at h
  cases h
  exact hw

/-- **`Ready (k+1)` across one user cycle**, any line of length `n` (the example’s
`rebuild_of_next` with `words`, `n`, `Site` as parameters and `Pre k s → Ready k (seeReset s)`). -/
theorem rebuild_of_next (n : Nat) (Pre : Nat → State → Prop)
    (hPre : ∀ k s, Pre k s → Ready I hI (real := real) inv words Site k (seeReset s))
    (hav : ∀ k : Nat, k + 1 < n →
      FormAvoidsOkPL @scallPT userPcall inv (rebuildAvoid ++ btLocs) (words k))
    (hw : ∀ k : Nat, k + 1 < n → (words k).extractLsb' 12 20 ≠ eretTop)
    (hN : ∀ (k : Nat) (s t : State), k + 1 < n →
      Pre k s → UserCycle real inv s t →
      ∃ e0 e1 e2 e3 : BitVec 8, codeWord e0 e1 e2 e3 = words (k + 1) ∧
        NextWordFacts inv (seeReset t) e0 e1 e2 e3)
    (hS : ∀ (k : Nat) (s t : State) (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
      k + 1 < n → Pre k s →
      UserCycle real inv s t → Start real inv t c acc (words (k + 1)) sF →
      (seeReset t).regs.PSTATE.BTYPE = 0#2 → Site (k + 1) (seeReset t)) :
    ∀ (k : Nat) (s t : State), k + 1 < n →
      Pre k s → UserCycle real inv s t →
      Ready I hI (real := real) inv words Site (k + 1) (seeReset t) := by
  intro k s t hk hpre hc
  have hR := hPre k s hpre
  obtain ⟨c, acc, sF, B⟩ := start_of_ready I hI inv words Site k s hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hbn0, -⟩ := hR
  have hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2 :=
    (next_btype_s3 B (hav k hk) (hw k hk) hc).trans hbn0
  obtain ⟨e0, e1, e2, e3, hw', N⟩ := hN k s t hk hpre hc
  obtain ⟨c', acc', sF', B'⟩ := CertiFFI.Card.Rules.Release.Export.S3RebuildMem.s3RebuildFull B
    (formAvoidsOkPL_append_left (hav k hk)) hc N
  exact ready_of_start I hI inv words Site (k + 1) t B' hw' N
    (hS k s t c' acc' sF' hk hpre hc (hw' ▸ B') hbt) (next_btypeNext hc) hbt

/-- **A register-form site from `BTYPE = 0`** (the example’s `site_reg`): `siteReg w u`. -/
theorem siteReg_of (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) {canon : InventoryWitnesses}
    {u : State} {c : Translate.Cfg} {acc : AccessDescriptor} (w : BitVec 32)
    (H : S3HypFullG canon inv u c acc) (hbt : IsaWitness.Release.Export.Walk.BranchOk u) : siteReg w u := by
  rintro see s0 ⟨sF, drawn, reach⟩ s' hs'
  have h := IsaWitness.Release.Export.SvebM1b.site_bti hS4 see H reach hbt
  have e : btiFault s' = btiFault { s0 with regs := Register.SEE.set see s0.regs } := by
    simp only [btiFault, hs']
  rw [e]
  exact h

end Main
end CertiFFI.Card.Rules.Release.Export.LineCert
