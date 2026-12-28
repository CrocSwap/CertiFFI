/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.LineCert.Line
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild
public import CertiFFI.Card.Rules.Release.Export.LineCert.Progress
/-!
# `Release.Export.LineCert.Run`: the run of a straight-line line at `UserCycle`

`line_run` instantiates `Line.line_fromR` at `UserCycle` with the generic `Inv`: the `Ready` half of
the body step from `rebuild_of_next`, progress from `progress`; the caller supplies the register
half (`hregs`, from the per-word step lemmas), the last step (`hlast`), the rebuild obligations
(`hav`, `hw`, `hN`, `hS`), the arms (`harm`, `hnr`) and that the oracle `Q` is kept.
`line_run_all` is the universal companion (`Line.line_all`, `Line.line_prefix`).
-/
open IsaWitness.Release.Export.CardCycle (FormRunOkAt)
open IsaWitness.Release.Export.CardNoRetry (NonRaiserWord)
open IsaWitness.Release.Export.S3Rebuild (NextWordFacts)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (btLocs eretTop)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.S3Rebuild (Start)
@[expose] public section
open IsaWitness.Release.Export.CardCycle
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release.Export.CodeFetchView IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg CertiFFI.Card.Rules.Release.Export.S3RebuildStart
open IsaWitness.Std.Release IsaWitness.Release.Export.CardCycle
open IsaWitness.Release.Export.CardNoRetry
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)

namespace CertiFFI.Card.Rules.Release.Export.LineCert
open IsaWitness.Release.Export.CodeFetchView (codeWord)
set_option linter.unusedSectionVars false
set_option autoImplicit false

section Run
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
  [IsaWitness.ModelIface.Arch.S3Interrupt.Facts] [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)
  (words : Nat → BitVec 32) (Site : Nat → State → Prop)
  (Regs : Nat → Vector (BitVec 64) 31 → Prop)

/-- **The run of a straight-line line under `QuietPend`**: from `Inv 0` at `base`, `n` user
cycles to `ret` with `Fin`. -/
theorem line_run (n : Nat) (hn : 0 < n) (base ret : BitVec 64) (Fin : State → Prop)
    (hout : ¬ InLine base n ret)
    (harm : ∀ k, k < n → ∀ (u : State) (c0 : Translate.Cfg) (acc : AccessDescriptor),
      S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc → Site k u →
      FormRunOkAt real inv u (words k))
    (hnr : ∀ k, k < n → NonRaiserWord (words k) = true)
    (hav : ∀ k : Nat, k + 1 < n →
      FormAvoidsOkPL @scallPT userPcall inv (rebuildAvoid ++ btLocs) (words k))
    (hw : ∀ k : Nat, k + 1 < n → (words k).extractLsb' 12 20 ≠ eretTop)
    (hN : ∀ (k : Nat) (s t : State), k + 1 < n →
      Inv I hI (real := real) inv words Site Regs k s → UserCycle real inv s t →
      ∃ e0 e1 e2 e3 : BitVec 8, codeWord e0 e1 e2 e3 = words (k + 1) ∧
        NextWordFacts inv (seeReset t) e0 e1 e2 e3)
    (hS : ∀ (k : Nat) (s t : State) (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
      k + 1 < n → Inv I hI (real := real) inv words Site Regs k s →
      UserCycle real inv s t → Start real inv t c acc (words (k + 1)) sF →
      (seeReset t).regs.PSTATE.BTYPE = 0#2 → Site (k + 1) (seeReset t))
    (hregs : ∀ k s t, k + 1 < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) →
      Inv I hI (real := real) inv words Site Regs k s → UserCycle real inv s t →
      t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧ Regs (k + 1) t.regs.gpr)
    (hlast : ∀ s t, s.regs._PC = base + BitVec.ofNat 64 (4 * (n - 1)) →
      Inv I hI (real := real) inv words Site Regs (n - 1) s → UserCycle real inv s t →
      t.regs._PC = ret ∧ Fin t)
    (hkeep : ∀ k u t, k < n → u.regs._PC = base + BitVec.ofNat 64 (4 * k) →
      Inv I hI (real := real) inv words Site Regs k u → UserCycle real inv u t →
      QuietPend u.regs → QuietPend t.regs)
    (s : State) (hpc : s.regs._PC = base) (h0 : Inv I hI (real := real) inv words Site Regs 0 s)
    (hq : QuietPend s.regs) :
    ∃ t, RunG (UserCycle real inv) n s t ∧ t.regs._PC = ret ∧ Fin t ∧ QuietPend t.regs := by
  have hR := rebuild_of_next I hI inv words Site n (Inv I hI (real := real) inv words Site Regs)
    (fun _ _ h => h.2) hav hw hN hS
  have hbody : ∀ k s t, k + 1 < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) →
      Inv I hI (real := real) inv words Site Regs k s → UserCycle real inv s t →
      t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧
        Inv I hI (real := real) inv words Site Regs (k + 1) t := fun k s t hk hpc hI' hc =>
    ⟨(hregs k s t hk hpc hI' hc).1, (hregs k s t hk hpc hI' hc).2, hR k s t hk hI' hc⟩
  have hrun := line_fromR (UserCycle real inv) base ret n
    (Inv I hI (real := real) inv words Site Regs) Fin (fun s => QuietPend s.regs) hbody hlast
    (progress I hI inv words n Site Regs base ret Fin hout harm hnr) hkeep (n - 1) 0 s
    (by omega) hn (by simpa using hpc) h0 hq
  obtain ⟨t, hrt, hret, hf, hqt⟩ := hrun
  exact ⟨t, by rwa [show n - 1 + 1 = n by omega] at hrt, hret, hf, hqt⟩


/-- **Every run of a straight-line line ends at the exit** (reviewer-2 MED: the universal
companion of `line_run`; with `progress`, the line both runs and cannot leave): from `Inv 0` at
`base` with `QuietPend`, every `n` user cycles end at `ret` with `Fin` and `QuietPend`, and every
shorter run stays on the line (`line_prefix`). Needs no progress hypotheses. -/
theorem line_run_all (n : Nat) (hn : 0 < n) (base ret : BitVec 64) (Fin : State → Prop)
    (hav : ∀ k : Nat, k + 1 < n →
      FormAvoidsOkPL @scallPT userPcall inv (rebuildAvoid ++ btLocs) (words k))
    (hw : ∀ k : Nat, k + 1 < n → (words k).extractLsb' 12 20 ≠ eretTop)
    (hN : ∀ (k : Nat) (s t : State), k + 1 < n →
      Inv I hI (real := real) inv words Site Regs k s → UserCycle real inv s t →
      ∃ e0 e1 e2 e3 : BitVec 8, codeWord e0 e1 e2 e3 = words (k + 1) ∧
        NextWordFacts inv (seeReset t) e0 e1 e2 e3)
    (hS : ∀ (k : Nat) (s t : State) (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
      k + 1 < n → Inv I hI (real := real) inv words Site Regs k s →
      UserCycle real inv s t → Start real inv t c acc (words (k + 1)) sF →
      (seeReset t).regs.PSTATE.BTYPE = 0#2 → Site (k + 1) (seeReset t))
    (hregs : ∀ k s t, k + 1 < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) →
      Inv I hI (real := real) inv words Site Regs k s → UserCycle real inv s t →
      t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧ Regs (k + 1) t.regs.gpr)
    (hlast : ∀ s t, s.regs._PC = base + BitVec.ofNat 64 (4 * (n - 1)) →
      Inv I hI (real := real) inv words Site Regs (n - 1) s → UserCycle real inv s t →
      t.regs._PC = ret ∧ Fin t)
    (hkeep : ∀ k u t, k < n → u.regs._PC = base + BitVec.ofNat 64 (4 * k) →
      Inv I hI (real := real) inv words Site Regs k u → UserCycle real inv u t →
      QuietPend u.regs → QuietPend t.regs)
    (s : State) (hpc : s.regs._PC = base) (h0 : Inv I hI (real := real) inv words Site Regs 0 s)
    (hq : QuietPend s.regs) :
    (∀ t, RunG (UserCycle real inv) n s t → t.regs._PC = ret ∧ Fin t ∧ QuietPend t.regs) ∧
    (∀ m t, m < n → RunG (UserCycle real inv) m s t →
      t.regs._PC = base + BitVec.ofNat 64 (4 * m) ∧
        Inv I hI (real := real) inv words Site Regs m t ∧ QuietPend t.regs) := by
  have hR := rebuild_of_next I hI inv words Site n (Inv I hI (real := real) inv words Site Regs)
    (fun _ _ h => h.2) hav hw hN hS
  have hbody : ∀ k s t, k + 1 < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) →
      Inv I hI (real := real) inv words Site Regs k s → UserCycle real inv s t →
      t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧
        Inv I hI (real := real) inv words Site Regs (k + 1) t := fun k s t hk hpc hI' hc =>
    ⟨(hregs k s t hk hpc hI' hc).1, (hregs k s t hk hpc hI' hc).2, hR k s t hk hI' hc⟩
  have hpc0 : s.regs._PC = base + BitVec.ofNat 64 (4 * 0) := by simpa using hpc
  refine ⟨line_all (UserCycle real inv) base ret n hn
    (Inv I hI (real := real) inv words Site Regs) Fin (fun s => QuietPend s.regs) hbody hlast
    hkeep s hpc h0 hq, fun m t hm r => ?_⟩
  have := line_prefix (UserCycle real inv) base n (Inv I hI (real := real) inv words Site Regs)
    (fun s => QuietPend s.regs) hbody hkeep r 0 (by omega) hpc0 h0 hq
  rw [Nat.zero_add] at this
  exact this

end Run
end CertiFFI.Card.Rules.Release.Export.LineCert
