/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.LineCert.Run
public import IsaWitness.Base.Interface.TwoRun
/-!
# `Release.Export.LineCert.Pair`: a line's labels for the two-run claim (P3a, G4-independent)

The two-run claim (`ct0V_of_words`) runs both executions through the same line, with labels
`L k : SLab` whose state invariant must give each run a user cycle (`hprog`) and carry over the
cycle (`hup`). `lineSInv` is LineCert's `Inv k` with the PC at index `k` for `k < n`, the exit
(`ret`, `Fin`) at `n`, and `QuietPend` throughout; `lineLab lab k` pairs it with any register/memory
labelling `lab k`.

* `ready_pair`: `SLow (lineLab lab k)` gives `Inv k` at both runs (the paired `Ready`).
* `hprog_of_line`: `hprog` from `progress` (per run).
* `hup_of_line`: `hup` from `rebuild_of_next` with the line's register steps (the paired rebuild:
  it is per run, so it applies to each run of a low pair).

The labels themselves (`lab k`, the CT0 per-word bundle) are the caller's (G4-dependent part).
-/
@[expose] public section
open CertiFFI.Card.Rules.Release.Export.CardCycle
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CodeFetchView IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg CertiFFI.Card.Rules.Release.Export.S3RebuildStart
open IsaWitness.Std.Release CertiFFI.Card.Rules.Release.Export.CardCycle
open CertiFFI.Card.Rules.Release.Export.CardNoRetry
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open IsaWitness.Std.TwoRun (Lab SLab SLow)

namespace CertiFFI.Card.Rules.Release.Export.LineCert
open IsaWitness.Release.Export.CodeFetchView (codeWord)
set_option linter.unusedSectionVars false
set_option autoImplicit false

section Pair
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
  (n : Nat) (base ret : BitVec 64) (Fin : State → Prop)

/-- The line's state invariant at index `k`: on the line (`k < n`) the PC at index `k` and
`Inv k`; at `n` the exit `ret` with `Fin`; `QuietPend` throughout. -/
def lineSInv (k : Nat) (s : State) : Prop :=
  (k < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) ∧
      Inv I hI (real := real) inv words Site Regs k s) ∧
    (¬ k < n → s.regs._PC = ret ∧ Fin s) ∧ QuietPend s.regs

/-- The line's label at index `k`, over any labelling `lab`. -/
def lineLab (lab : Nat → Lab) (k : Nat) : SLab :=
  { lab := lab k, sinv := lineSInv I hI (real := real) inv words Site Regs n base ret Fin k }

/-- **Paired `Ready`**: a low pair at a line index has `Inv k` (the register predicate and
`Ready k` at the SEE reset) at both runs. -/
theorem ready_pair (lab : Nat → Lab) {k : Nat} (hk : k < n) {s s' : State}
    (h : SLow (lineLab I hI (real := real) inv words Site Regs n base ret Fin lab k) s s') :
    Inv I hI (real := real) inv words Site Regs k s ∧
      Inv I hI (real := real) inv words Site Regs k s' := by
  obtain ⟨-, ⟨h1, -⟩, ⟨h2, -⟩⟩ := h
  exact ⟨(h1 hk).2, (h2 hk).2⟩

/-- **`hprog`** of the two-run claim from the line's arms: every state at a line index has a
user cycle. -/
theorem hprog_of_line (hout : ¬ InLine base n ret)
    (harm : ∀ k, k < n → ∀ (u : State) (c0 : Translate.Cfg) (acc : AccessDescriptor),
      S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc → Site k u →
      FormRunOkAt real inv u (words k))
    (hnr : ∀ k, k < n → NonRaiserWord (words k) = true) :
    ∀ k, k < n → ∀ s, lineSInv I hI (real := real) inv words Site Regs n base ret Fin k s →
      ∃ t, UserCycle real inv s t := by
  intro k hk s hs
  obtain ⟨h1, -, hq⟩ := hs
  exact progress I hI inv words n Site Regs base ret Fin hout harm hnr _ s ⟨k, hk, rfl⟩
    (h1 hk).1 (Or.inl ⟨k, hk, rfl, (h1 hk).2⟩) hq

/-- **`hup`** of the two-run claim (the paired rebuild, per run): a user cycle from a line index
reaches the next index's invariant, or the exit's after the last word. -/
theorem hup_of_line (hn : 0 < n)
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
      QuietPend u.regs → QuietPend t.regs) :
    ∀ k, k < n → ∀ s t, lineSInv I hI (real := real) inv words Site Regs n base ret Fin k s →
      UserCycle real inv s t →
      lineSInv I hI (real := real) inv words Site Regs n base ret Fin (k + 1) t := by
  intro k hk s t hs hc
  obtain ⟨h1, -, hq⟩ := hs
  obtain ⟨hpc0, hI0⟩ := h1 hk
  refine ⟨fun hk1 => ?_, fun hk1 => ?_, hkeep k s t hk hpc0 hI0 hc hq⟩
  · have hR := rebuild_of_next I hI inv words Site n
      (Inv I hI (real := real) inv words Site Regs) (fun _ _ h => h.2) hav hw hN hS k s t hk1
      hI0 hc
    obtain ⟨hpc, hreg⟩ := hregs k s t hk1 hpc0 hI0 hc
    exact ⟨hpc, hreg, hR⟩
  · obtain rfl : k = n - 1 := by omega
    exact hlast s t hpc0 hI0 hc

end Pair
end CertiFFI.Card.Rules.Release.Export.LineCert
