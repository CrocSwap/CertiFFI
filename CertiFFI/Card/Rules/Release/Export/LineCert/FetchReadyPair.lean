/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.LineCert.Pair
public import CertiFFI.Card.Rules.Release.Export.LineCert.FetchReadyOfReady

/-!
# `Release.Export.LineCert.FetchReadyPair`: `FetchReady` on both runs of a low pair (P3a)

`fetchReady_pair`: a low pair at a line index (`SLow (lineLab lab k)`) has `Ready k` at both runs
(`ready_pair`), so `TwoRun.FetchReady (lab k).pubMem` at both SEE resets
(`FetchReadyOfReady.fetchReady_of_ready`), given at each the facts `Ready` does not carry
(`FetchSide`: public tables and code bytes under the labelling, the EL2&0 regime at the PC).
`fetchSide_of_fetchReady`: `FetchSide` holds wherever `FetchReady` does (a recorded state's
fetch premise gives it).
-/

@[expose] public section
open CertiFFI.Card.Rules.Release.Export.LineCert.FetchReadyOfReady
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.TwoRun (Lab SLab SLow)

namespace CertiFFI.Card.Rules.Release.Export.LineCert
set_option linter.unusedSectionVars false
set_option autoImplicit false

/-- What `fetchReady_of_ready` needs at `u` beyond `Ready`: the walk reads and the fetched bytes
public under `pubMem`, and the EL2&0 regime at the PC. -/
abbrev FetchSide (pubMem : Nat → Prop) (u : State) : Prop :=
  IsaWitness.Release.TwoRun.TablesPublic pubMem
      { u with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs u.regs none } ∧
    (∀ (c' : Translate.Cfg) pa upd, Translate.cfgAt u u.regs._PC = some c' →
      Translate.okResult (Translate.translate c' (Translate.memOf u) fetchAccess u.regs._PC) =
        some (pa, upd) → ∀ i < 4, pubMem (pa + i)) ∧
    (∀ c' : Translate.Cfg, Translate.cfgAt u u.regs._PC = some c' → c'.regime = .Regime_EL20)

/-- **`FetchSide` from `FetchReady`**: a state with the two-run fetch premise has the three facts
(its tables, its fetched bytes and its regime are `FetchReady`'s; the fetch-register update keeps
the configuration, `cfgAt_fetchInstrRegs_none`). -/
theorem fetchSide_of_fetchReady {pubMem : Nat → Prop} {u : State}
    (h : IsaWitness.Release.TwoRun.FetchReady pubMem u) : FetchSide pubMem u := by
  obtain ⟨_, c, pa, upd, _, _, hrg, hI, htr, hb⟩ := h.inScope
  have hc : Translate.cfgAt u u.regs._PC = some c := by
    rw [← FetchReadyOfReady.cfgAt_fetchInstrRegs_none]; exact hI.cfg
  refine ⟨h.tables, fun c' pa' upd' hc' hok i hi => ?_, fun c' hc' => ?_⟩
  · rw [hc] at hc'
    cases hc'
    rw [htr] at hok
    cases hok
    exact (hb i hi).2.1
  · rw [hc] at hc'
    cases hc'
    exact hrg

section FetchPair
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

/-- **`FetchReady` on both runs** of a low pair at a line index (P3a, `hsee`'s fetch premise). -/
theorem fetchReady_pair (lab : Nat → Lab) {k : Nat} (hk : k < n) {s s' : State}
    (h : SLow (lineLab I hI (real := real) inv words Site Regs n base ret Fin lab k) s s')
    (hs : FetchSide (lab k).pubMem (seeReset s)) (hs' : FetchSide (lab k).pubMem (seeReset s')) :
    IsaWitness.Release.TwoRun.FetchReady (lab k).pubMem (seeReset s) ∧
      IsaWitness.Release.TwoRun.FetchReady (lab k).pubMem (seeReset s') := by
  obtain ⟨h1, h2⟩ := ready_pair I hI inv words Site Regs n base ret Fin lab hk h
  exact ⟨FetchReadyOfReady.fetchReady_of_ready I hI inv words Site k _ _ hs.1 hs.2.1 hs.2.2 h1.2,
    FetchReadyOfReady.fetchReady_of_ready I hI inv words Site k _ _ hs'.1 hs'.2.1 hs'.2.2 h2.2⟩

end FetchPair
end CertiFFI.Card.Rules.Release.Export.LineCert
