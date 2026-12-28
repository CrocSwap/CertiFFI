/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.LineCert.HeapDefs

public import CertiFFI.Card.Rules.Release.Export.LineCert.Run
public import IsaWitness.Release.Export.SeeResetViewFacts

/-!
# `Release.Export.LineCert.Heap`: a per-index heap predicate along a line (D2286 Ph1 A6)

The shape agreed with concurrency (D2353(b)): the caller's heap predicate `H k` (their
`HeapAt.HoldsAt`, root locations inside the heap value) rides along LineCert's invariant, as
`Site' k u := Site k u ∧ H k u`. `H` depends only on the EL0 read view on a footprint `F k` and on
the GPR file (`MemDep`), so it moves across `seeReset` (`memDep_seeReset`), and `line_run_H` /
`line_run_all_H` are corollaries of `line_run` / `line_run_all` at `Site'`, with one heap
obligation per word (`hH`) and the exit heap fact `HFin` (`Fin ∧ HFin` at `ret`).

* `MemDep F P`: `P` is kept by any step that keeps the EL0 read view on `F` and the GPRs;
* private helpers `ready_siteH`, `ready_of_siteH`, `inv_siteH`: `Ready` and `Inv` at
  `Site ∧ H` are those at `Site`, plus `H`;
* `line_run_H`, `line_run_all_H`: the line run and its universal companion with `H` carried.
Per-word `hH` at an LDP word: `HeapLdp.hstep_of_ldp`. Stores disjoint from `F` and register
writes are A6b.

The view is the HARDWARE EL0 read view (`el0ReadByte?`): a `MemDep` heap predicate needs
its footprint `F` resident (mapped, EL0-readable). A content-view (XC) variant follows D2376
V3b; until then a consumer over the content view must restate residency on `F`.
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
open IsaWitness.Release.Export.SeeResetView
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

section Heap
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

/-- A `MemDep` predicate holds at `seeReset s` iff at `s`. -/
private theorem memDep_seeReset [IsaWitness.ModelIface.Step.StepFacts] {F : BitVec 64 → Prop}
    {P : State → Prop} (h : MemDep F P) (s : State) :
    P (seeReset s) ↔ P s :=
  ⟨h _ s (fun va _ => (IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset s va).symm) rfl,
    h s _ (fun va _ => IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset s va) rfl⟩

private theorem ready_siteH {Site H : Nat → State → Prop} {k : Nat} {u : State}
    (h : Ready I hI (real := real) inv words Site k u) (hH : H k u) :
    Ready I hI (real := real) inv words (SiteH Site H) k u := by
  obtain ⟨c0, acc, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨c0, acc, h1, h2, h3, h4, h5, h6, ⟨h7, hH⟩, h8⟩

private theorem ready_of_siteH {Site H : Nat → State → Prop} {k : Nat} {u : State}
    (h : Ready I hI (real := real) inv words (SiteH Site H) k u) :
    Ready I hI (real := real) inv words Site k u ∧ H k u := by
  obtain ⟨c0, acc, h1, h2, h3, h4, h5, h6, ⟨h7, hH⟩, h8⟩ := h
  exact ⟨⟨c0, acc, h1, h2, h3, h4, h5, h6, h7, h8⟩, hH⟩

/-- The line invariant at `Site ∧ H` is the invariant at `Site` plus `H` (for `MemDep` `H`). -/
private theorem inv_siteH [IsaWitness.ModelIface.Step.StepFacts] {Site H : Nat → State → Prop}
    {F : Nat → BitVec 64 → Prop}
    (hdep : ∀ k, MemDep (F k) (H k)) {k : Nat} {s : State} :
    Inv I hI (real := real) inv words (SiteH Site H) Regs k s ↔
      Inv I hI (real := real) inv words Site Regs k s ∧ H k s :=
  ⟨fun ⟨r, rd⟩ => ⟨⟨r, (ready_of_siteH I hI inv words rd).1⟩,
      (memDep_seeReset (hdep k) s).1 (ready_of_siteH I hI inv words rd).2⟩,
    fun ⟨⟨r, rd⟩, hH⟩ => ⟨r, ready_siteH I hI inv words rd ((memDep_seeReset (hdep k) s).2 hH)⟩⟩

/-- **The run of a straight-line line with the heap predicate carried** (D2353(b)): `line_run`
plus, from `H 0` at `base`, `HFin` at `ret`, given one heap obligation per word. -/
theorem line_run_H [IsaWitness.ModelIface.Step.StepFacts] (n : Nat) (hn : 0 < n)
    (base ret : BitVec 64) (Fin : State → Prop)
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
        (H : Nat → State → Prop) (HFin : State → Prop) (F : Nat → BitVec 64 → Prop)
    (hdep : ∀ k, MemDep (F k) (H k))
    (hH : ∀ k s t, k + 1 < n → Inv I hI (real := real) inv words Site Regs k s → H k s →
      UserCycle real inv s t → H (k + 1) t)
    (hHfin : ∀ s t, s.regs._PC = base + BitVec.ofNat 64 (4 * (n - 1)) →
      Inv I hI (real := real) inv words Site Regs (n - 1) s → H (n - 1) s → UserCycle real inv s t →
        HFin t)
    (s : State) (hpc : s.regs._PC = base) (h0 : Inv I hI (real := real) inv words Site Regs 0 s)
    (h0H : H 0 s)
    (hq : QuietPend s.regs) :
    ∃ t, RunG (UserCycle real inv) n s t ∧ t.regs._PC = ret ∧ Fin t ∧ HFin t ∧
      QuietPend t.regs := by
  have iv := fun k s => inv_siteH (Site := Site) (H := H) (Regs := Regs) I hI inv words hdep
    (k := k) (s := s)
  obtain ⟨t, hr, hret, ⟨hf, hF⟩, hqt⟩ := line_run I hI inv words (SiteH Site H) Regs n hn base ret
    (fun t => Fin t ∧ HFin t) hout
    (fun k hk u c0 acc hu hs => harm k hk u c0 acc hu hs.1) hnr hav hw
    (fun k s t hk hi hc => hN k s t hk ((iv k s).1 hi).1 hc)
    (fun k s t c acc sF hk hi hc hst hbt =>
      ⟨hS k s t c acc sF hk ((iv k s).1 hi).1 hc hst hbt,
        (memDep_seeReset (hdep (k + 1)) t).2
          (hH k s t hk ((iv k s).1 hi).1 ((iv k s).1 hi).2 hc)⟩)
    (fun k s t hk hp hi hc => hregs k s t hk hp ((iv k s).1 hi).1 hc)
    (fun s t hp hi hc => ⟨(hlast s t hp ((iv _ s).1 hi).1 hc).1,
      (hlast s t hp ((iv _ s).1 hi).1 hc).2, hHfin s t hp ((iv _ s).1 hi).1 ((iv _ s).1 hi).2 hc⟩)
    (fun k u t hk hp hi hc hq => hkeep k u t hk hp ((iv k u).1 hi).1 hc hq)
    s hpc ((iv 0 s).2 ⟨h0, h0H⟩) hq
  exact ⟨t, hr, hret, hf, hF, hqt⟩

end Heap
end CertiFFI.Card.Rules.Release.Export.LineCert
