/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CycleRegFrame
public import CertiFFI.Card.Rules.Release.TwoRun.LeafUpdateView

/-!
# `Release.TwoRun.FetchViewKeep`: the fetch's AF update keeps the EL0 views (D2122 T6 (3) G1)

`fetch_viewKeep`: a fetch at `s` whose walk has the single allowed result `(pa, upd)` and which
ends in `t` (the fetch's register writes `fetchInstrRegs`, memory with the walk's leaf update
`upd` applied) keeps `s`'s EL0 views (`ViewKeep s t`), under `ReadDescDisjoint s` (no EL0-read PA is
a descriptor byte). The register writes are off the translation controls
(`CycleRegFrame.bookKeep_fetchInstr`); the leaf update is `ViewKeep.viewKeep_leafUpdate`. The
hsinvF shape of `nuPF` / `sFetchPairAt_weak₀`. Generic; not a CT0 claim.
-/

@[expose] public section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Step.TwoRun (fetchInstrRegs fetchInstrGp)
open IsaWitness.Std.UserView (fetchAccess)
open IsaWitness.Release.TwoRun
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.FetchViewKeep
open CertiFFI.Card.Rules.Release.TwoRun
set_option autoImplicit false

/-- The single allowed alternative behind `okResult r = some (pa, upd)`: it is in `r.alts` and its
update is `upd`. -/
private theorem alt_of_okResult {r : Result} {pa : Nat} {upd : Option LeafUpdate}
    (h : okResult r = some (pa, upd)) : ∃ alt ∈ r.alts, alt.update = upd := by
  unfold okResult at h
  split at h
  · rename_i heq
    injection h with h
    injection h with _ hu
    exact ⟨_, by rw [heq]; exact List.mem_singleton_self _, hu⟩
  · cases h

/-- **The fetch's AF update keeps `ViewKeep`.** -/
theorem fetch_viewKeep [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
    [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    {s t : State} {c : Cfg} {pa : Nat} {upd : Option LeafUpdate}
    (hd : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s)
    (hc : cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c)
    (hok : okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd))
    (htr : t.regs = fetchInstrRegs s.regs
      (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)))
    (htm : t.mem = applyUpdate c.ee s.mem upd) :
    ViewKeep.ViewKeep s t := by
  let gp := fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)
  let u : State := { s with regs := fetchInstrRegs s.regs gp }
  have k1 : ViewKeep.ViewKeep s u := (CycleRegFrame.bookKeep_fetchInstr s gp).viewKeep
  have k0 : ViewKeep.ViewKeep s { s with regs := fetchInstrRegs s.regs none } :=
    (CycleRegFrame.bookKeep_fetchInstr s none).viewKeep
  have hcu : cfgAt u s.regs._PC = some c := by rw [k1.cfg, ← k0.cfg]; exact hc
  obtain ⟨alt, halt, hu⟩ := alt_of_okResult hok
  have hmu : memOf u = memOf s := rfl
  have halt' : alt ∈ (translate c (memOf u) fetchAccess s.regs._PC).alts := by
    rw [hmu]; exact halt
  have k2 := ViewKeep.viewKeep_leafUpdate hcu halt' (k1.sep hd)
  have k3 : ViewKeep.ViewKeep (IsaWitness.Release.TwoRun.LeafUpdateView.upd u c alt) t :=
    ViewKeep.viewKeep_sameRegs htr (by rw [htm, ← hu])
  exact k1.trans (k2.trans k3)

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.FetchViewKeep
