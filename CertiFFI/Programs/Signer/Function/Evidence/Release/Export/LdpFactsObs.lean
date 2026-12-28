/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpFactsAgree
public import CertiFFI.Card.Rules.Release.Export.TwoRunLdpScope
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.UserFetchPayload
/-!
# `Release.Export.LdpFactsObs`: an `LDP` word's read facts across the CT0 card's frames

`Export.LdpFactsAgree`'s lemmas, with their hypotheses discharged from what the CT0 card's frames
(`Export.CT0T6`'s `hfrR`/`hfrF`) carry: `ObsKeep s t` and `WordCore w t`.
* `ldpReadFacts_obsKeep`: across a register-only step (memory kept; `__ThisInstrEnc` kept or set to
  `A64`).
* `ldpReadFacts_fetchObs`: across the cycle's instruction fetch (its access-flag update and its
  fetch-entry register writes), from the fetch-entry configuration `hfrF` gives.
* `fetchInstrRegs_enc`: the fetch-entry registers keep `__ThisInstrEnc`.
Register agreement on `rebuildLocs` comes from `ObsKeep.out` (every location in it is `BookFree`),
the EL0 view and translation configuration from `ObsKeep.view`, step readiness, non-secure state
and `EDSCR.HDE = 0` from `WordCore`.
-/

open IsaWitness.Release.TwoRun.LdpReadOk (ldpVA)
@[expose] public section
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.TwoRun IsaWitness.Std.Mem.Store IsaWitness.ModelIface.Step.TwoRun
open IsaWitness.Release.TwoRun.LdpScope CertiFFI.Card.Rules.Release.TwoRun.LdpReadFacts
open IsaWitness.Release.TwoRun.LdpReadOk
open IsaWitness.Std.UserView (NonSecureCycle fetchAccess)
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpFactsObs
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
set_option autoImplicit false

/-- Every register location `rebuildLocs` reads is `BookFree`. -/
private theorem rebuildLocs_bookFree :
    ∀ l ∈ IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs, CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6.BookFree l = true := by
  decide +kernel

/-- A register-map update read back at a key (by `rfl`). -/
private theorem setRead {κ α : Type} [DecidableEq κ] (f : κ → α) (k : κ) (v : α) (k' : κ) :
    Sail.ConcurrencyInterfaceV1.RegMap.set f k v k' = if k' = k then v else f k' := rfl

/-- Putting `s`'s bookkeeping fields back into the fetch-entry registers gives `s`
(`TwoRunLdpScope`'s private lemma, restated). -/
private theorem book_back (s : State) :
    IsaWitness.Std.Kit.Closure.WKeep.W IsaWitness.Std.UserView.CycleExecuteFrames.bookkeepingReg
      s.regs ({ s with regs := fetchInstrRegs s.regs none } : State) = s := by
  rcases s with ⟨r, m, t, e, o, x⟩
  simp only [IsaWitness.Std.Kit.Closure.WKeep.W,
    IsaWitness.Std.UserView.CycleExecuteFrames.bookkeepingReg, fetchInstrRegs]
  congr 1
  cases r
  simp [Register.__InstructionStep, Register.BTypeCompatible]
  repeat' apply And.intro
  all_goals (funext k; simp only [setRead]; repeat' split)
  all_goals simp_all

/-- The fetch-entry registers keep `__ThisInstrEnc`. -/
theorem fetchInstrRegs_enc (r : Regs) (gp : Option Bool) :
    (fetchInstrRegs r gp).«__ThisInstrEnc» = r.«__ThisInstrEnc» := by
  cases gp <;> rfl

private theorem stepReady_of_wordCore {w : BitVec 32} {t : State} (hc : CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6.WordCore w t) :
    UserView.StepReady t :=
  ⟨hc.off, hc.user, ⟨hc.emu, hc.edesr⟩, hc.btt⟩

/-- **`LdpReadFacts` across a register-only CT0 frame** (`hfrR`'s hypotheses). -/
theorem ldpReadFacts_obsKeep {pubMem : Nat → Prop}
    {x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields} {s t : State} {w : BitVec 32}
    (hk : CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6.ObsKeep s t) (hm : t.mem = s.mem)
    (he : t.regs.«__ThisInstrEnc» = s.regs.«__ThisInstrEnc» ∨
      t.regs.«__ThisInstrEnc» = .__A64)
    (hs16 : s.regs.«__ThisInstrEnc» ≠ .__T16) (hc : CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6.WordCore w t)
    (hva : ldpVA x t.regs = ldpVA x s.regs) (h : IsaWitness.Release.TwoRun.LdpReadFacts.LdpReadFacts pubMem x s) :
    IsaWitness.Release.TwoRun.LdpReadFacts.LdpReadFacts pubMem x t := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have hT16 : t.regs.«__ThisInstrEnc» ≠ .__T16 := by
    rcases he with e | e <;> rw [e]
    · exact hs16
    · intro h; cases h
  exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpFactsAgree.ldpReadFacts_of_agree
    (fun l hl => hk.out l (rebuildLocs_bookFree l hl)) hm hk.view hva (stepReady_of_wordCore hc)
    hc.ns hT16 (IsaWitness.Std.Leak.FetchND.V3.hde_of_off hc.off) h

/-- **`LdpReadFacts` across the CT0 fetch frame** (`hfrF`'s hypotheses). -/
theorem ldpReadFacts_fetchObs {pubMem : Nat → Prop}
    {x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields} {s t : State} {w : BitVec 32}
    {c : Cfg} {pa : Nat} {upd : Option LeafUpdate} (hk : CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6.ObsKeep s t)
    (hcF : cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c)
    (hok : okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd))
    (hr : t.regs = fetchInstrRegs s.regs
      (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)))
    (htm : t.mem = applyUpdate c.ee s.mem upd)
    (hs16 : s.regs.«__ThisInstrEnc» ≠ .__T16) (hc : CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6.WordCore w t)
    (hva : ldpVA x t.regs = ldpVA x s.regs) (h : IsaWitness.Release.TwoRun.LdpReadFacts.LdpReadFacts pubMem x s) :
    IsaWitness.Release.TwoRun.LdpReadFacts.LdpReadFacts pubMem x t := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have hcs : cfgAt s s.regs._PC = some c := by
    rw [← IsaWitness.Std.UserView.BookScope.cfgAt_Book _ s.regs, book_back] at hcF; exact hcF
  have hT16 : t.regs.«__ThisInstrEnc» ≠ .__T16 := by
    rw [hr, fetchInstrRegs_enc]; exact hs16
  exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpFactsAgree.ldpReadFacts_fetch hcs hok htm
    (fun l hl => hk.out l (rebuildLocs_bookFree l hl)) hk.view.cfg hva (stepReady_of_wordCore hc)
    hc.ns hT16 (IsaWitness.Std.Leak.FetchND.V3.hde_of_off hc.off) h

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpFactsObs
