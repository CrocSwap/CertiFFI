/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpFactsObs
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.ObsKeepFactsWitness
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.FetchViewKeep
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6W3
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6W3Cyc
/-!
# `Release.Export.LdpFactsObsWitness`: D2049 joint witnesses of `Export.LdpFactsObs`

At the CT0 witness state `stK true`, with the card's `LDP` word (an `x1`-based pair at VA `0x48`)
and word 0's core facts (`CT0T6W3.wordCore_stK`):
* `ldpReadFacts_obsKeep`'s premises hold at `s = stK true` and the NON-identity `t = tB`. `tB` is
  `stK true` after the fetch's bookkeeping writes, with `InGuardedPage` flipped
  (`ObsKeepFactsWitness.tB_ne`).
* `ldpReadFacts_fetchObs`'s premises hold at the real instruction fetch of `stK true`'s `PC`
  (`0x80`). `t` is the fetch's result: its register writes, and memory with the walk's
  access-flag update.
-/

open IsaWitness.Release.TwoRun.LdpReadOk (ldpVA)
@[expose] public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun
open IsaWitness.Release.TwoRun IsaWitness.Std.Mem.Store IsaWitness.ModelIface.Step.TwoRun
open IsaWitness.Release.TwoRun.LdpScope CertiFFI.Card.Rules.Release.TwoRun.LdpReadFacts
open IsaWitness.Release.TwoRun.LdpReadOk CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CycleRegFrame
open IsaWitness.Std.UserView (NonSecureCycle fetchAccess)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (stK regs_stK secK)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.ObsKeepFactsWitness (tB obsKeep_tB obsKeep_fetchInstr)
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpFactsObsWitness
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
set_option autoImplicit false
attribute [local instance] IsaWitness.Std.SveV1.stepSupplier

private theorem t16_stK : (stK true).regs.«__ThisInstrEnc» ≠ .__T16 := by
  rw [regs_stK]; intro h; cases h

/-- `stK true`'s encoding is already `A64`, so `ldpReadFacts_obsKeep`'s two encoding arms
coincide at the witness pair (reviewer-2 LOW). -/
theorem enc_stK_A64 : (stK true).regs.«__ThisInstrEnc» = .__A64 := by
  rw [regs_stK]; rfl

/-- The card's `LDP` word's fields: an `x1`-based pair. -/
private def xL : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields :=
  ⟨1#1, 1#7, 11#5, 1#5, 8#5⟩

private theorem userCtx_regs {s t : State} (hr : t.regs = s.regs) (h : Debug.UserCtx s) :
    Debug.UserCtx t := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  exact ⟨by rw [hr]; exact a, by rw [hr]; exact b, by rw [hr]; exact c, by rw [hr]; exact d,
    by rw [hr]; exact e, by rw [hr]; exact f⟩

/-- Word core facts move across the fetch's bookkeeping writes, with any memory that keeps the
EL0 view. -/
private theorem wordCore_fetchInstr {w : BitVec 32} {s t : State} (gp : Option Bool)
    (htr : t.regs = fetchInstrRegs s.regs gp) (hv : ViewKeep.ViewKeep s t)
    (hc : CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6.WordCore w s) : CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6.WordCore w t := by
  have fk : FpKeep fetchInstrFp s { s with regs := fetchInstrRegs s.regs gp } :=
    fpKeep_of_frames (fetchInstr_frames gp) (s := s)
  have hk := obsKeep_fetchInstr s gp
  have hr : t.regs = ({ s with regs := fetchInstrRegs s.regs gp } : State).regs := htr
  obtain ⟨b0, b1, b2, b3, hcd, hw⟩ := hc.code
  have hcode : IsaWitness.Release.Export.CodeFetchView.CodeAtPC t t.regs._PC b0 b1 b2 b3 := by
    rw [hr, hk.pc]; exact hv.code _ _ _ _ _ hcd
  have hF : ∀ f, featureAt t.regs f = featureAt s.regs f := fun f => by
    rw [hr]; exact IsaWitness.Std.featureAt_congr hk.feat f
  have hns : NonSecureCycle t.regs := by
    obtain ⟨h1, h2, h3⟩ := hc.ns
    refine ⟨(hF _).trans h1, ?_, by rw [hr, hk.scr]; exact h3⟩
    simp only [Regime.haveEL, hF] at h2 ⊢
    exact h2
  exact ⟨⟨b0, b1, b2, b3, hcode, hw⟩,
    IsaWitness.ModelIface.Step.DebugOffRegs.debugOff_of_regs hr (fk.debugOff (hoff := hc.off)),
    userCtx_regs hr (fk.userCtx (hu := hc.user)), (hF _).trans hc.nmi,
    by rw [hr]; exact fk.quietPend.2 hc.quiet, (hF _).trans hc.tme,
    by rw [hr]; exact fk.bttNotReset.2 hc.btt, by rw [hr]; exact fk.edesrZero.2 hc.edesr,
    (hF _).trans hc.icntr, by rw [hr]; exact fk.emulatorOff.2 hc.emu, hns,
    by rw [hr]; exact (fk.pstate .BTYPE (by decide +kernel)).trans hc.btype, hv.sep hc.sep⟩

private theorem ldpVA_of_gpr {s t : State} (h : ∀ i : Fin 31, t.regs.gpr[i] = s.regs.gpr[i]) :
    ldpVA xL t.regs = ldpVA xL s.regs := by
  show IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 _ t.regs + _ =
    IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 _ s.regs + _
  rw [IsaWitness.Release.Export.KitL1.rd64_G, IsaWitness.Release.Export.KitL1.rd64_G]
  congr 1 <;> exact h ⟨1, by decide⟩

private theorem regs_with (s : State) (r : Regs) : ({ s with regs := r } : State).regs = r :=
  rfl

private theorem mem_with (s : State) (r : Regs) : ({ s with regs := r } : State).mem = s.mem :=
  rfl

private theorem tB_regs :
    tB.regs = fetchInstrRegs (stK true).regs (some ObsKeepFactsWitness.bK) := by
  unfold tB; exact regs_with _ _

private theorem tB_mem : tB.mem = (stK true).mem := by
  unfold tB; exact mem_with _ _

/-- **D2049 joint witness of `LdpFactsObs.ldpReadFacts_obsKeep`**, at `s = stK true` and
`t = tB` (a non-identity pair). -/
theorem ldpReadFacts_obsKeep_witness :
    ∃ (pubMem : Nat → Prop) (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields)
      (s t : State) (w : BitVec 32),
      (CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6.ObsKeep s t) ∧ (t.mem = s.mem) ∧
      (t.regs.«__ThisInstrEnc» = s.regs.«__ThisInstrEnc» ∨
        t.regs.«__ThisInstrEnc» = .__A64) ∧
      (s.regs.«__ThisInstrEnc» ≠ .__T16) ∧ (CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6.WordCore w t) ∧
      (ldpVA x t.regs = ldpVA x s.regs) ∧ (IsaWitness.Release.TwoRun.LdpReadFacts.LdpReadFacts pubMem x s) :=
  ⟨fun p => ¬ secK p, xL, stK true, tB, CT0T6Witness.wW, obsKeep_tB, tB_mem,
    .inl (by rw [tB_regs]; exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpFactsObs.fetchInstrRegs_enc _ _),
    t16_stK, wordCore_fetchInstr _ tB_regs obsKeep_tB.view (CT0T6W3.wordCore_stK true),
    ldpVA_of_gpr obsKeep_tB.gpr, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard.ldpReadFacts_stK true⟩

/-- **D2049 joint witness of `LdpFactsObs.ldpReadFacts_fetchObs`**, at the real instruction fetch
of `stK true`. -/
theorem ldpReadFacts_fetchObs_witness :
    ∃ (pubMem : Nat → Prop) (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields)
      (s t : State) (w : BitVec 32) (c : Cfg) (pa : Nat) (upd : Option LeafUpdate),
      (CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6.ObsKeep s t) ∧
      (cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c) ∧
      (okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd)) ∧
      (t.regs = fetchInstrRegs s.regs
        (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC))) ∧
      (t.mem = applyUpdate c.ee s.mem upd) ∧
      (s.regs.«__ThisInstrEnc» ≠ .__T16) ∧ (CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6.WordCore w t) ∧
      (ldpVA x t.regs = ldpVA x s.regs) ∧ (IsaWitness.Release.TwoRun.LdpReadFacts.LdpReadFacts pubMem x s) := by
  have h := (CT0T6W3.codeAtK true).2.2.2.2.1
  unfold el0FetchPA? at h
  cases hc : cfgAt (stK true) (stK true).regs._PC with
  | none => simp [hc] at h
  | some c =>
  cases hr : okResult (translate c (memOf (stK true)) fetchAccess (stK true).regs._PC) with
  | none =>
    change okResult (translate c (memOf (stK true))
      { fetch := true, read := false, write := false, aligned := true } (stK true).regs._PC) =
      none at hr
    simp [hc, hr] at h
  | some r =>
  have hcF : cfgAt { stK true with regs := fetchInstrRegs (stK true).regs none }
      (stK true).regs._PC = some c := by
    rw [(bookKeep_fetchInstr (stK true) none).viewKeep.cfg]; exact hc
  let gp := fetchInstrGp (translate c (memOf (stK true)) fetchAccess (stK true).regs._PC)
  let t : State :=
    { stK true with
      regs := fetchInstrRegs (stK true).regs gp
      mem := applyUpdate c.ee (stK true).mem r.2 }
  have hv : ViewKeep.ViewKeep (stK true) t :=
    FetchViewKeep.fetch_viewKeep (LtbCt0Witness.readDescDisjoint_stK true) hcF hr rfl rfl
  have hu := obsKeep_fetchInstr (stK true) gp
  have hk : CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6.ObsKeep (stK true) t :=
    ⟨hu.out, hv, hu.gpr, hu.pc, hu.see, hu.feat, hu.scr, hu.brbe⟩
  exact ⟨fun p => ¬ secK p, xL, stK true, t, CT0T6Witness.wW, c, r.1, r.2, hk, hcF, hr, rfl, rfl,
    t16_stK, wordCore_fetchInstr gp rfl hv (CT0T6W3.wordCore_stK true), ldpVA_of_gpr hk.gpr,
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard.ldpReadFacts_stK true⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpFactsObsWitness
