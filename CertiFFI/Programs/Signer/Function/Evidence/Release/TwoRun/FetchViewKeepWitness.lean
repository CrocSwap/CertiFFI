/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.FetchViewKeep
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0View
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscVarWAF

/-!
# `Release.TwoRun.FetchViewKeepWitness`: the hypotheses of `fetch_viewKeep` at a real fetch

`fetch_viewKeep_witness`: at the CT0 witness state `LtbCt0Witness.stK true` (PC `0x80`, the
card's first code word) the fetch walk has its single allowed result `(pa, upd)` (from the
fetchable PA `codeByte_stK`), `ReadDescDisjoint` holds (`readDescDisjoint_stK`), and the fetch's
end state `t` (registers `fetchInstrRegs`, the walk's leaf update applied to memory) meets every
hypothesis of `FetchViewKeep.fetch_viewKeep` together. There the code leaf already has AF = 1, so
`upd = none` (`stC_fetch_noUpd`, decided on `LtbWitness.stC`, whose walk `stK` shares).

`fetch_viewKeep_witness_af`: the same hypotheses jointly at `IscVarWAF.stAF` (PC `0x48`, code
leaf AF = 0, `TCR_EL2.HA = 1`), where the walk's update is a real hardware AF write
(`upd.isSome`), so the `viewKeep_leafUpdate` branch with an update is exercised too.
-/

@[expose] public section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Step.TwoRun (fetchInstrRegs fetchInstrGp)
open IsaWitness.Std.UserView (fetchAccess)
open IsaWitness.Release.TwoRun
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.FetchViewKeepWitness
open CertiFFI.Card.Rules.Release.TwoRun
set_option autoImplicit false

local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier

/-- **The hypotheses of `fetch_viewKeep` hold together at the fetch from `stK true`.** -/
theorem fetch_viewKeep_witness :
    ∃ (s t : State) (c : Cfg) (pa : Nat) (upd : Option LeafUpdate),
      IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s ∧
      cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c ∧
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd) ∧
      t.regs = fetchInstrRegs s.regs
        (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)) ∧
      t.mem = applyUpdate c.ee s.mem upd := by
  let s := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.stK true
  have hpc : s.regs._PC = BitVec.ofNat 64 0x80 := by
    show (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.stK true).regs._PC = _
    rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.regs_stK,
      CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.pc]
  have hf := (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.codeByte_stK true 0x80 (by decide)
    (by decide)).2
  rw [← hpc] at hf
  have k0 : ViewKeep.ViewKeep s { s with regs := fetchInstrRegs s.regs none } :=
    (CycleRegFrame.bookKeep_fetchInstr s none).viewKeep
  unfold el0FetchPA? at hf
  cases hcf : cfgAt (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.stK true) s.regs._PC with
  | none => simp [hcf] at hf
  | some c =>
    cases hok : okResult (translate c (memOf (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.stK true))
        { fetch := true, read := false, write := false, aligned := true } s.regs._PC) with
    | none => simp [hcf, hok] at hf
    | some p =>
      obtain ⟨pa, upd⟩ := p
      let r := fetchInstrRegs s.regs (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC))
      let m := applyUpdate c.ee s.mem upd
      exact ⟨s, { s with regs := r, mem := m }, c, pa, upd,
        CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.readDescDisjoint_stK true,
        by rw [k0.cfg]; exact hcf, hok, rfl, rfl⟩

/-- At the CT0 witness (`LtbWitness.stC`, so also `stK`) the PC `0x80` fetch walk is `ok` with no
leaf update: the code leaf already has AF = 1. -/
theorem stC_fetch_noUpd :
    ((cfgAt CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.stC 0#64).bind fun c =>
      (okResult (translate c CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.byteC fetchAccess
        0x80#64)).map (fun p => p.2.isSome)) = some false := by
  decide +kernel

/-- **The hypotheses of `fetch_viewKeep` hold together at an AF-updating fetch.** -/
theorem fetch_viewKeep_witness_af :
    ∃ (s t : State) (c : Cfg) (pa : Nat) (upd : Option LeafUpdate),
      IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s ∧
      cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c ∧
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd) ∧
      t.regs = fetchInstrRegs s.regs
        (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)) ∧
      t.mem = applyUpdate c.ee s.mem upd ∧ upd.isSome := by
  let s := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscVarWAF.stAF
  have hk : ((cfgAt CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscVarW.stS 0#64).bind fun c =>
      (okResult (translate c CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscVarWAF.byteAF fetchAccess
        0x48#64)).map (fun p => p.2.isSome)) = some true := by
    decide +kernel
  have hpc : s.regs._PC = 0x48#64 := by
    show CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscVarWAF.stAF.regs._PC = _
    rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscVarWAF.regs_eq]
    exact CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscVarW.pc
  have hcfg : cfgAt s s.regs._PC = cfgAt CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscVarW.stS 0#64 := by
    rw [hpc]
    show cfgAt CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscVarWAF.stAF _ = _
    rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscVarWAF.cfgAt_eq,
      show (0x48#64 : BitVec 64) = BitVec.ofNat 64 0x48 from rfl,
      CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscVarW.cfgAt_low 0x48 (by decide)]
  have hm : memOf s = CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscVarWAF.byteAF :=
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscVarWAF.mem
  have k0 : ViewKeep.ViewKeep s { s with regs := fetchInstrRegs s.regs none } :=
    (CycleRegFrame.bookKeep_fetchInstr s none).viewKeep
  cases hcf : cfgAt CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscVarW.stS 0#64 with
  | none => simp [hcf] at hk
  | some c =>
    cases hok : okResult (translate c CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscVarWAF.byteAF fetchAccess
        0x48#64) with
    | none => simp [hcf, hok] at hk
    | some p =>
      obtain ⟨pa, upd⟩ := p
      have hu : upd.isSome = true := by simpa [hcf, hok] using hk
      let r := fetchInstrRegs s.regs (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC))
      let m := applyUpdate c.ee s.mem upd
      exact ⟨s, { s with regs := r, mem := m }, c, pa, upd,
        CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscVarWAF.readDescDisjoint,
        by rw [k0.cfg, hcfg]; exact hcf, by rw [hm, hpc]; exact hok, rfl, rfl, hu⟩

/-- The D2049 joint witness for `FetchViewKeep.fetch_viewKeep`: its seven instance hypotheses (all
closed) and its five hypotheses at the real fetch from `stK true` (`fetch_viewKeep_witness`). -/
theorem fetch_viewKeep_joint :
    ∃ (_ : IsaWitness.ModelIface.ModelFacts.ForArch), IsaWitness.ModelIface.Step.StepFacts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts ∧
      IsaWitness.ModelIface.Arch.S3Straddle.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts ∧
      IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts ∧
      ∃ (s t : State) (c : Cfg) (pa : Nat) (upd : Option LeafUpdate),
        IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s ∧
        cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c ∧
        okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd) ∧
        t.regs = fetchInstrRegs s.regs
          (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)) ∧
        t.mem = applyUpdate c.ee s.mem upd :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, fetch_viewKeep_witness⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.FetchViewKeepWitness
