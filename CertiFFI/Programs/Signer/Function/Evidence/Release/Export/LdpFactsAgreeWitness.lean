/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpFactsAgreeWitnessDefs
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpFactsAgree
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6W3Cyc
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.DecodeNoErrRetWitness
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CoreFrameWitness
/-!
# `Release.Export.LdpFactsAgreeWitness`: D2049 joint witnesses of `Export.LdpFactsAgree`

At the CT0 witness state `stK true` with the card's `LDP` word (`x1`-based pair at VA `0x48`):
`ldpReadFacts_of_agree`'s premises at `s = stK true` and `t = tX`, `stK true` with `x0` flipped (a
register outside `rebuildLocs` and the word's registers), and `ldpReadFacts_fetch`'s at the real
instruction fetch of `stK true`'s `PC` (`0x80`), `t` being `stK true` with the fetch walk's
access-flag update applied to memory.
-/

open IsaWitness.Release.TwoRun.LdpReadOk (ldpVA)
@[expose] public section
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun
open IsaWitness.Release.TwoRun IsaWitness.Std.Mem.Store IsaWitness.ModelIface.Step.TwoRun
open IsaWitness.Release.TwoRun.LdpScope CertiFFI.Card.Rules.Release.TwoRun.LdpReadFacts
open IsaWitness.Release.TwoRun.LdpReadOk
open IsaWitness.Std.UserView (NonSecureCycle)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (stK regs_stK secK)
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpFactsAgreeWitness
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
set_option autoImplicit false
attribute [local instance] IsaWitness.Std.SveV1.stepSupplier

private theorem t16_stK (k : Bool) : (stK k).regs.«__ThisInstrEnc» ≠ .__T16 := by
  rw [regs_stK]; intro h; cases h

private theorem fkX : CycleRegFrame.FpKeep (IsaWitness.Std.LdstKit.xFp 0) (stK true) tX :=
  CycleRegFrame.fpKeep_of_frames (IsaWitness.Std.LdstKit.x_frames 0 _) (s := stK true)

/-- `x0` is outside `rebuildLocs`. -/
theorem x0_disj_rebuildLocs :
    CycleRegFrame.Disj (IsaWitness.Std.LdstKit.xFp 0)
      IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs := by
  decide +kernel

/-- The pair's base register `x1` is unchanged at `tX`. -/
private theorem x1_tX : tX.regs.gpr[1] = (stK true).regs.gpr[1] := by
  have e := fkX.agree (ls := [Loc.gpr ⟨1, by decide⟩]) (by decide) _ (List.mem_singleton_self _)
  have := congrArg (fun q : Regs => q.gpr[1]) e
  simpa [Loc.copy] using this.symm

private theorem mem_with_regs (s : State) (r : Regs) : ({ s with regs := r } : State).mem = s.mem :=
  rfl

private theorem tX_mem : tX.mem = (stK true).mem := mem_with_regs _ _

/-- `tX` really differs from `stK true` (in `x0`). -/
theorem tX_ne : tX.regs.gpr[0] ≠ (stK true).regs.gpr[0] := by
  unfold tX rX; rw [regs_stK]; decide +kernel

/-- **D2049 joint witness of `LdpFactsAgree.ldpReadFacts_of_agree`**, at `s = stK true` and
`t = tX` (`x0` flipped). -/
theorem ldpReadFacts_of_agree_witness :
    ∃ (pubMem : Nat → Prop) (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields)
      (s t : State),
      (Agree IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs s.regs t.regs) ∧
      (t.mem = s.mem) ∧
      (ViewKeep.ViewKeep s t) ∧
      (ldpVA x t.regs = ldpVA x s.regs) ∧
      (UserView.StepReady t) ∧
      (NonSecureCycle t.regs) ∧
      (t.regs.«__ThisInstrEnc» ≠ .__T16) ∧
      (_get_EDSCR_Type_HDE (Register._EDSCR.get t.regs) = 0#1) ∧
      (IsaWitness.Release.TwoRun.LdpReadFacts.LdpReadFacts pubMem x s) := by
  obtain ⟨hoff, hu, ⟨hemu, hed⟩, hbtt⟩ := (retDecodeNoErr_nonvacuous true).2.1
  have hT : tX.regs.«__ThisInstrEnc» = (stK true).regs.«__ThisInstrEnc» := by
    have e := congrArg (fun q : Regs => q.«__ThisInstrEnc»)
      (fkX.out (.field .«__ThisInstrEnc») (by decide))
    simpa [Loc.copy] using e.symm
  refine ⟨fun p => ¬ secK p, ⟨1#1, 1#7, 11#5, 1#5, 8#5⟩, stK true, tX,
    fkX.agree x0_disj_rebuildLocs, tX_mem, fkX.viewKeep (by decide +kernel), ?_,
    ⟨fkX.debugOff (by decide +kernel) hoff, fkX.userCtx (by decide +kernel) hu,
      ⟨(fkX.emulatorOff (by decide +kernel)).2 hemu, (fkX.edesrZero (by decide +kernel)).2 hed⟩,
      (fkX.bttNotReset (by decide +kernel)).2 hbtt⟩, ?_, by rw [hT]; exact t16_stK true, ?_,
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard.ldpReadFacts_stK true⟩
  · show IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 _ tX.regs + _ =
      IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 _ (stK true).regs + _
    rw [IsaWitness.Release.Export.KitL1.rd64_G, IsaWitness.Release.Export.KitL1.rd64_G]
    congr 1 <;> exact x1_tX
  · show NonSecureCycle rX
    unfold NonSecureCycle rX; rw [regs_stK]; decide +kernel
  · exact fkX.hde.trans (CT0T6W3.fetchReady_stK true).hdeOff

/-- **D2049 joint witness of `LdpFactsAgree.ldpReadFacts_fetch`.** -/
theorem ldpReadFacts_fetch_witness :
    ∃ (pubMem : Nat → Prop) (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields)
      (s t : State) (c : Cfg) (pa : Nat) (upd : Option LeafUpdate),
      (cfgAt s s.regs._PC = some c) ∧
      (okResult (translate c (memOf s) IsaWitness.Std.UserView.fetchAccess s.regs._PC) =
        some (pa, upd)) ∧
      (t.mem = applyUpdate c.ee s.mem upd) ∧
      (Agree IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs s.regs t.regs) ∧
      (∀ y, cfgAt t y = cfgAt s y) ∧
      (ldpVA x t.regs = ldpVA x s.regs) ∧
      (UserView.StepReady t) ∧
      (NonSecureCycle t.regs) ∧
      (t.regs.«__ThisInstrEnc» ≠ .__T16) ∧
      (_get_EDSCR_Type_HDE (Register._EDSCR.get t.regs) = 0#1) ∧
      (IsaWitness.Release.TwoRun.LdpReadFacts.LdpReadFacts pubMem x s) := by
  have h := (CT0T6W3.codeAtK true).2.2.2.2.1
  unfold el0FetchPA? at h
  cases hc : cfgAt (stK true) (stK true).regs._PC with
  | none => simp [hc] at h
  | some c =>
  cases hr : okResult (translate c (memOf (stK true)) IsaWitness.Std.UserView.fetchAccess
      (stK true).regs._PC) with
  | none =>
    change okResult (translate c (memOf (stK true))
      { fetch := true, read := false, write := false, aligned := true } (stK true).regs._PC) =
      none at hr
    simp [hc, hr] at h
  | some r =>
  exact ⟨fun p => ¬ secK p, ⟨1#1, 1#7, 11#5, 1#5, 8#5⟩, stK true,
    { stK true with mem := applyUpdate c.ee (stK true).mem r.2 }, c, r.1, r.2, hc, hr, rfl,
    fun l _ => IsaWitness.Std.UserView.LocAlg.copy_self l _,
    fun y => cfgAt_with_mem _ _ y, rfl,
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard.stepReady_same_regs (s := stK true) rfl
      (retDecodeNoErr_nonvacuous true).2.1,
    (coreFrame_nonvacuous true).2.2.1, t16_stK true, (CT0T6W3.fetchReady_stK true).hdeOff,
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard.ldpReadFacts_stK true⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpFactsAgreeWitness
