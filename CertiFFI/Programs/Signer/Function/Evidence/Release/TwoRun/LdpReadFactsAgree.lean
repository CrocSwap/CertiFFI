/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.LdpReadFacts
public import CertiFFI.Card.Bridge.Release.TwoRun.LdpScope
public import CertiFFI.Card.Bridge.Release.TwoRun.TablesPres
public import CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
public import CertiFFI.Card.Rules.Release.Export.S3RebuildMem
public import CertiFFI.Card.Interrupt.FetchAt
public import CertiFFI.Card.Bridge.Release.TwoRun.InScopeOwn
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.DebugOffRegs

/-!
# `Release.TwoRun.LdpReadFactsAgree`: `LdpReadFacts` across a register change

`LdpReadFacts` (an `LDP` word's read facts) moves from `s` to `t` when `t` has `s`'s memory, keeps
`s`'s EL0 view (`ViewKeep`), its registers agree with `s`'s on `rebuildLocs` (configuration,
translation control, features), the pair's address is unchanged, and `t` is ready at EL0
(`StepReady`, `NonSecureCycle`, not `T16`, `EDSCR.HDE = 0`). For the cycle
frames of `ct0V_of_words` (`hfrR`), whose register steps keep every `rebuildLocs` location, and
(`ldpReadFacts_fetch`) the fetch step of `hfrF`, its access-flag update first.
-/

open IsaWitness.Release.TwoRun.LdpReadFacts (bigEndPre_of_userCtx)
open IsaWitness.Release.TwoRun.LdpReadOk (ldpVA)
@[expose] public section
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Release.TwoRun IsaWitness.Std.Mem.Store IsaWitness.ModelIface.Step.TwoRun
open IsaWitness.Release.TwoRun.LdpScope CertiFFI.Card.Rules.Release.TwoRun.LdpReadFacts
open IsaWitness.Release.TwoRun.LdpReadOk
open IsaWitness.Std.UserView (NonSecureCycle)
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.LdpReadFactsAgree
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Std.Cycle
set_option autoImplicit false

/-- `S3Pac.security0_nonSecure` (internal module), restated: a non-secure cycle's `security0`. -/
private theorem security0_nonSecure' {r : Regs} (h : NonSecureCycle r) :
    IsaWitness.Std.Mem.security0 r = .SS_NonSecure := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold IsaWitness.Std.Mem.security0
  simp [h1, h2]
  exact h3

/-- `LdpScope` across a register change keeping `rebuildLocs`, memory and the EL0 view. -/
theorem ldpScope_of_agree {pubMem : Nat → Prop} {va : BitVec 64} {s t : State}
    (hag : Agree IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs s.regs t.regs)
    (hm : t.mem = s.mem) (hv : ViewKeep.ViewKeep s t)
    (hst : UserView.StepReady t) (hns : NonSecureCycle t.regs)
    (hT16 : t.regs.«__ThisInstrEnc» ≠ .__T16)
    (hde : _get_EDSCR_Type_HDE (Register._EDSCR.get t.regs) = 0#1)
    (h : LdpScope pubMem va s) : LdpScope pubMem va t := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  letI := IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
  letI := IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
  obtain ⟨c, hc⟩ := cfg_of_ldpScope h
  obtain ⟨hL, hacc, hp⟩ := h
  have hmo : memOf t = memOf s := by unfold memOf; rw [hm]
  have eF := IsaWitness.Std.Cycle.InstrFrame.featureAt_of_agree hag (by decide +kernel)
  have hTme : featureAt t.regs .FEAT_TME = false := by rw [← eF]; exact hL.abortReady.noTme
  obtain ⟨l1, l2, l3, l4, l5, cfgSix, l7, l8, l9⟩ := hL.abortReady.lcfg
  have hEL : s.regs.PSTATE.EL = 0#2 := hL.abortReady.phase.1.user.el0
  have hmp : MemPremises t :=
    ⟨by rw [← eF]; exact hL.memPrem.lse2, by rw [← eF]; exact hL.memPrem.noMTE2,
      IsaWitness.Release.Export.S3RebuildCfg.noAlignCheck_of_agree hag hEL l3
        ⟨va, by rw [hc]; rfl⟩ hL.memPrem.noAlignCheck⟩
  have hlc : IsaWitness.Std.Exception.EntryLivenessConfig t.regs := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      IsaWitness.Std.Cycle.InstrFrame.params_of_agree hag (by decide +kernel)
        (by decide +kernel) (by decide +kernel) l9⟩
    all_goals first
      | (unfold Regime.noAArch32Above at l3 ⊢; simp only [← eF]; exact l3)
      | (rw [← eF]; assumption)
  have hab : DataAbortReady t :=
    ⟨⟨hst, hns⟩, hlc, hTme, by rw [← eF]; exact hL.abortReady.noNv2, hT16⟩
  have hrme : featureAt t.regs .FEAT_RME = false := by rw [← eF]; exact hL.rmeOff
  refine ⟨LoadReady.mk ?_ (el20_transfer hc (hv.cfg va) hL.el20) ?_ hde ?_ hrme hmp hab,
    ⟨security0_nonSecure' hns,
      by unfold Mem.tmeFlag; rw [hTme]; rfl⟩, ?_⟩
  · intro x c' acc hc'
    rw [hmo]
    exact hL.tables x c' acc ((hv.cfg x).symm.trans hc')
  · rw [show Register.MDSCR_EL1.get t.regs = Register.MDSCR_EL1.get s.regs from
      (IsaWitness.Std.agree_b64 hag .MDSCR_EL1 (by decide +kernel)).symm]
    exact hL.mde
  · rw [show Register.__tlb_enabled.get t.regs = Register.__tlb_enabled.get s.regs from
      (IsaWitness.Std.agree_bBool hag .__tlb_enabled (by decide +kernel)).symm]
    exact hL.tlbOff
  · letI := IsaWitness.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
    have hsc : Register.SCTLR_EL2.get t.regs = Register.SCTLR_EL2.get s.regs :=
      (IsaWitness.Std.agree_b64 hag .SCTLR_EL2 (by decide +kernel)).symm
    have hsec := security0_nonSecure' hns
    have hreg : ∀ x c', cfgAt s x = some c' → c'.regime = .Regime_EL20 := fun x c' h =>
      IsaWitness.ModelIface.Step.Export.GprsScope.regime_of_cfgAt h hL.el20
    refine pairAligned_transfer hm (fun x acc c' hI => ?_) (fun m x acc c' hI => ?_) hp
    · exact IsaWitness.Release.TwoRun.InScopeOwn.inScope_of_own hI (hv.cfg x)
        (hreg x c' hI.cfg) hsc hm ⟨hst, hns⟩ hst.off hrme hsec
    · have hcs : cfgAt s x = some c' := by
        rw [← cfgAt_with_mem s m]; exact hI.cfg
      exact IsaWitness.Release.TwoRun.InScopeOwn.inScope_of_own
        (t := { t with mem := m }) hI
        (by rw [cfgAt_with_mem, hv.cfg, cfgAt_with_mem s m])
        (hreg x c' hcs) hsc rfl
        ⟨CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard.stepReady_same_regs (s := t) rfl hst,
          hns⟩
        (IsaWitness.ModelIface.Step.DebugOffRegs.debugOff_of_regs (s := t) rfl hst.off) hrme hsec

/-- `LdpReadFacts` across a register change keeping `rebuildLocs`, memory, the EL0 view and the
pair's address. -/
theorem ldpReadFacts_of_agree {pubMem : Nat → Prop}
    {x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields} {s t : State}
    (hag : Agree IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs s.regs t.regs)
    (hm : t.mem = s.mem) (hv : ViewKeep.ViewKeep s t) (hva : ldpVA x t.regs = ldpVA x s.regs)
    (hst : UserView.StepReady t) (hns : NonSecureCycle t.regs)
    (hT16 : t.regs.«__ThisInstrEnc» ≠ .__T16)
    (hde : _get_EDSCR_Type_HDE (Register._EDSCR.get t.regs) = 0#1)
    (h : IsaWitness.Release.TwoRun.LdpReadFacts.LdpReadFacts pubMem x s) : IsaWitness.Release.TwoRun.LdpReadFacts.LdpReadFacts pubMem x t := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have eF := IsaWitness.Std.Cycle.InstrFrame.featureAt_of_agree hag (by decide +kernel)
  obtain ⟨hS, hb, sep, hl, hlow, hrd, hn⟩ := h
  have hle := IsaWitness.Release.Export.S3RebuildMem.littleEndian_of_agree hag
    (bigEndPre_of_userCtx hS.1.abortReady.phase.1.user) (bigEndPre_of_userCtx hst.user)
    hb.littleEndian
  refine ⟨?_, IsaWitness.Release.TwoRun.DataBackedFrame.dataMemoryBacked_of_cfg_mem hv.cfg hm hle hb, hv.sep sep,
    by rw [← eF]; exact hl, by rw [hva]; exact hlow, fun i hi => ?_, fun i hi => ?_⟩
  · rw [hva]; exact ldpScope_of_agree hag hm hv hst hns hT16 hde hS
  · rw [hva, hv.readByte]; exact hrd i hi
  · rw [hva]; exact hv.leaf _ (hn i hi)

/-- The single allowed alternative behind `okResult r = some (pa, upd)`. -/
private theorem alt_of_okResult {r : Result} {pa : Nat} {upd : Option LeafUpdate}
    (h : okResult r = some (pa, upd)) : ∃ alt ∈ r.alts, alt.update = upd := by
  unfold okResult at h
  split at h
  · rename_i heq
    injection h with h
    injection h with _ hu
    exact ⟨_, by rw [heq]; exact List.mem_singleton_self _, hu⟩
  · cases h

/-- `LdpReadFacts` across the cycle's instruction fetch: the fetch walk's access-flag update
(`ldpReadFacts_leafUpdate`), then the fetch's register writes (`ldpReadFacts_of_agree`). -/
theorem ldpReadFacts_fetch {pubMem : Nat → Prop}
    {x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields} {s t : State} {c : Cfg} {pa : Nat}
    {upd : Option LeafUpdate}
    (hc : cfgAt s s.regs._PC = some c)
    (hok : okResult (translate c (memOf s) IsaWitness.Std.UserView.fetchAccess s.regs._PC) =
      some (pa, upd))
    (htm : t.mem = applyUpdate c.ee s.mem upd)
    (hag : Agree IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs s.regs t.regs)
    (hct : ∀ y, cfgAt t y = cfgAt s y) (hva : ldpVA x t.regs = ldpVA x s.regs)
    (hst : UserView.StepReady t) (hns : NonSecureCycle t.regs)
    (hT16 : t.regs.«__ThisInstrEnc» ≠ .__T16)
    (hde : _get_EDSCR_Type_HDE (Register._EDSCR.get t.regs) = 0#1)
    (h : IsaWitness.Release.TwoRun.LdpReadFacts.LdpReadFacts pubMem x s) : IsaWitness.Release.TwoRun.LdpReadFacts.LdpReadFacts pubMem x t := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  obtain ⟨alt, halt, hu⟩ := alt_of_okResult hok
  have hU := ldpReadFacts_leafUpdate hc rfl halt
    (bigEndPre_of_userCtx h.1.1.abortReady.phase.1.user) h
  rw [hu] at hU
  let u : State := { s with mem := applyUpdate c.ee s.mem upd }
  have hm : t.mem = u.mem := htm
  exact ldpReadFacts_of_agree (s := u) hag hm
    (ViewKeep.viewKeep_of_cfg_mem (fun y => (hct y).trans (cfgAt_with_mem s _ y).symm) hm)
    hva hst hns hT16 hde hU

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.LdpReadFactsAgree
