/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Interface.InstructionBytes
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Rules.Release.Export.S3Rebuild
/-!
# SvebEnvRebuild: the cycle-start bundle across a register-preserving state change (B2 hEnv)

An environment step of the thread (OSWitness `EnvChain`) keeps the thread's registers and may
change memory. `env_start`: from a rebuild `Start` at `s`, a state `p` with `p.regs = s.regs`, the
data-memory backing at `seeReset p` and the next word's facts at `seeReset p` (both about `p`'s
memory, supplied by the caller), there is a `Start` at `p` fetching that word. Every register fact
is carried by the register equality; every memory-dependent fact (the fetch, its walk and
translation outcome, `noResidual`, the data-memory backing) comes from the hypotheses at `p`.
-/
@[expose] public noncomputable section
open CertiFFI.Card.Execution.Assumptions
open CertiFFI.Card.Execution.Assumptions.L1CycleStartPremises357S
open CertiFFI.Card.Execution.Memory.Translation.Scope357
open CertiFFI.Card.Rules.Release.Export.CodeFetchView
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.S3Rebuild.NextWordFacts
open CertiFFI.Card.Rules.Release.Export.S3Rebuild.Start
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.CfgCarry
open CertiFFI.Card.Rules.Release.Export.WordRunOfCode
open CertiFFI.Card.Rules.Release.Instruction.Translation.Scope357
namespace CertiFFI.Card.Rules.Release.Export.SvebEnvRebuild
open IsaWitness.Release.Export.CodeFetchView
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.InstrFrame IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg CertiFFI.Card.Rules.Release.Export.S3Rebuild
open IsaWitness.Std.Release CertiFFI.Card.Rules.Release.Export.CodeFetchView
set_option autoImplicit false

theorem seeReset_regs {s p : State} (h : p.regs = s.regs) :
    (seeReset p).regs = (seeReset s).regs := by
  simp only [seeReset, h]

/-- `CycleReadyKept` depends on the registers only: the debug-off answers are re-derived from the
registers at the new state (as in `cycleKeeps_gen`). -/
theorem kept_of_regs {a b : State} (h : b.regs = a.regs) (hNS : NonSecureCycle a.regs)
    (hK : CycleReadyKept a) : CycleReadyKept b := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  obtain ⟨hU, hScope, hEmu⟩ := hK
  obtain ⟨el0, nrw, aa64, na32, ipar, senc, cen, see, notx, ⟨kmc, off, cq, cr⟩⟩ := hU
  have hUserB : Debug.UserCtx b := by
    obtain ⟨u1, u2, u3, u4, u5, u6⟩ := (show Debug.UserCtx a from
      ⟨el0, nrw, na32, senc, aa64, cen.pmuCounters⟩)
    exact ⟨h ▸ u1, h ▸ u2, h ▸ u3, h ▸ u4, h ▸ u5, h ▸ u6⟩
  have hNSb : NonSecureCycle b.regs := h ▸ hNS
  have kmcB : KernelMaintainedCfg b.regs := h ▸ kmc
  have hOff : Debug.Off b := by
    obtain ⟨wv, hw, hde, tda, st⟩ := off.noHalt.edscr
    have ew := answers_unique hw (IsaWitness.Std.Debug.edscr_answers a)
    have eB : Exception.edscrB b.regs = Exception.edscrB a.regs := by rw [h]
    have e0 := answers_unique off.noHalt.edeccr (IsaWitness.Std.Debug.edeccr_answers a)
    have hecc := IsaWitness.Std.Debug.edeccr_answers b
    rw [show BitVec.slice (Register.OSECCR_EL1.get b.regs) 0 32 = 0#32 by
      rw [h]; exact e0.symm] at hecc
    refine ⟨h ▸ off.mdscr, ⟨⟨Exception.edscrB b.regs, IsaWitness.Std.Debug.edscr_answers b, ?_, ?_,
      ?_⟩, hecc, h ▸ off.noHalt.edecr⟩,
      IsaWitness.ModelIface.Step.Export.UserDebugRegisters.speOff_of_regs hUserB hNSb kmcB,
      h ▸ off.speIdle,
      IsaWitness.ModelIface.Step.Export.UserDebugRegisters.brbeOff_of_regs hUserB hNSb kmcB⟩
    · rw [eB, ← ew]; exact hde
    · rw [eB, ← ew]; exact tda
    · rw [eB, ← ew]; exact st
  have cqB : Exception.CatchQuiet b := by
    unfold Exception.CatchQuiet at cq ⊢; rw [h]; exact cq
  have scB : CfgScope b := by unfold CfgScope at hScope ⊢; rw [h]; exact hScope
  have emB : ModelEmulatorOff b := by unfold ModelEmulatorOff at hEmu ⊢; rw [h]; exact hEmu
  exact ⟨⟨h ▸ el0, h ▸ nrw, h ▸ aa64, h ▸ na32, h ▸ ipar, h ▸ senc, h ▸ cen, h ▸ see, h ▸ notx,
    ⟨kmcB, hOff, cqB, h ▸ cr⟩⟩, scB, emB⟩

/-- The registers `b` are `a` except that the pending interrupt may differ. -/
def SamePend (a b : Regs) : Prop := ∃ x, b = Register.__GIC_Pending.set x a

theorem SamePend.of_eq {a b : Regs} (h : b = a) : SamePend a b := by
  subst h
  refine ⟨Register.__GIC_Pending.get b, ?_⟩
  have same : b.bank_Option_InterruptID.set .__GIC_Pending
      (b.bank_Option_InterruptID .__GIC_Pending) = b.bank_Option_InterruptID := by
    funext x; cases x <;> rfl
  simp [Register.__GIC_Pending, same]

theorem SamePend.trans {a b c : Regs} (h : SamePend a b) (h' : SamePend b c) : SamePend a c := by
  obtain ⟨x, rfl⟩ := h
  obtain ⟨y, rfl⟩ := h'
  refine ⟨y, ?_⟩
  have twice : (a.bank_Option_InterruptID.set .__GIC_Pending x).set .__GIC_Pending y =
      a.bank_Option_InterruptID.set .__GIC_Pending y := by
    funext z; cases z <;> rfl
  simp [Register.__GIC_Pending, twice]

/-- The pending interrupt is not a location the rebuild depends on. -/
theorem SamePend.agree {a b : Regs} (h : SamePend a b) {ls : List Loc}
    (free : ls.all (fun l => !(Loc.bOption_InterruptID .__GIC_Pending).overlaps l) = true) :
    Agree ls a b := by
  obtain ⟨x, rfl⟩ := h
  intro l hl
  have hno : (Loc.bOption_InterruptID .__GIC_Pending).overlaps l = false := by
    simpa using List.all_eq_true.1 free l hl
  have frame := IsaWitness.Std.Loc.copy_frame (.bOption_InterruptID .__GIC_Pending) l hno
    (Register.__GIC_Pending.set x a) a
  have e : (Loc.bOption_InterruptID .__GIC_Pending).copy (Register.__GIC_Pending.set x a) a =
      Register.__GIC_Pending.set x a := by
    simp [Loc.copy, Register.__GIC_Pending]
  rw [e] at frame
  exact frame l (by simp)

theorem SamePend.seeReset {s p : State} (h : SamePend s.regs p.regs) :
    SamePend (seeReset s).regs (seeReset p).regs := by
  obtain ⟨x, h⟩ := h
  refine ⟨x, ?_⟩
  change Register.SEE.set (-1) p.regs = _
  rw [h]
  rfl

/-- `kept_of_regs` when the pending interrupt may differ. -/
theorem kept_of_pend {a b : State} (h : SamePend a.regs b.regs) (hNS : NonSecureCycle a.regs)
    (hK : CycleReadyKept a) : CycleReadyKept b := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  have mid : Agree midLocs a.regs b.regs := h.agree (by decide +kernel)
  have loc : Agree keepLocs a.regs b.regs := h.agree (by decide +kernel)
  obtain ⟨x, h⟩ := h
  let m : State := { b with regs := a.regs }
  have hm : CycleReadyKept m := kept_of_regs (a := a) (b := m) rfl hNS hK
  obtain ⟨hU, hScope, hEmu⟩ := hm
  obtain ⟨el0, nrw, aa64, na32, ipar, senc, cen, see, notx, ⟨kmc, off, cq, cr⟩⟩ := hU
  have hUserB : Debug.UserCtx b := by
    obtain ⟨u1, u2, u3, u4, u5, u6⟩ := (show Debug.UserCtx m from
      ⟨el0, nrw, na32, senc, aa64, cen.pmuCounters⟩)
    exact ⟨by rw [h]; exact u1, by rw [h]; exact u2, by rw [h]; exact u3, by rw [h]; exact u4,
      by rw [h]; exact u5, by rw [h]; exact u6⟩
  have hNSb : NonSecureCycle b.regs := by rw [h]; exact hNS
  have cenB : CensusReady b.regs := census_of_agree loc cen
  have kmcB : KernelMaintainedCfg b.regs :=
    kmc_of_agree mid (by rw [h]; rfl) kmc cenB.encoding.mairEncodings
  have hOff : Debug.Off b := by
    obtain ⟨wv, hw, hde, tda, st⟩ := off.noHalt.edscr
    have ew := answers_unique hw (IsaWitness.Std.Debug.edscr_answers m)
    have eB : Exception.edscrB b.regs = Exception.edscrB m.regs := by rw [h]; rfl
    have e0 := answers_unique off.noHalt.edeccr (IsaWitness.Std.Debug.edeccr_answers m)
    have hecc := IsaWitness.Std.Debug.edeccr_answers b
    rw [show BitVec.slice (Register.OSECCR_EL1.get b.regs) 0 32 = 0#32 by
      rw [h]; exact e0.symm] at hecc
    refine ⟨by rw [h]; exact off.mdscr,
      ⟨⟨Exception.edscrB b.regs, IsaWitness.Std.Debug.edscr_answers b, ?_, ?_, ?_⟩, hecc,
        by rw [h]; exact off.noHalt.edecr⟩,
      IsaWitness.ModelIface.Step.Export.UserDebugRegisters.speOff_of_regs hUserB hNSb kmcB,
      by rw [h]; exact off.speIdle,
      IsaWitness.ModelIface.Step.Export.UserDebugRegisters.brbeOff_of_regs hUserB hNSb kmcB⟩
    · rw [eB, ← ew]; exact hde
    · rw [eB, ← ew]; exact tda
    · rw [eB, ← ew]; exact st
  have cqB : Exception.CatchQuiet b := by
    unfold Exception.CatchQuiet at cq ⊢; rw [h]; exact cq
  have scB : CfgScope b := by unfold CfgScope at hScope ⊢; rw [h]; exact hScope
  have emB : ModelEmulatorOff b := by unfold ModelEmulatorOff at hEmu ⊢; rw [h]; exact hEmu
  exact ⟨⟨by rw [h]; exact el0, by rw [h]; exact nrw, by rw [h]; exact aa64, by rw [h]; exact na32,
    by rw [h]; exact ipar, by rw [h]; exact senc, cenB, by rw [h]; exact see,
    by rw [h]; exact notx, ⟨kmcB, hOff, cqB, ⟨by rw [h]; exact cr.emulatorOff, by rw [h]; exact cr.edesrZero⟩⟩⟩, scB, emB⟩

/-- **B2 kit half.** A rebuild `Start` at `s`, a state `p` with the same registers (the pending
interrupt may differ), and `p`'s own
memory facts (data-memory backing, the next word's facts at `seeReset p`) give a `Start` at `p`
fetching the word. As `S3Rebuild.s3Rebuild`, with the register transports by equality. -/
theorem env_start {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s p : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {sF : State}
    {b0 b1 b2 b3 : BitVec 8}
    (B : Start real inv s c acc w sF) (h : SamePend s.regs p.regs)
    (hdb : DataMemoryBacked (seeReset p)) (N : NextWordFacts inv (seeReset p) b0 b1 b2 b3) :
    ∃ (c' : Translate.Cfg) (acc' : AccessDescriptor) (sF' : State),
      Start real inv p c' acc' (codeWord b0 b1 b2 b3) sF' := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := IsaWitness.Export.S3Fetch.facts
  have hs := h.seeReset
  have hAg : Agree rebuildLocs (seeReset s).regs (seeReset p).regs := hs.agree (by decide +kernel)
  have hC := cfgCarry_of_agree hAg (cfgCarry_of_hyp B.H)
  have hM : Mem.Store.MemPremises (seeReset p) :=
    ⟨hC.lse2, hC.noMTE2, noAlignCheck_of_agree hAg B.H.ready.el0
      B.H.ready.noAArch32Above ⟨0, B.H.hdataBacked.cfg 0⟩ B.H.memCfg.noAlignCheck⟩
  have hK : CycleReadyKept (seeReset p) := kept_of_pend hs B.H.nonSecure B.hK
  obtain ⟨x, hr⟩ := hs
  have hP : userP (seeReset p) := by unfold userP; rw [hr]; exact B.hP
  have nStep : (seeReset p).regs.PSTATE.SS = 0#1 := by rw [hr]; exact B.H.noStep
  have nIll : (seeReset p).regs.PSTATE.IL = 0#1 := by rw [hr]; exact B.H.hnoIllegal
  have nRes : BttNotReset (seeReset p).regs := by rw [hr]; exact B.H.hnoReset
  obtain ⟨c', acc', hacc, hIn, hoa⟩ := N.hcfg
  have hpa := CertiFFI.Card.Rules.Release.Export.WordRunOfCode.hpa_of_oa (u := seeReset p) hoa
  have eF := featureAt_of_agree hAg (rLocs_sub (.field .FeatureImpl) (by simp [rLocs, cfgLocs]))
  obtain ⟨hW, -, tr, res⟩ := CertiFFI.Card.Rules.Release.Export.WordRunOfCode.wordRun_of_code
    (canon := IsaWitness.Release.Export.FormInventory.fullInventory) hacc hIn hM N.hal hpa N.hcode
    N.hcls N.hldxp N.himp N.hesb N.h357
    (fun h => B.H.ls64Out (by rw [eF]; exact h)) B.H.invCanon
  obtain ⟨-, -, hrd⟩ := CertiFFI.Card.Rules.Release.Export.WordRunOfCode.fetchRun_of_code hacc hIn hM
    N.hal hpa N.hcode
  have start : L1CycleStartPremises357S IsaWitness.Release.Export.FormInventory.fullInventory inv
      (seeReset p) c' acc' :=
    { chip := ⟨hK.ready.aa64el0, hK.ready.noAArch32Above, hK.ready.implementationParameters,
        hK.ready.securityEncoding, hK.ready.census, hC.intCfg, hC.nonSecure, hC.gcsEnRes0,
        hC.ls64Dep, hC.noMteStoreOnly, hC.mte4PAuth2, ⟨hC.esm, hC.pien⟩⟩
      osMaintained := ⟨hK.ready.cfg.software, hK.ready.cfg.debugOff, hK.ready.cfg.catchQuiet,
        hK.ready.cfg.cycleReady, hC.syncCfg, hM, hC.pmuUserOff, nStep, hdb⟩
      word := hW
      runState := ⟨hK.ready.el0, hK.ready.aarch64, hK.ready.seeClean, hK.ready.noTx, hacc, tr,
        res, nRes, nIll⟩ }
  have H' := CertiFFI.Card.Execution.Proof.l1CycleStart357S_toS3HypFullG start
  have hword := word_of_startG start
  have hWR : WitnessedRetry inv (seeReset p) c' acc' := by
    intro alt halt pa a g q hok f0 f h0 hab
    rw [hrd alt halt pa a g q hok] at h0 hab
    exact N.hretry f0 f h0 hab
  have scope0 : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF (seeReset p) :=
    ⟨hK.ready.el0, hK.ready.aarch64, nIll, N.hal,
      hK.ready.cfg.debugOff.mdscr.1, ⟨acc', c', hacc, hIn⟩⟩
  obtain ⟨sF', hrun⟩ := IsaWitness.ModelIface.Arch.S3Fetch.Facts.s4_fetchInstr_mapped
    (seeReset p) scope0 _ (CertiFFI.Card.Rules.Release.Export.CodeFetchView.fetchWord_of_code N.hcode)
  refine ⟨c', acc', sF', ?_⟩
  exact ⟨H', hK.scope, hWR,
    CertiFFI.Card.Execution.Memory.Translation.Scope357.runScope_of_word357S real inv _ H'.invCanon
      hword,
    CertiFFI.Card.Rules.Release.Instruction.Translation.Scope357.retryScope_of_word357S real inv _ H'.invCanon
      hword, hrun, hK, hP⟩

end CertiFFI.Card.Rules.Release.Export.SvebEnvRebuild
