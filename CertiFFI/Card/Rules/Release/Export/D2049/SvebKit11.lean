/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Tests.State.CardW11
public import CertiFFI.Card.Rules.Release.Export.SvebStepHyps
public import CertiFFI.Card.Rules.Release.Export.SvebCardKit
public import CertiFFI.Card.Rules.Release.Export.SvebNextCfg
public import CertiFFI.Card.Rules.Release.Export.SvebReachFrame
public import CertiFFI.Card.Rules.Release.Export.CanonDraws
public import CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
/-!
# `Release.Export.D2049.SvebKit11`: D2049 joint witness of `SvebM1b.hcfg_next`

At `W11.st` (`ADD X0, X0, #0` at `0x20000`), for every lawful `real`: the S3 start bundle
(`start_of_entry_W11`), the rebuild obligation (`formAvoidsOkPL_rebuild_W11`), the user cycle
(`userCycle_w11`). The cycle's end state `t` keeps the start memory: `regForm_instr` gives
`t.mem = sExec.mem` at a reached `sExec`, `fetchTaken` gives `sExec.mem` as the start memory
under the fetch walk's update, and the walk at `0x20000` updates nothing (decided). So the next
PC `0x20004` keeps bit 55, and its fetch walk reads backed, non-MMIO descriptors (decided at
`W11.st`); the configuration's output size is below 56 bits (decided).
-/
@[expose] public noncomputable section
open CertiFFI.Card.Execution.Proof.Syndrome
open CertiFFI.Card.Rules.Release.Export.CanonDraws
open CertiFFI.Card.Rules.Release.Export.CardW11
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.S3Rebuild.Start
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.S3RebuildStartW11
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Tests.State.W11
set_option autoImplicit false

namespace CertiFFI.Card.Rules.Release.Export.D2049.SvebKit11
open CertiFFI.Card.Tests.State
open IsaWitness.Release.Export.CodeFetchView (codeWord)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Tests.State.W11 CertiFFI.Card.Rules.Release.Export.CodeFetchView
open CertiFFI.Card.Rules.Release.Export.S3RebuildStartW11 CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.S3Rebuild IsaWitness.Std.Cycle.InstrFrame
open Sail ArmFull ArmFull.Functions

local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := IsaWitness.Release.s3V2Leaves_of_remaining
local instance :
    IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.FormInventory.fullInventory :=
  IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-- D2049 joint witness of `SvebM1b.hcfg_next` at `W11.st` (the ADD cycle). -/
theorem w_hcfg_next :
    ∀ {real : Type} [inst : Sail.SailReal real] [Sail.SailReal.Laws real], Exists fun
    [IsaWitness.ModelIface.ModelFacts.ForArch] => And
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts (And
    IsaWitness.ModelIface.Step.S3ExecChain.Facts (And
    IsaWitness.ModelIface.Step.S3MemHelpers.Facts (And
    IsaWitness.ModelIface.Arch.S3Straddle.Facts (Exists fun {inv :
    IsaWitness.Std.Cycle.InventoryWitnesses} => Exists fun {s : IsaWitness.Std.State} => Exists
    fun {t : IsaWitness.Std.State} => Exists fun {c : IsaWitness.Std.Translate.Cfg} => Exists
    fun {acc : ArmFull.AccessDescriptor} => Exists fun {w : BitVec 32} => Exists fun {sF :
    IsaWitness.Std.State} => And (CertiFFI.Card.Rules.Release.Export.S3Rebuild.Start real inv s c acc w
    sF) (And (IsaWitness.Std.Cycle.FormAvoidsOkPL
    (@CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT.scallPT)
    CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL.userPcall inv
    CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.rebuildAvoid w) (And (IsaWitness.Std.Cycle.UserCycle
    real inv s t) (And (instLTNat.lt c.oaBits 56) (And (Eq ((IsaWitness.Std.Cycle.seeReset
    t).regs._PC.getLsbD 55) ((IsaWitness.Std.Cycle.seeReset s).regs._PC.getLsbD 55)) (∀ (a :
    Nat), List.instMembership.mem (IsaWitness.Std.Translate.translate c
    (IsaWitness.Std.Translate.memOf (IsaWitness.Std.Cycle.seeReset t))
    IsaWitness.Std.UserView.fetchAccess (IsaWitness.Std.Cycle.seeReset t).regs._PC).reads a → ∀
    (i : Nat), instLTNat.lt i 8 → And (Eq ((IsaWitness.Std.Cycle.seeReset t).mem.get?
    (instHAdd.hAdd a i)).isSome Bool.true) (Eq (IsaWitness.Std.Translate.isMMIO (instHAdd.hAdd a
    i)) Bool.false)))))))))) := by
  intro real _ _
  haveI := IsaWitness.Export.S3Fetch.facts
  haveI := IsaWitness.Release.Export.FormInventory.formsOpen
  haveI := IsaWitness.Release.missingSysStep_inst
  have hw : codeWord 0x00#8 0x00#8 0x00#8 0x91#8 = 0x91000000#32 := by decide
  obtain ⟨c, acc, sF, B⟩ := start_of_entry_W11 real
  rw [hw] at B
  obtain ⟨t, hcyc⟩ := CertiFFI.Card.Rules.Release.Export.CardW11.userCycle_w11 real
  have hst := CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness.seeReset_st
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hbt : (seeReset st).regs.PSTATE.BTYPE = 0#2 := by rw [hst]; decide +kernel
  have hf := CertiFFI.Card.Rules.Release.Export.SvebM1b.hfw_of_fetch B.hfetch
  have hbti : ∀ s0 : State, (∃ sF drawn, ReachExec (seeReset st) sF s0 drawn 0x91000000#32) →
      ∀ s' : State, s'.regs = Register.SEE.set
        IsaWitness.Forms.Impl.Forms.AddSubImm.Add.form.seeIndex s0.regs → btiFault s' = false :=
    fun s0 ⟨sF, drawn, reach⟩ s' hs' => by
      have h := CertiFFI.Card.Rules.Release.Export.SvebM1b.site_bti hS4
        IsaWitness.Forms.Impl.Forms.AddSubImm.Add.form.seeIndex B.H reach hbt
      unfold btiFault at h ⊢; rw [hs']; exact h
  obtain ⟨sExec, sMid, ⟨sF1, drawn1, hre⟩, -, -, hmm, he, -⟩ :=
    CertiFFI.Card.Rules.Release.Export.SvebM1b.regForm_instr
      (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
        (V := IsaWitness.Release.Export.FormInventory.quiet)) rfl hCL hS4
      ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
      (CertiFFI.Card.Rules.Release.Export.CanonDraws.canon_seeClean _ rfl)
      (CertiFFI.Card.Rules.Release.Export.CanonDraws.canon_drawsSafe _ rfl real) B.H hcyc
      0x91000000#32 hf _ IsaWitness.Forms.Impl.Forms.AddSubImm.Add.data rfl (by decide +kernel)
      _ _ [3921, 3922, 3923] _ _ CertiFFI.Card.Rules.Release.Export.CardW11.addX
      CertiFFI.Card.Rules.Release.Export.CardW11.encode_addX
      (CertiFFI.Card.Rules.Release.Export.SvebM1b.btiCases_shape _ _ _
        CertiFFI.Card.Rules.Release.Export.CardW11.addX _ _ _
        (CertiFFI.Card.Rules.Release.Export.KitL1.addSubImm_prog false false CertiFFI.Card.Rules.Release.Export.CardW11.addX)
        real)
      hbti InstrFrame.endFp
      (CertiFFI.Card.Rules.Release.Export.SvebM1b.hend_of B.H B.hcs B.hWR B.hRS hcyc.1)
  obtain ⟨sE2, -, hpc, -, -⟩ :=
    CertiFFI.Card.Rules.Release.Export.SvebM1b.regForm_step
      (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
        (V := IsaWitness.Release.Export.FormInventory.quiet)) rfl hCL hS4
      ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
      (CertiFFI.Card.Rules.Release.Export.CanonDraws.canon_seeClean _ rfl)
      (CertiFFI.Card.Rules.Release.Export.CanonDraws.canon_drawsSafe _ rfl real) B.H hcyc B.H.ready.el0
      0x91000000#32 hf _ IsaWitness.Forms.Impl.Forms.AddSubImm.Add.data rfl (by decide +kernel)
      _ _ [3921, 3922, 3923]
      (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult false false
        CertiFFI.Card.Rules.Release.Export.CardW11.addX) _ CertiFFI.Card.Rules.Release.Export.CardW11.addX
      CertiFFI.Card.Rules.Release.Export.CardW11.encode_addX
      (CertiFFI.Card.Rules.Release.Export.SvebM1b.btiCases_shape _ _ _
        CertiFFI.Card.Rules.Release.Export.CardW11.addX _ _ _
        (CertiFFI.Card.Rules.Release.Export.KitL1.addSubImm_prog false false CertiFFI.Card.Rules.Release.Export.CardW11.addX)
        real)
      hbti (fun r => ⟨rfl, rfl, rfl⟩) InstrFrame.endFp
      (CertiFFI.Card.Rules.Release.Export.SvebM1b.hend_of B.H B.hcs B.hWR B.hRS hcyc.1)
  obtain ⟨hTI, -, -⟩ := IsaWitness.Std.SveV1.fetchTaken hCL hS4
    (CertiFFI.Card.Rules.Release.Export.SvebM1b.reachFetchHyp B.H) hre
  have hIn : InScope (seeReset st) (seeReset st).regs._PC acc c := by
    cases B.H.tr <;> assumption
  have hc := hIn.cfg
  rw [hst] at hc hpc hTI
  have hpc4 : cfgAt st (st.regs._PC + 4#64) = cfgAt st st.regs._PC :=
    IsaWitness.ModelIface.Arch.S3Straddle.Facts.cfgAt_sameVARange (hMF := inferInstance) st _ _
      (by decide +kernel)
  have hoa0 : (cfgAt st st.regs._PC).all (fun c => decide (c.oaBits < 56)) = true := by
    decide +kernel
  rw [hc] at hoa0
  have hoa : c.oaBits < 56 := of_decide_eq_true hoa0
  have htm : (seeReset t).mem = sExec.mem := he.memPreserved.trans hmm
  have htpc : (seeReset t).regs._PC = st.regs._PC + 4#64 := hpc
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    IsaWitness.Release.Export.FormInventory.fullInventory, st, t, c, acc, 0x91000000#32, sF, B,
    formAvoidsOkPL_rebuild_W11, hcyc, hoa, ?_, ?_⟩
  · rw [htpc, hst]; decide +kernel
  · intro a h i hi
    have hc4 : cfgAt st (st.regs._PC + 4#64) = some c := hpc4.trans hc
    rw [htpc, CertiFFI.Card.Execution.Proof.Syndrome.memOf_eq_of_mem htm,
      (IsaWitness.Std.Cycle.Proof.S3V2Surge.takenInv_translate' hTI hc4 _).1] at h
    obtain ⟨l, hl, h1, h2, h3⟩ := IsaWitness.ModelIface.Arch.L3A.Chain.chain_reads
      (layout _ c hc4) _ _ a h
    have hb := backed (a + i) (Or.inl (by unfold tbM at h1 h2; omega))
    rw [htm]
    exact ⟨hTI.2.2.2 _ hb.1, hb.2⟩

end CertiFFI.Card.Rules.Release.Export.D2049.SvebKit11
