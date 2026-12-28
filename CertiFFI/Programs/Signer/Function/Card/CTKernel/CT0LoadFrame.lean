/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.AccessProgram
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Load
public import CertiFFI.Card.Walk.WritePair
public import CertiFFI.Card.Walk.LoadU
public import CertiFFI.Card.Walk.Site.Sites2
public import CertiFFI.Card.Walk.Site.LdpOffF
public import CertiFFI.Card.Walk.Site.Load
public import CertiFFI.Card.Walk.Site.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

public import CertiFFI.Card.Walk.PairOff
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.MrsFrame
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Step
open IsaWitness.Release.Export.SvebM1b (hfw_of_fetch kit_hend_of)
open IsaWitness.Release.TwoRun.ScalarLoad (Op word)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.SvebM1b (canon_eq_full reachFetchHyp)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0LoadFrame
open CertiFFI.Card.Walk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormInventory (fullInventory)
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_UserEndFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3ProfileOff
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr
open Forms.LoadStore
open CertiFFI.Card.Walk.Site

open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open IsaWitness.Release.Export.KitLdpPost
open IsaWitness.Std.Mem.Store
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs


open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts
open IsaWitness.Cycle.Proof.User
open IsaWitness.Forms.Impl.LdstKit (pbytes2)
local instance : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts :=
  IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StoreLocal_Facts

open CertiFFI.Card.Rules.Release.TwoRun.ScalarLoad
theorem loadAgreeBase {s t : State} {pc : BitVec 64} {w : BitVec 32}
    {form : Form} (data : FormData form)
    (fields : data.Fields) (exec : IsaWitness.Forms.Impl.BtiStep.ExecSpec data.Fields)
    (dsz : Nat) (rn rt : BitVec 5) (offset : BitVec 64) (ks : List Nat)
    (cases_eq : data.cases = IsaWitness.Forms.Impl.BtiStep.cases exec form.seeIndex ks)
    (shape : exec.prog fields = IsaWitness.Forms.Impl.LdstKit.loadUProg dsz 64 false rn rt offset)
    (r : Ready s pc w) (cf : classifyForm w = some form) (enc : data.encode fields = w)
    (full : IsaWitness.Forms.Export.Inventory.fullData form = some data)
    (site : LineCert.siteLoadUB w form.seeIndex dsz rn offset (seeReset s))
    (cyc : UserCycle Rat fullInventory s t) :
    Agree g4Locs (seeReset s).regs t.regs := by
  obtain ⟨c, a, f, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have hend := kit_hend_of (w := w) H B.hcs B.hWR B.hRS cyc.1
  have hf := hfw_of_fetch B.hfetch
  obtain ⟨sExec, st, t1, sMid, v, ⟨sF, drawn, hre⟩, _, est, _, post, _, hm, _, ha⟩ :=
    IsaWitness.Release.Export.KitLoad.loadU_instrB I₀ rfl IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
      ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
      (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
      H cyc _ hf data full cf exec form.seeIndex ks cases_eq fields enc
      dsz 64 false rn rt offset shape IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
      (fun _ a b => b.regs = a.regs) (fun s0 hr => by
        obtain ⟨bt,sp,ready⟩ := site s0 hr
        refine ⟨bt,sp, fun u D e m => ?_⟩
        have hw := ready u D e m
        obtain ⟨v,y,run,post⟩ := IsaWitness.Release.Export.KitLoad.plannedReadU_run hw
        refine ⟨v,y,?_,post.1⟩
        exact run) InstrFrame.endFp hend
  have first : Agree g4Locs (seeReset s).regs sExec.regs :=
    InstrFrame.reachExec_agree g4Locs_reach IsaWitness.Export.S4.s4_fetchInstr (reachFetchHyp H) hre
  intro l hl
  have ini : Agree [l] (seeReset s).regs sExec.regs := by
    intro z hz
    rw [List.mem_singleton.mp hz]
    exact first l hl
  have se : Agree [l] sExec.regs st.regs := by
    rw [est]
    exact agree_of_restore (IsaWitness.Forms.Impl.BtiStep.see_frames _ _) (by
      have ok : ∀ z ∈ g4Locs, ∀ y ∈ IsaWitness.Forms.Impl.BtiStep.seeFootprint, y.overlaps z = false :=
        by decide +kernel
      exact ok l hl)
  have mid : Agree [l] st.regs sMid.regs := by
    rw [hm, post]
    dsimp only [IsaWitness.Release.Export.KitLoad.loadRegs]
    have hg : ∀ z ∈ g4Locs, ∀ i, (Loc.gpr i).overlaps z = false := by decide +kernel
    have gx := IsaWitness.Release.Export.SvebM1b.agree_writeX64 (hg l hl) rt
      (IsaWitness.Forms.Impl.LdstKit.loadVal dsz 64 false (Sail.BitVec.castWidth v)) st.regs
    split
    · exact agree_trans gx (agree_of_restore (IsaWitness.Forms.Impl.LdstKit.spe_frames _) (by
        have ok : ∀ z ∈ g4Locs, ∀ y ∈ IsaWitness.Forms.Impl.LdstKit.speFp, y.overlaps z = false :=
          by decide +kernel
        exact ok l hl))
    · exact gx
  exact agree_trans ini (agree_trans se (agree_trans mid
    (ha l (g4Locs_end l hl)))) l (List.mem_singleton_self l)

theorem loadAgree {s t : State} {pc : BitVec 64} {w : BitVec 32} (x : Op)
    (r : Ready s pc w) (cf : classifyForm w = some x.form) (enc : word x = w)
    (full : IsaWitness.Forms.Export.Inventory.fullData x.form = some x.data)
    (site : LineCert.siteLoadUB w x.form.seeIndex x.dsz x.rn x.offset (seeReset s))
    (cyc : UserCycle Rat fullInventory s t) :
    Agree g4Locs (seeReset s).regs t.regs :=
  loadAgreeBase x.data x.fields x.exec x.dsz x.rn x.rt x.offset [x.k1,x.k2,x.k3]
    x.cases_eq x.shape r cf enc full site cyc

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0LoadFrame
end
