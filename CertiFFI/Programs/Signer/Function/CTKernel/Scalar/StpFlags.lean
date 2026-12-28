/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Site.StpOffF
public import CertiFFI.Card.Walk.Site.StpOffHalf
public import CertiFFI.Card.Walk.Site.SiteStpHalf
public import CertiFFI.Card.Walk.Site.SitesC3
public import CertiFFI.Card.Walk.Pair32.StpW
import CertiFFI.Card.Bridge.Release.Export.UserSveReached
public import CertiFFI.Card.Walk.WriteU
public import CertiFFI.Card.Walk.Site.Sites2
public import CertiFFI.Card.Walk.Site.Store
public import CertiFFI.Card.Walk.Site.Load
public import CertiFFI.Card.Walk.Site.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

public import CertiFFI.Card.Walk.WritePair
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.UFrame

open IsaWitness.Release.Export.SvebM1b (kit_hend_of userKept_of_endAgree)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.SvebM1b (reach_regs)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.Scalar.StpFlags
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
open Forms.LoadStore KitMem
open CertiFFI.Card.Walk.Site
open CertiFFI.Card.Walk.Pair32
open IsaWitness.Forms.Impl.LdstKit (pbytes2 storeData)
open CertiFFI.Card.Rules.Release.Export.WriteReadyViewAF
local instance : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts :=
  IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StoreLocal_Facts

def pairVa (x : StpOffset.Fields) (s : State) :=
  IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + StpOffset.offset x


open Forms.LoadStore LdstKit

/-- `stp` (64-bit offset) preserves all four PSTATE condition flags `N, Z, C, V`. -/
theorem stpOff_flags {s t : State} {pc : BitVec 64} {w : BitVec 32}
    {va : BitVec 64} {n : Nat} {v : BitVec (n * 8)}
    (r : Ready s pc w) (x : StpOffset.Fields)
    (cf : classifyForm w = some StpOffset.form) (enc : StpOffset.encode x = w)
    (sf : x.sf = 1#1) (ov : StpOffset.ovST x = false)
    (g : WriteGuard s w x.Rn (pairVa x s) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64))
    (post : PairPost s t va n v) :
    t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
      t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V := by
  obtain ⟨c, a, f, B⟩ := r.start
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have site := siteStpOff_of_view fullInventory hCL hS4 w x B.H g.bt g.sep g.sp g.wr g.al g.low
  have rd := CertiFFI.Card.Walk.Ready.line r (site := LineCert.siteStpOff w x) site
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, _, hsite, -⟩ := rd
  have hend := kit_hend_of (w := w) H hcs hWR hRS post.cycle.1
  obtain ⟨sExec, st, t1, sMid, ⟨sF, drawn, reach⟩, hp, est, -, ⟨hPW, -⟩, -, hsm, -, ha⟩ :=
    CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.stpOff_memF I₀ rfl hCL hS4
      ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
      (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
      H post.cycle w hf cf x enc sf ov
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
      (fun s0 h => by
        obtain ⟨a1, b1, c1, -, d1⟩ := hsite s0 h
        exact ⟨a1, b1, c1, d1⟩)
      InstrFrame.endFp hend
  have hPx : sExec.regs.PSTATE = (seeReset s).regs.PSTATE := (reach_regs hS4 H reach).2.2
  have hU := userKept_of_endAgree (fun l hl => ha l hl)
  rw [hsm] at hU
  have hk := IsaWitness.Release.Export.KitStp.stpRegs_keep x.Rn false (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn
    (Register.SEE.set StpOffset.form.seeIndex sExec.regs) + StpOffset.offset x) t1.regs
  have hpst : t1.regs.PSTATE = s.regs.PSTATE := by
    rw [hPW.1, est]; exact hPx
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hU.2.2.1, hk.1, hpst]
  · rw [hU.2.2.2.1, hk.1, hpst]
  · rw [hU.2.2.2.2.1, hk.1, hpst]
  · rw [hU.2.2.2.2.2.1, hk.1, hpst]

end CertiFFI.Programs.Signer.Function.CTKernel.Scalar.StpFlags
end
