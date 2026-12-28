/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Line
public import CertiFFI.Card.Walk.Site.Sites2
public import CertiFFI.Card.Walk.Site.Store
public import CertiFFI.Card.Walk.Site.Load
public import CertiFFI.Card.Walk.Site.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (ExtraKept)
open IsaWitness.Release.Export.Walk (BranchOk)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.SvebM1b (canon_eq_full)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk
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
local instance : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts :=
  IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StoreLocal_Facts

open Forms.LoadStore
open CertiFFI.Card.Walk.Site

def pairAddr (s : State) (x : StpPre.Fields) :=
  IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + StpPre.offset x

structure StpPreGuard (s : State) (w : BitVec 32) (x : StpPre.Fields) : Prop where
  cf : classifyForm w = some StpPre.form
  enc : StpPre.encode x = w
  sf : x.sf = 1#1
  ov : StpPre.ovST x = false
  stack : x.Rn = 31#5
  nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true
  av : FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid w
  bt : BranchOk s
  oa : ∀ c, cfgAt (seeReset s) s.regs._PC = some c → c.oaBits < 56
  sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)
  noAlias : IsaWitness.Release.Export.KitMem.WriteNoAlias (seeReset s) (pairAddr s x) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
  sp : (s.regs.SP_EL0 != Align_bits s.regs.SP_EL0 16) = false
  wr : ∀ i < 16, (el0Write? (seeReset s) (pairAddr s x + BitVec.ofNat 64 i)).isSome
  al : Mem.Store.isAligned (pairAddr s x) 16 = true
  low : (pairAddr s x).toNat + 16 ≤ 2 ^ 55

structure StpPrePost (s t : State) (x : StpPre.Fields) : Prop where
  cycle : UserCycle Rat fullInventory s t
  log : Logged s t
  vec : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128
  extra : ExtraKept s.regs t.regs
  pc : t.regs._PC = s.regs._PC + 4#64
  gpr : t.regs.gpr = s.regs.gpr
  sp : t.regs.SP_EL0 = pairAddr s x
  frame : ∀ q : BitVec 64, q.getLsbD 55 = false →
    ¬ IsaWitness.Release.Export.KitMem.InFoot (pairAddr s x) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) q →
    el0ReadByte? t q = el0ReadByte? (seeReset s) q
  bytes : ∀ j < IsaWitness.Forms.Impl.LdstKit.pbytes2 64,
    el0ReadByte? t (pairAddr s x + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 x.Rt s.regs)
        (IsaWitness.Forms.Impl.LdstKit.storeData 64 x.Rt2 s.regs)).extractLsb' (8 * j) 8)

theorem stpPre {s : State} {pc : BitVec 64} {w : BitVec 32} {x : StpPre.Fields}
    (r : Ready s pc w) (g : StpPreGuard s w x) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧ StpPrePost s t x := by
  obtain ⟨c, a, f, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have site := siteStpPre_of_view fullInventory IsaWitness.Export.C2.cfgAtControlLocal
    IsaWitness.Export.S4.s4_fetchInstr w x B.H g.bt g.sep (fun _ => g.sp) g.wr g.al g.low
  have arm := LineCert.armStpPre (real := Rat) I₀ rfl fullInventory
    IsaWitness.Export.S4.s4_fetchInstr (fun _ _ h => h) H w g.cf x g.enc g.sf g.ov site
  obtain ⟨t, cyc⟩ := IsaWitness.Release.Export.Walk.Ready.progress r g.nr arm
  obtain ⟨_, h1, h2⟩ := Step.cycle_hops B g.av cyc
  have cfg : ∀ q, cfgAt t q = cfgAt (seeReset s) q := by
    intro q
    rw [← IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset t q]
    exact (h2.2 q).trans (h1.2 q)
  have rd := CertiFFI.Card.Walk.Ready.line r (site := LineCert.siteStpPre w x) site
  obtain ⟨hp, hg, hsp, hf, hb⟩ := stpPreStepF I₀ rfl fullInventory
    (fun _ => w) (fun _ => LineCert.siteStpPre w x)
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    0 x s t g.cf g.enc g.sf g.ov (fun _ h => h) rd cyc g.sep g.noAlias cfg
  obtain ⟨hv, he⟩ := stpPreKeep I₀ rfl fullInventory
    (fun _ => w) (fun _ => LineCert.siteStpPre w x)
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    0 x s t g.cf g.enc g.sf g.ov (fun _ h => h) rd cyc
  have rn : x.Rn.toNat = 31 := by rw [g.stack]; rfl
  rw [ite_eq_right (show ¬ x.Rn.toNat ≠ 31 from fun h => h rn)] at hg
  rw [ite_eq_left rn] at hsp
  exact ⟨t, cyc.1, cyc.2.2.2, cyc, logged cyc.1, hv, he, hp, hg, hsp, hf, hb⟩
end CertiFFI.Card.Walk
end
