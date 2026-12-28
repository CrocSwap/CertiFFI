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

open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (ExtraKept case_transfer site_bti)
open IsaWitness.Release.Export.Walk (BranchOk)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.KitMem (InFoot WriteNoAlias)
open IsaWitness.Release.Export.SvebM1b (canon_eq_full reachFetchHyp site_mem site_view)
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
open Forms.LoadStore KitMem
open CertiFFI.Card.Walk.Site
open CertiFFI.Card.Walk.Pair32
open IsaWitness.Forms.Impl.LdstKit (pbytes2 storeData)
open CertiFFI.Card.Rules.Release.Export.WriteReadyViewAF
local instance : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts :=
  IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StoreLocal_Facts

def pairVa (x : StpOffset.Fields) (s : State) :=
  IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + StpOffset.offset x

structure PairPost (s t : State) (va : BitVec 64) (n : Nat) (v : BitVec (n * 8)) : Prop where
  cycle : UserCycle Rat fullInventory s t
  log : Logged s t
  vec : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128
  extra : ExtraKept s.regs t.regs
  pc : t.regs._PC = s.regs._PC + 4#64
  gpr : t.regs.gpr = s.regs.gpr
  sp : t.regs.SP_EL0 = s.regs.SP_EL0
  frame : ∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot va n q →
    el0ReadByte? t q = el0ReadByte? (seeReset s) q
  bytes : ∀ j < n, el0ReadByte? t (va + BitVec.ofNat 64 j) = some (v.extractLsb' (8 * j) 8)

theorem stpOff {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : StpOffset.Fields)
    (cf : classifyForm w = some StpOffset.form) (enc : StpOffset.encode x = w)
    (sf : x.sf = 1#1) (ov : StpOffset.ovST x = false)
    (g : WriteGuard s w x.Rn (pairVa x s) (pbytes2 64)) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      PairPost s t (pairVa x s) (pbytes2 64)
        (IsaWitness.Release.Export.KitStp.stpLE (storeData 64 x.Rt s.regs) (storeData 64 x.Rt2 s.regs)) := by
  obtain ⟨c, a, f, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have site := siteStpOff_of_view fullInventory hCL hS4 w x B.H g.bt g.sep g.sp g.wr g.al g.low
  have arm := LineCert.armStpOff (real := Rat) I₀ rfl fullInventory hS4
    (fun _ _ h => h) H w cf x enc sf ov site
  obtain ⟨t, cyc⟩ := IsaWitness.Release.Export.Walk.Ready.progress r g.nr arm
  obtain ⟨_, h1, h2⟩ := Step.cycle_hops B g.av cyc
  have cfg : ∀ q, cfgAt t q = cfgAt (seeReset s) q := by
    intro q
    rw [← IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset t q]
    exact (h2.2 q).trans (h1.2 q)
  have rd := CertiFFI.Card.Walk.Ready.line r (site := LineCert.siteStpOff w x) site
  obtain ⟨hp, hg, hs, hf, hb⟩ := stpOffStepF I₀ rfl fullInventory
    (fun _ => w) (fun _ => LineCert.siteStpOff w x)
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    0 x s t cf enc sf ov (fun _ h => h) rd cyc g.sep g.na cfg
  obtain ⟨hv, he⟩ := stpOffKeep I₀ rfl fullInventory
    (fun _ => w) (fun _ => LineCert.siteStpOff w x)
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    0 x s t cf enc sf ov (fun _ h => h) rd cyc
  exact ⟨t, cyc.1, cyc.2.2.2, cyc, logged cyc.1, hv, he, hp, hg, hs, hf, hb⟩

theorem stpOffW {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : StpOffset.Fields)
    (cf : classifyForm w = some StpOffset.form) (enc : StpOffset.encode x = w)
    (sf : x.sf = 0#1) (ov : StpOffset.ovST x = false)
    (g : WriteGuard s w x.Rn (pairVa x s) (pbytes2 32)) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      PairPost s t (pairVa x s) (pbytes2 32)
        (IsaWitness.Release.Export.KitStp.stpLEW (storeData 32 x.Rt s.regs) (storeData 32 x.Rt2 s.regs)) := by
  obtain ⟨c, a, f, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have site : siteStpOffW w x (seeReset s) := by
    rintro s0 ⟨sF, drawn, reach⟩
    have hsp := (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp B.H) reach).2.2.2.1
    obtain ⟨-, -, -, hbe, hlse⟩ := site_mem StpOffset.form.seeIndex B.H reach
    refine ⟨site_bti hS4 _ B.H reach g.bt, fun h31 => ?_, hlse, hbe, fun st D hr hm => ?_⟩
    · unfold IsaWitness.Forms.Impl.LdstKit.spBad
      rw [show (Register.SEE.set StpOffset.form.seeIndex s0.regs).SP_EL0 = s0.regs.SP_EL0 from rfl,
        hsp, show (seeReset s).regs.SP_EL0 = s.regs.SP_EL0 from rfl, g.sp h31, Bool.and_false]
    · obtain ⟨-, -, hg⟩ := site_view hCL hS4 B.H reach g.sep hr hm
      have hspt : st.regs.SP_EL0 = (seeReset s).regs.SP_EL0 := by rw [hr]; exact hsp
      rw [IsaWitness.Release.Export.KitLdpPost.baseVal_congr x.Rn hg hspt, show pbytes2 32 = 8 by decide]
      have al : Mem.Store.isAligned (pairVa x s) 8 = true := g.al
      refine ⟨store_writeReady_af hCL hS4 B.H reach hr hm g.wr al (by decide) (pair := true)
        (fun _ => Or.inl rfl) g.low _ D, ?_, IsaWitness.Std.Mem.Store.inQuantity16_of_aligned (by decide) al⟩
      change Mem.Store.isAligned (pairVa x s) 4 = true
      unfold Mem.Store.isAligned at al ⊢
      simp only [beq_iff_eq] at al ⊢
      omega
  have arm := IsaWitness.Release.Export.CardMemArm.stpOffWArm (real := Rat) I₀ rfl (fun _ _ h => h) hS4 H w cf x enc sf ov
    IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor (fun t h => by
      obtain ⟨hb, hs, hl, _, hw⟩ := site t h
      exact ⟨hb, hs, hl, hw⟩)
  obtain ⟨t, cyc⟩ := IsaWitness.Release.Export.Walk.Ready.progress r g.nr arm
  obtain ⟨_, h1, h2⟩ := Step.cycle_hops B g.av cyc
  have cfg : ∀ q, cfgAt t q = cfgAt (seeReset s) q := by
    intro q
    rw [← IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset t q]
    exact (h2.2 q).trans (h1.2 q)
  have rd := CertiFFI.Card.Walk.Ready.line r (site := siteStpOffW w x) site
  obtain ⟨hp, hg, hs, hf, hb⟩ := stpOffWStepF I₀ rfl fullInventory
    (fun _ => w) (fun _ => siteStpOffW w x)
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    0 x s t cf enc sf ov (fun _ h => h) rd cyc g.sep g.na cfg
  obtain ⟨hv, he⟩ := stpOffWKeep I₀ rfl fullInventory
    (fun _ => w) (fun _ => siteStpOffW w x)
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    0 x s t cf enc sf ov (fun _ h => h) rd cyc
  exact ⟨t, cyc.1, cyc.2.2.2, cyc, logged cyc.1, hv, he, hp, hg, hs, hf, hb⟩

/-- Guard for a half-aligned 64-bit STP offset store (e.g. 8-aligned 16-byte pair store
over Normal memory, which may cross a 16-byte boundary). -/
structure WriteHalfGuard (s : State) (w : BitVec 32) (rn : BitVec 5) (va : BitVec 64) (n : Nat) :
    Prop where
  nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true
  av : FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid w
  bt : BranchOk s
  oa : ∀ c, cfgAt (seeReset s) s.regs._PC = some c → c.oaBits < 56
  sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)
  na : WriteNoAlias (seeReset s) va n
  sp : rn.toNat = 31 → (s.regs.SP_EL0 != Align_bits s.regs.SP_EL0 16) = false
  wr : ∀ i < n, (el0Write? (seeReset s) (va + BitVec.ofNat 64 i)).isSome
  normal : ∀ i < n, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s)
    (va + BitVec.ofNat 64 i)
  al : Mem.Store.isAligned va (n / 2) = true
  low : va.toNat + n ≤ 2 ^ 55

theorem stpOffHalf {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : StpOffset.Fields)
    (cf : classifyForm w = some StpOffset.form) (enc : StpOffset.encode x = w)
    (sf : x.sf = 1#1) (ov : StpOffset.ovST x = false)
    (g : WriteHalfGuard s w x.Rn (pairVa x s) (pbytes2 64)) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      PairPost s t (pairVa x s) (pbytes2 64)
        (IsaWitness.Release.Export.KitStp.stpLE (storeData 64 x.Rt s.regs) (storeData 64 x.Rt2 s.regs)) := by
  obtain ⟨c, a, f, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have h16 : pbytes2 64 = 16 := by decide
  have hva : IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn (seeReset s).regs + StpOffset.offset x = pairVa x s := by
    unfold pairVa seeReset; rw [IsaWitness.Release.Export.KitLdpPost.baseVal_see]
  have site : siteStpOffHalf w x (seeReset s) :=
    siteStpOffHalf_of_view (inv := fullInventory) hCL hS4 w x B.H g.bt g.sep g.sp
      (fun i hi => by rw [hva]; exact g.wr i (by rw [h16]; exact hi))
      (fun i hi => by rw [hva]; exact g.normal i (by rw [h16]; exact hi))
      (by rw [hva]; simpa [h16] using g.al)
      (by rw [hva]; exact h16 ▸ g.low)
  have arm : IsaWitness.Release.Export.CardCycle.FormRunOkAt Rat fullInventory
      (seeReset s) w := by
    intro sF sX sExec drawn d cs hre hform
    have hshape := fun (d' : DecodedForm fullInventory) (hd' : classify fullInventory w = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
      case_transfer I₀ rfl (real := Rat) (fun _ _ h => h) _ Forms.LoadStore.StpOffset.data
        rfl w cf x enc
        (fun p => ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix
          Forms.LoadStore.StpOffset.form.seeIndex []
          (IsaWitness.Forms.Impl.EodCases.eodW b (IsaWitness.Release.Export.KitStp.stpOffProg x)))
        (IsaWitness.Release.Export.KitStp.stpOff_shape x sf ov Rat) d' hd' c' hc'
    obtain ⟨hb0, hsp0, hl0, -, hr0⟩ := site sX ⟨sF, drawn, hre⟩
    have runK : ∀ (d' : DecodedForm fullInventory) (hd' : classify fullInventory w = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases),
        ∃ t, (c'.prog Rat d'.fields).run sX = .ok () t ∧ t.regs.PSTATE.EL = 0#2 := by
      intro d' hd' c' hc'
      obtain ⟨st, t1, t, est, -, hPv, hok, -, hr⟩ :=
        IsaWitness.Release.Export.KitStp.stpOff_case_run x _ (hshape d' hd' c' hc') sX hb0 hsp0 hl0
          IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
          (fun st t => t.regs = st.regs)
          (fun st D h1 h2 => by
            obtain ⟨hW, hal2⟩ := hr0 st D h1 h2
            obtain ⟨t', hrun, hpost⟩ := IsaWitness.Release.Export.KitStore.writePCallHalf_post hW rfl rfl hal2
              (IsaWitness.Release.Export.KitStp.stpData x.Rt x.Rt2 st.regs)
            refine ⟨t', ?_, (hpost.1 : t'.regs = st.regs)⟩
            rw [← h1]
            exact hrun)
      refine ⟨t, hok, ?_⟩
      rw [hr, (IsaWitness.Release.Export.KitStp.stpRegs_frame _ _ _ _).2.2, hPv, est]
      exact IsaWitness.Release.Export.CardMemArm.reach_el0 hS4 H hre
    obtain ⟨hcs, _, harm⟩ := hform
    rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
    · exact runK d hd cs hcs
    · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
      rw [hok] at herr
      cases herr
  obtain ⟨t, cyc⟩ := IsaWitness.Release.Export.Walk.Ready.progress r g.nr arm
  obtain ⟨_, h1, h2⟩ := Step.cycle_hops B g.av cyc
  have cfg : ∀ q, cfgAt t q = cfgAt (seeReset s) q := by
    intro q
    rw [← IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset t q]
    exact (h2.2 q).trans (h1.2 q)
  have rd := CertiFFI.Card.Walk.Ready.line r (site := siteStpOffHalf w x) site
  obtain ⟨hp, hg, hs, hf, hb⟩ := stpOffHalfStepF I₀ rfl fullInventory
    (fun _ => w) (fun _ => siteStpOffHalf w x)
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    0 x s t cf enc sf ov (fun _ h => h) rd cyc g.sep g.na cfg
  obtain ⟨hv, he⟩ := stpOffHalfKeep I₀ rfl fullInventory
    (fun _ => w) (fun _ => siteStpOffHalf w x)
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    0 x s t cf enc sf ov (fun _ h => h) rd cyc
  exact ⟨t, cyc.1, cyc.2.2.2, cyc, logged cyc.1, hv, he, hp, hg, hs, hf, hb⟩


theorem stpOffF {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : StpOffset.Fields)
    (cf : classifyForm w = some StpOffset.form) (enc : StpOffset.encode x = w)
    (sf : x.sf = 1#1) (ov : StpOffset.ovST x = false)
    (g : WriteGuard s w x.Rn (pairVa x s) (pbytes2 64)) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      PairPost s t (pairVa x s) (pbytes2 64)
        (IsaWitness.Release.Export.KitStp.stpLE (storeData 64 x.Rt s.regs) (storeData 64 x.Rt2 s.regs)) ∧
      (t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
        t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V) := by
  obtain ⟨c, a, f, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have site := siteStpOff_of_view fullInventory hCL hS4 w x B.H g.bt g.sep g.sp g.wr g.al g.low
  have arm := LineCert.armStpOff (real := Rat) I₀ rfl fullInventory hS4
    (fun _ _ h => h) H w cf x enc sf ov site
  obtain ⟨t, cyc⟩ := IsaWitness.Release.Export.Walk.Ready.progress r g.nr arm
  obtain ⟨_, h1, h2⟩ := Step.cycle_hops B g.av cyc
  have cfg : ∀ q, cfgAt t q = cfgAt (seeReset s) q := by
    intro q
    rw [← IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset t q]
    exact (h2.2 q).trans (h1.2 q)
  have rd := CertiFFI.Card.Walk.Ready.line r (site := LineCert.siteStpOff w x) site
  obtain ⟨hp, hg, hs, hf, hb⟩ := stpOffStepF I₀ rfl fullInventory
    (fun _ => w) (fun _ => LineCert.siteStpOff w x)
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    0 x s t cf enc sf ov (fun _ h => h) rd cyc g.sep g.na cfg
  obtain ⟨hv, he⟩ := stpOffKeep I₀ rfl fullInventory
    (fun _ => w) (fun _ => LineCert.siteStpOff w x)
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    0 x s t cf enc sf ov (fun _ h => h) rd cyc
  have hfl := stpOffFlags I₀ rfl fullInventory
    (fun _ => w) (fun _ => LineCert.siteStpOff w x)
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    0 x s t cf enc sf ov (fun _ h => h) rd cyc
  exact ⟨t, cyc.1, cyc.2.2.2, ⟨cyc, logged cyc.1, hv, he, hp, hg, hs, hf, hb⟩, hfl⟩

theorem stpOffWF {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : StpOffset.Fields)
    (cf : classifyForm w = some StpOffset.form) (enc : StpOffset.encode x = w)
    (sf : x.sf = 0#1) (ov : StpOffset.ovST x = false)
    (g : WriteGuard s w x.Rn (pairVa x s) (pbytes2 32)) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      PairPost s t (pairVa x s) (pbytes2 32)
        (IsaWitness.Release.Export.KitStp.stpLEW (storeData 32 x.Rt s.regs) (storeData 32 x.Rt2 s.regs)) ∧
      (t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
        t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V) := by
  obtain ⟨c, a, f, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have site : siteStpOffW w x (seeReset s) := by
    rintro s0 ⟨sF, drawn, reach⟩
    have hsp := (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp B.H) reach).2.2.2.1
    obtain ⟨-, -, -, hbe, hlse⟩ := site_mem StpOffset.form.seeIndex B.H reach
    refine ⟨site_bti hS4 _ B.H reach g.bt, fun h31 => ?_, hlse, hbe, fun st D hr hm => ?_⟩
    · unfold IsaWitness.Forms.Impl.LdstKit.spBad
      rw [show (Register.SEE.set StpOffset.form.seeIndex s0.regs).SP_EL0 = s0.regs.SP_EL0 from rfl,
        hsp, show (seeReset s).regs.SP_EL0 = s.regs.SP_EL0 from rfl, g.sp h31, Bool.and_false]
    · obtain ⟨-, -, hg⟩ := site_view hCL hS4 B.H reach g.sep hr hm
      have hspt : st.regs.SP_EL0 = (seeReset s).regs.SP_EL0 := by rw [hr]; exact hsp
      rw [IsaWitness.Release.Export.KitLdpPost.baseVal_congr x.Rn hg hspt, show pbytes2 32 = 8 by decide]
      have al : Mem.Store.isAligned (pairVa x s) 8 = true := g.al
      refine ⟨store_writeReady_af hCL hS4 B.H reach hr hm g.wr al (by decide) (pair := true)
        (fun _ => Or.inl rfl) g.low _ D, ?_, IsaWitness.Std.Mem.Store.inQuantity16_of_aligned (by decide) al⟩
      change Mem.Store.isAligned (pairVa x s) 4 = true
      unfold Mem.Store.isAligned at al ⊢
      simp only [beq_iff_eq] at al ⊢
      omega
  have arm := IsaWitness.Release.Export.CardMemArm.stpOffWArm (real := Rat) I₀ rfl (fun _ _ h => h) hS4 H w cf x enc sf ov
    IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor (fun t h => by
      obtain ⟨hb, hs, hl, _, hw⟩ := site t h
      exact ⟨hb, hs, hl, hw⟩)
  obtain ⟨t, cyc⟩ := IsaWitness.Release.Export.Walk.Ready.progress r g.nr arm
  obtain ⟨_, h1, h2⟩ := Step.cycle_hops B g.av cyc
  have cfg : ∀ q, cfgAt t q = cfgAt (seeReset s) q := by
    intro q
    rw [← IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset t q]
    exact (h2.2 q).trans (h1.2 q)
  have rd := CertiFFI.Card.Walk.Ready.line r (site := siteStpOffW w x) site
  obtain ⟨hp, hg, hs, hf, hb⟩ := stpOffWStepF I₀ rfl fullInventory
    (fun _ => w) (fun _ => siteStpOffW w x)
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    0 x s t cf enc sf ov (fun _ h => h) rd cyc g.sep g.na cfg
  obtain ⟨hv, he⟩ := stpOffWKeep I₀ rfl fullInventory
    (fun _ => w) (fun _ => siteStpOffW w x)
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    0 x s t cf enc sf ov (fun _ h => h) rd cyc
  have hfl := stpOffWFlags I₀ rfl fullInventory
    (fun _ => w) (fun _ => siteStpOffW w x)
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    0 x s t cf enc sf ov (fun _ h => h) rd cyc
  exact ⟨t, cyc.1, cyc.2.2.2, ⟨cyc, logged cyc.1, hv, he, hp, hg, hs, hf, hb⟩, hfl⟩

theorem stpOffHalfF {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : StpOffset.Fields)
    (cf : classifyForm w = some StpOffset.form) (enc : StpOffset.encode x = w)
    (sf : x.sf = 1#1) (ov : StpOffset.ovST x = false)
    (g : WriteHalfGuard s w x.Rn (pairVa x s) (pbytes2 64)) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      PairPost s t (pairVa x s) (pbytes2 64)
        (IsaWitness.Release.Export.KitStp.stpLE (storeData 64 x.Rt s.regs) (storeData 64 x.Rt2 s.regs)) ∧
      (t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
        t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V) := by
  obtain ⟨c, a, f, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have h16 : pbytes2 64 = 16 := by decide
  have hva : IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn (seeReset s).regs + StpOffset.offset x = pairVa x s := by
    unfold pairVa seeReset; rw [IsaWitness.Release.Export.KitLdpPost.baseVal_see]
  have site : siteStpOffHalf w x (seeReset s) :=
    siteStpOffHalf_of_view (inv := fullInventory) hCL hS4 w x B.H g.bt g.sep g.sp
      (fun i hi => by rw [hva]; exact g.wr i (by rw [h16]; exact hi))
      (fun i hi => by rw [hva]; exact g.normal i (by rw [h16]; exact hi))
      (by rw [hva]; simpa [h16] using g.al)
      (by rw [hva]; exact h16 ▸ g.low)
  have arm : IsaWitness.Release.Export.CardCycle.FormRunOkAt Rat fullInventory
      (seeReset s) w := by
    intro sF sX sExec drawn d cs hre hform
    have hshape := fun (d' : DecodedForm fullInventory) (hd' : classify fullInventory w = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
      case_transfer I₀ rfl (real := Rat) (fun _ _ h => h) _ Forms.LoadStore.StpOffset.data
        rfl w cf x enc
        (fun p => ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix
          Forms.LoadStore.StpOffset.form.seeIndex []
          (IsaWitness.Forms.Impl.EodCases.eodW b (IsaWitness.Release.Export.KitStp.stpOffProg x)))
        (IsaWitness.Release.Export.KitStp.stpOff_shape x sf ov Rat) d' hd' c' hc'
    obtain ⟨hb0, hsp0, hl0, -, hr0⟩ := site sX ⟨sF, drawn, hre⟩
    have runK : ∀ (d' : DecodedForm fullInventory) (hd' : classify fullInventory w = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases),
        ∃ t, (c'.prog Rat d'.fields).run sX = .ok () t ∧ t.regs.PSTATE.EL = 0#2 := by
      intro d' hd' c' hc'
      obtain ⟨st, t1, t, est, -, hPv, hok, -, hr⟩ :=
        IsaWitness.Release.Export.KitStp.stpOff_case_run x _ (hshape d' hd' c' hc') sX hb0 hsp0 hl0
          IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
          (fun st t => t.regs = st.regs)
          (fun st D h1 h2 => by
            obtain ⟨hW, hal2⟩ := hr0 st D h1 h2
            obtain ⟨t', hrun, hpost⟩ := IsaWitness.Release.Export.KitStore.writePCallHalf_post hW rfl rfl hal2
              (IsaWitness.Release.Export.KitStp.stpData x.Rt x.Rt2 st.regs)
            refine ⟨t', ?_, (hpost.1 : t'.regs = st.regs)⟩
            rw [← h1]
            exact hrun)
      refine ⟨t, hok, ?_⟩
      rw [hr, (IsaWitness.Release.Export.KitStp.stpRegs_frame _ _ _ _).2.2, hPv, est]
      exact IsaWitness.Release.Export.CardMemArm.reach_el0 hS4 H hre
    obtain ⟨hcs, _, harm⟩ := hform
    rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
    · exact runK d hd cs hcs
    · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
      rw [hok] at herr
      cases herr
  obtain ⟨t, cyc⟩ := IsaWitness.Release.Export.Walk.Ready.progress r g.nr arm
  obtain ⟨_, h1, h2⟩ := Step.cycle_hops B g.av cyc
  have cfg : ∀ q, cfgAt t q = cfgAt (seeReset s) q := by
    intro q
    rw [← IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset t q]
    exact (h2.2 q).trans (h1.2 q)
  have rd := CertiFFI.Card.Walk.Ready.line r (site := siteStpOffHalf w x) site
  obtain ⟨hp, hg, hs, hf, hb⟩ := stpOffHalfStepF I₀ rfl fullInventory
    (fun _ => w) (fun _ => siteStpOffHalf w x)
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    0 x s t cf enc sf ov (fun _ h => h) rd cyc g.sep g.na cfg
  obtain ⟨hv, he⟩ := stpOffHalfKeep I₀ rfl fullInventory
    (fun _ => w) (fun _ => siteStpOffHalf w x)
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    0 x s t cf enc sf ov (fun _ h => h) rd cyc
  have hfl := stpOffHalfFlags I₀ rfl fullInventory
    (fun _ => w) (fun _ => siteStpOffHalf w x)
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    0 x s t cf enc sf ov (fun _ h => h) rd cyc
  exact ⟨t, cyc.1, cyc.2.2.2, ⟨cyc, logged cyc.1, hv, he, hp, hg, hs, hf, hb⟩, hfl⟩

theorem stpOffWHalfF {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : StpOffset.Fields)
    (cf : classifyForm w = some StpOffset.form) (enc : StpOffset.encode x = w)
    (sf : x.sf = 0#1) (ov : StpOffset.ovST x = false)
    (g : WriteHalfGuard s w x.Rn (pairVa x s) (pbytes2 32)) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      PairPost s t (pairVa x s) (pbytes2 32)
        (IsaWitness.Release.Export.KitStp.stpLEW (storeData 32 x.Rt s.regs) (storeData 32 x.Rt2 s.regs)) ∧
      (t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
        t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V) := by
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨c, a, f, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have h8 : pbytes2 32 = 8 := by decide
  have hva : IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn (seeReset s).regs + StpOffset.offset x = pairVa x s := by
    unfold pairVa seeReset; rw [IsaWitness.Release.Export.KitLdpPost.baseVal_see]
  have site : Pair32.siteStpOffWHalf w x (seeReset s) := by
    rintro s0 ⟨sF, drawn, reach⟩
    have hsp := (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp B.H) reach).2.2.2.1
    obtain ⟨-, -, -, hbe, hlse⟩ := site_mem StpOffset.form.seeIndex B.H reach
    refine ⟨site_bti hS4 _ B.H reach g.bt, fun h31 => ?_, hlse, hbe, fun st D hr hm => ?_⟩
    · unfold IsaWitness.Forms.Impl.LdstKit.spBad
      rw [show (Register.SEE.set StpOffset.form.seeIndex s0.regs).SP_EL0 = s0.regs.SP_EL0 from rfl,
        hsp, show (seeReset s).regs.SP_EL0 = s.regs.SP_EL0 from rfl, g.sp h31, Bool.and_false]
    · obtain ⟨-, -, hg⟩ := site_view hCL hS4 B.H reach g.sep hr hm
      have hspt : st.regs.SP_EL0 = (seeReset s).regs.SP_EL0 := by rw [hr]; exact hsp
      rw [IsaWitness.Release.Export.KitLdpPost.baseVal_congr x.Rn hg hspt, h8]
      refine ⟨store_writeReady_normal_af hCL hS4 B.H reach hr hm
        (fun i hi => by rw [hva]; exact g.wr i (by rw [h8]; exact hi))
        (fun i hi => IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_site hCL hS4 B.H reach hr hm (by rw [hva]; exact g.normal i (by rw [h8]; exact hi)))
        (by decide) (pair := true) (fun _ => Or.inl rfl) (by rw [hva]; exact h8 ▸ g.low) _ D, ?_⟩
      rw [hva]; simpa [h8] using g.al
  have arm : IsaWitness.Release.Export.CardCycle.FormRunOkAt Rat fullInventory
      (seeReset s) w := by
    intro sF sX sExec drawn d cs hre hform
    have hshape := fun (d' : DecodedForm fullInventory) (hd' : classify fullInventory w = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
      case_transfer I₀ rfl (real := Rat) (fun _ _ h => h) _ Forms.LoadStore.StpOffset.data
        rfl w cf x enc
        (fun p => ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix
          Forms.LoadStore.StpOffset.form.seeIndex []
          (IsaWitness.Forms.Impl.EodCases.eodW b (IsaWitness.Release.Export.KitStp.stpOffWProg x)))
        (IsaWitness.Release.Export.KitStp.stpOffW_shape x sf ov Rat) d' hd' c' hc'
    obtain ⟨hb0, hsp0, hl0, -, hr0⟩ := site sX ⟨sF, drawn, hre⟩
    have runK : ∀ (d' : DecodedForm fullInventory) (hd' : classify fullInventory w = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases),
        ∃ t, (c'.prog Rat d'.fields).run sX = .ok () t ∧ t.regs.PSTATE.EL = 0#2 := by
      intro d' hd' c' hc'
      obtain ⟨st, t1, t, est, -, hPv, hok, -, hr⟩ :=
        IsaWitness.Release.Export.KitStp.stpOffW_case_run x _ (hshape d' hd' c' hc') sX hb0 hsp0 hl0
          IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
          (fun st t => t.regs = st.regs)
          (fun st D h1 h2 => by
            obtain ⟨hW, hal2⟩ := hr0 st D h1 h2
            obtain ⟨t', hrun, hpost⟩ := IsaWitness.Release.Export.KitStore.writePCallHalf_post hW rfl rfl hal2
              (IsaWitness.Release.Export.KitStp.stpDataW x.Rt x.Rt2 st.regs)
            refine ⟨t', ?_, (hpost.1 : t'.regs = st.regs)⟩
            rw [← h1]
            exact hrun)
      refine ⟨t, hok, ?_⟩
      rw [hr, (IsaWitness.Release.Export.KitStp.stpRegs_frame _ _ _ _).2.2, hPv, est]
      exact IsaWitness.Release.Export.CardMemArm.reach_el0 hS4 H hre
    obtain ⟨hcs, _, harm⟩ := hform
    rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
    · exact runK d hd cs hcs
    · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
      rw [hok] at herr
      cases herr
  obtain ⟨t, cyc⟩ := IsaWitness.Release.Export.Walk.Ready.progress r g.nr arm
  obtain ⟨_, h1, h2⟩ := Step.cycle_hops B g.av cyc
  have cfg : ∀ q, cfgAt t q = cfgAt (seeReset s) q := by
    intro q
    rw [← IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset t q]
    exact (h2.2 q).trans (h1.2 q)
  have rd := CertiFFI.Card.Walk.Ready.line r (site := Pair32.siteStpOffWHalf w x) site
  obtain ⟨hp, hg, hs, hf, hb⟩ := Pair32.stpOffWHalfStepF I₀ rfl fullInventory
    (fun _ => w) (fun _ => Pair32.siteStpOffWHalf w x)
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    0 x s t cf enc sf ov (fun _ h => h) rd cyc g.sep g.na cfg
  obtain ⟨hv, he⟩ := Pair32.stpOffWHalfKeep I₀ rfl fullInventory
    (fun _ => w) (fun _ => Pair32.siteStpOffWHalf w x)
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    0 x s t cf enc sf ov (fun _ h => h) rd cyc
  have hfl := Pair32.stpOffWHalfFlags I₀ rfl fullInventory
    (fun _ => w) (fun _ => Pair32.siteStpOffWHalf w x)
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    0 x s t cf enc sf ov (fun _ h => h) rd cyc
  exact ⟨t, cyc.1, cyc.2.2.2, ⟨cyc, logged cyc.1, hv, he, hp, hg, hs, hf, hb⟩, hfl⟩

end CertiFFI.Card.Walk
end
