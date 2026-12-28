/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunWalkStorePost
public import CertiFFI.Card.Walk.Site.Sites
public import CertiFFI.Card.Walk.WriteU
public import IsaWitness.Release.Export.CardMemArmWb
import CertiFFI.Card.Bridge.Release.Export.UserSveReached
public import CertiFFI.Card.Walk.StpPre
public import CertiFFI.Card.Walk.Site.Sites2
public import CertiFFI.Card.Walk.Site.Store
public import CertiFFI.Card.Walk.Site.Load
public import CertiFFI.Card.Walk.Site.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

open IsaWitness.Release.Export.KitLoadPost (accessAt)
open IsaWitness.Release.Export.KitMem (PlannedWritePost)
open IsaWitness.Release.Export.KitStore (storeData_congr)
open IsaWitness.Release.Export.KitStorePost (baseRegs storeWbProg)
open IsaWitness.Release.Export.SvebM1b (ExtraKept extraKept_of_endAgree extraKept_of_prefix extraKept_see extraKept_trans extraKept_writeX64 gpr_of_projRegs hfw_of_fetch kit_hend_of see_gpr site_bti userKept_of_endAgree)
open IsaWitness.Release.Export.Walk (BranchOk baseRegs_pstate)
open IsaWitness.Release.Export.Walk.Site (baseVal_proj)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.KitLdpPost (baseVal)
open IsaWitness.Release.Export.KitMem (InFoot)
open IsaWitness.Release.Export.SvebM1b (canon_eq_full reachFetchHyp reach_regs site_view)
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
open Forms.LoadStore IsaWitness.Release.Export.KitStore KitMem
open CertiFFI.Card.Walk.Site
open IsaWitness.Forms.Impl.LdstKit (dbytes storeData)
local instance : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts :=
  IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StoreLocal_Facts

open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open CertiFFI.Card.Rules.Release.Export.LineCert
open IsaWitness.Release.Export
open IsaWitness.Release.Export.KitLdpPost (baseVal)
open IsaWitness.Release.Export.KitLoadPost (accessAt)
open IsaWitness.Release.Export.KitStorePost (storeWbProg baseRegs)

/-- `baseRegs` keeps the vector registers and `ExtraKept`. -/
theorem baseRegs_keep (Rn : BitVec 5) (a : BitVec 64) (r : Regs) :
    (baseRegs Rn a r)._Z = r._Z ∧ ExtraKept r (baseRegs Rn a r) := by
  have key : (if Rn.toNat = 31 then { r with SP_EL0 := a }
      else IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rn a r)._Z = r._Z ∧
      ExtraKept r (if Rn.toNat = 31 then { r with SP_EL0 := a }
      else IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rn a r) := by
    by_cases hR : Rn.toNat = 31
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hR)]
      exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hR)]
      exact ⟨Step.wx_Z _ _ _, extraKept_writeX64 _ _ _⟩
  exact Step.spe_keep r _ key

/-- One cycle of a single store with base writeback: the `n` bytes `v` are
at `va` in the EL0 view and every other low byte is kept; the base (`SP_EL0`
for `Rn = 31`, else `X[Rn]`) becomes `a` and no other GPR changes; PC + 4;
flags, vector registers and the extra registers kept. -/
structure WriteWbPost (s t : State) (Rn : BitVec 5) (va : BitVec 64) (n : Nat)
    (v : BitVec (n * 8)) (a : BitVec 64) : Prop where
  cycle : UserCycle Rat fullInventory s t
  log : Logged s t
  vec : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128
  extra : ExtraKept s.regs t.regs
  pc : t.regs._PC = s.regs._PC + 4#64
  gpr : t.regs.gpr = if Rn.toNat = 31 then s.regs.gpr else s.regs.gpr.setIfInBounds Rn.toNat a
  sp : t.regs.SP_EL0 = if Rn.toNat = 31 then a else s.regs.SP_EL0
  flags : t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V
  frame : ∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot va n q →
    el0ReadByte? t q = el0ReadByte? (seeReset s) q
  bytes : ∀ j < n, el0ReadByte? t (va + BitVec.ofNat 64 j) = some (v.extractLsb' (8 * j) 8)

/-- **A single store with base writeback, one line.** Every form whose cases
are `storeWbProg` (post-index or pre-index, no writeback overlap). The data
is the entry value of `Rt` (`Rt = 31` stores zero). -/
theorem storeWb {s : State} {pc : BitVec 64} {w : BitVec 32} (r : Ready s pc w)
    {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f) (x : D.Fields) (hx : D.encode x = w)
    (see : Int) (ks : List Nat) (l1 l2 dsz : Nat) (Rn Rt : BitVec 5)
    (off : BitVec 64) (post tc : Bool)
    (hshape : ∀ c ∈ D.cases, ∃ b : Bool, c.prog Rat x =
      IsaWitness.Forms.Impl.BtiStep.decodePrefix see ks
        (IsaWitness.Forms.Impl.EodCases.eodW b (storeWbProg l1 l2 dsz Rn Rt off post tc)))
    (g : WriteGuard s w Rn (accessAt post (baseVal Rn s.regs) off) (dbytes dsz)) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      WriteWbPost s t Rn (accessAt post (baseVal Rn s.regs) off) (dbytes dsz)
        (Sail.BitVec.castWidth (storeData dsz Rt s.regs)) (baseVal Rn s.regs + off) := by
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨c, a, F, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have sep := g.sep
  have site : ∀ s0 : State, (∃ sF drawn, ReachExec (seeReset s) sF s0 drawn w) →
      btiFault { s0 with regs := Register.SEE.set see s0.regs } = false ∧
      (Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set see s0.regs) =
        false) ∧
      ∀ (st : State) (Dc : AccessDescriptor),
        st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.WriteReady st (accessAt post (baseVal Rn st.regs) off)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false tc Dc st.regs)
          (dbytes dsz) false false ∧
        IsaWitness.Std.Mem.Store.isAligned (accessAt post (baseVal Rn st.regs) off)
          (dbytes dsz) = true := by
    have hspA : Rn.toNat = 31 →
      ((seeReset s).regs.SP_EL0 != Align_bits (seeReset s).regs.SP_EL0 16) = false := g.sp
    have hbt : BranchOk (seeReset s) := g.bt
    have hw : ∀ i < dbytes dsz, (el0Write? (seeReset s)
        (accessAt post (baseVal Rn (seeReset s).regs) off + BitVec.ofNat 64 i)).isSome := g.wr
    have hal : IsaWitness.Std.Mem.Store.isAligned
        (accessAt post (baseVal Rn (seeReset s).regs) off) (dbytes dsz) = true := g.al
    have hlow : (accessAt post (baseVal Rn (seeReset s).regs) off).toNat + dbytes dsz ≤ 2 ^ 55 :=
      g.low
    rintro s0 ⟨sF, drawn, reach⟩
    have hsp : s0.regs.SP_EL0 = (seeReset s).regs.SP_EL0 :=
      (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) reach).2.2.2.1
    refine ⟨site_bti hS4 _ H reach hbt, fun h31 => ?_, fun st Dc hr hm => ?_⟩
    · unfold IsaWitness.Forms.Impl.LdstKit.spBad
      rw [show (Register.SEE.set see s0.regs).SP_EL0 = s0.regs.SP_EL0 from rfl, hsp, hspA h31,
        Bool.and_false]
    · obtain ⟨-, -, hg⟩ := site_view hCL hS4 H reach sep hr hm
      have hspt : st.regs.SP_EL0 = (seeReset s).regs.SP_EL0 := by rw [hr]; exact hsp
      rw [IsaWitness.Release.Export.KitLdpPost.baseVal_congr Rn hg hspt]
      exact ⟨WriteReadyViewAF.store_writeReady_af hCL hS4 H reach hr hm hw hal g.size
        (pair := false) (fun h => absurd h (by decide)) hlow tc Dc, hal⟩
  have arm := IsaWitness.Release.Export.CardMemArm.storeWbArm (real := Rat) I₀ rfl (fun _ _ h => h) hS4 H w D hdata hcf x hx
    see ks l1 l2 dsz Rn Rt off post tc hshape
    IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor site
  obtain ⟨t, cyc⟩ := IsaWitness.Release.Export.Walk.Ready.progress r g.nr arm
  obtain ⟨_, h1, h2⟩ := Step.cycle_hops B g.av cyc
  have hcfg : ∀ q, cfgAt t q = cfgAt (seeReset s) q := by
    intro q
    rw [← IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset t q]
    exact (h2.2 q).trans (h1.2 q)
  have hend := kit_hend_of (w := w) H B.hcs B.hWR B.hRS cyc.1
  have hf := hfw_of_fetch B.hfetch
  obtain ⟨_, _, _, _, hpc, hg, hsp⟩ :=
    IsaWitness.Release.Export.KitStorePost.storeWb_gpr I₀ rfl
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    H cyc r.el _ hf D hdata hcf x hx see ks l1 l2 dsz Rn Rt off post tc hshape
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor site hend
  obtain ⟨sExec, st, t1, sMid, ⟨sF, drawn, reach⟩, hp, est, mst, ⟨hPW, hps⟩, hmm, hmr, he, ha⟩ :=
    IsaWitness.Release.Export.KitStorePost.storeWb_instr I₀ rfl
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
    H cyc w hf D hdata hcf x hx see ks l1 l2 dsz Rn Rt off post tc hshape
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
      (fun st t => PlannedWritePost st (accessAt post (baseVal Rn st.regs) off) (dbytes dsz)
          (Sail.BitVec.castWidth (storeData dsz Rt st.regs)) t ∧
        st.regs.PSTATE = s.regs.PSTATE)
      (fun s0 hr => ⟨(site s0 hr).1, (site s0 hr).2.1, fun st Dc e m => by
        obtain ⟨hW, hal⟩ := (site s0 hr).2.2 st Dc e m
        obtain ⟨t', hrun, hpost⟩ := IsaWitness.Release.Export.KitStore.writeCall_post hW rfl rfl hal
          (Sail.BitVec.castWidth (storeData dsz Rt st.regs))
        obtain ⟨_, _, hre⟩ := hr
        refine ⟨t', ?_, hpost, by rw [e]; exact (reach_regs hS4 H hre).2.2⟩
        rw [← e]
        exact hrun⟩)
      InstrFrame.endFp hend
  have hva : accessAt post (baseVal Rn st.regs) off = accessAt post (baseVal Rn s.regs) off := by
    rw [est, IsaWitness.Release.Export.KitLdpPost.baseVal_see, baseVal_proj hp]
    rfl
  have hdat : storeData dsz Rt st.regs = storeData dsz Rt s.regs := by
    apply storeData_congr
    rw [est, see_gpr, gpr_of_projRegs hp]
    rfl
  rw [hva, hdat] at hPW
  obtain ⟨fr, rb⟩ := bytes_of_store hCL hS4 H reach sep est mst hPW g.na
    (he.memPreserved.trans hmm) hcfg
  have ha' : ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) →
      Agree [l] (baseRegs Rn (baseVal Rn (Register.SEE.set see sExec.regs) + off) t1.regs)
        t.regs := fun l hl => hmr ▸ ha l hl
  have fl := IsaWitness.Release.Export.KitL1.nzcv_of_endAgree ha'
  rw [baseRegs_pstate, hPW.1, hps] at fl
  have hU := userKept_of_endAgree (fun l hl => ha' l hl)
  have hX := extraKept_of_endAgree (fun l hl => ha' l hl)
  have hk := baseRegs_keep Rn (baseVal Rn (Register.SEE.set see sExec.regs) + off) t1.regs
  have hPx : sExec.regs.PSTATE = (seeReset s).regs.PSTATE := by rw [est] at hps; exact hps
  refine ⟨t, cyc.1, cyc.2.2.2, cyc, logged cyc.1, fun i => ?_, ?_, hpc, hg, hsp, fl, fr, rb⟩
  · rw [hU.2.2.2.2.2.2 i, hk.1, hPW.1, est]
    exact congrFun (congrArg UserRegs.vlow hp) i
  · refine extraKept_trans (⟨rfl, rfl, rfl, rfl, rfl⟩ : ExtraKept s.regs (seeReset s).regs) ?_
    refine extraKept_trans (extraKept_of_prefix hp hPx) ?_
    refine extraKept_trans (extraKept_see see _) ?_
    rw [← est, ← hPW.1]
    exact extraKept_trans hk.2 hX

/-- **`strb Wt, [Xn|SP], #imm`** (post-index, no writeback overlap), one line:
the low byte of `X[Rt]` (zero for `Rt = 31`) is written at the base, then the
base advances by the offset. -/
theorem strbPost {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : StrbImmPost.Fields)
    (cf : classifyForm w = some StrbImmPost.form) (enc : StrbImmPost.encode x = w)
    (hov : StrbImmPost.overlap x = false)
    (g : WriteGuard s w x.Rn (baseVal x.Rn s.regs) (dbytes 8)) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      WriteWbPost s t x.Rn (baseVal x.Rn s.regs) (dbytes 8)
        (Sail.BitVec.castWidth (storeData 8 x.Rt s.regs))
        (baseVal x.Rn s.regs + StrbImmPost.offset x) :=
  storeWb r StrbImmPost.data rfl cf x enc StrbImmPost.form.seeIndex [4528, 4529, 4530] 4463 4464
    8 x.Rn x.Rt (StrbImmPost.offset x) true true
    (IsaWitness.Release.Export.KitStorePost.strbPost_shape x hov Rat) g

end CertiFFI.Card.Walk
end
