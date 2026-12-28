/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.WriteU
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.LdrRegOff
public import IsaWitness.Release.Export.KitStoreUGpr
public import IsaWitness.Release.Export.KitStoreFrame
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Bytes
public import IsaWitness.Release.Export.KitBranchFrame
import CertiFFI.Card.Bridge.Release.Export.UserSveReached
public import CertiFFI.Card.Walk.Straight
public import CertiFFI.Card.Walk.Site.Sites2
public import CertiFFI.Card.Walk.Site.Store
public import CertiFFI.Card.Walk.Site.Load
public import CertiFFI.Card.Walk.Site.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

open IsaWitness.Release.Export.KitLdpPost (baseVal_congr)
open IsaWitness.Release.Export.KitMem (PlannedWritePost)
open IsaWitness.Release.Export.KitStore (storeData_congr storeRegs storeRegs_gpr storeVAB writeCall_post)
open IsaWitness.Release.Export.SvebM1b (UserKeptV1 btiShape_run extraKept_see gpr_of_endAgree gpr_of_projRegs run_call speGPR_frame userKeptV1_trans userKept_see)
open IsaWitness.Release.Export.SvebM1b (BtiShape)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.KitLdpPost (baseVal)
open IsaWitness.Release.Export.KitMem (InFoot)
open IsaWitness.Release.Export.SvebM1b (reachFetchHyp run_bump run_choose run_peek run_setRegs run_skip run_test site_view)
open IsaWitness.Release.Export.Walk (AtExec)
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
set_option maxHeartbeats 400000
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
open Forms.LoadStore KitLoad IsaWitness.Release.Export.KitLdpPost IsaWitness.Release.Export.KitStore KitMem
open IsaWitness.Forms.Impl.LdstKit (dbytes loadVal storeData)
open IsaWitness.Std.Mem.Store
open CertiFFI.Card.Walk.Site

private theorem storeRegs_frame (r : Regs) :
    (storeRegs r)._PC = r._PC ∧
      Register.__BranchTaken.get (storeRegs r) = Register.__BranchTaken.get r ∧
      (storeRegs r).PSTATE = r.PSTATE := by
  unfold storeRegs
  split
  · exact speGPR_frame r
  · exact ⟨rfl, rfl, rfl⟩

/-- Post-state of an unscaled store before end-of-cycle framing. -/
structure Stored (s : State) (va : BitVec 64) (n : Nat) (v : BitVec (n * 8))
    (a b : State) : Prop where
  kept : UserKeptV1 a.regs b.regs
  gpr : b.regs.gpr = a.regs.gpr
  post : ∀ (t : State), b.mem = t.mem → (∀ q, cfgAt t q = cfgAt (seeReset s) q) →
    (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot va n q →
      el0ReadByte? t q = el0ReadByte? (seeReset s) q) ∧
    (∀ j < n, el0ReadByte? t (va + BitVec.ofNat 64 j) = some (v.extractLsb' (8 * j) 8))

/-- Register offsets check tags even for an SP base. Unscaled stores select by Rn. -/
private theorem storeRunWithTag (tc : Bool) (dsz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64)
    (s : State) (hsp : Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad s.regs = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : State → State → Prop)
    (hcall : ∀ (st : State) (Dc : AccessDescriptor), st.regs = s.regs → st.mem = s.mem →
      ∃ t, (Call.mem (Mem.Call.write (IsaWitness.Release.Export.KitLdpPost.baseVal Rn s.regs + off)
          (IsaWitness.Forms.Impl.LdstKit.dbytes dsz)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false tc Dc
              s.regs)
          (Sail.BitVec.castWidth (m := IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8) (IsaWitness.Forms.Impl.LdstKit.storeData dsz Rt s.regs)))).run st =
          .ok () t ∧ P st t)
    (site₁ : Nat := 4614) (site₂ : Nat := 4615) :
    ∃ st t1 t, st.regs = s.regs ∧ st.mem = s.mem ∧ P st t1 ∧
      (IsaWitness.Forms.Impl.LdstKit.storeProg site₁ site₂ dsz Rn Rt off false false false false tc).run s = .ok () t ∧
      t.mem = t1.mem ∧
      t.regs = storeRegs t1.regs := by
  obtain ⟨s1, h1, r1, m1⟩ := run_bump site₁ s
  obtain ⟨s2, h2, r2, m2⟩ := run_bump site₂ s1
  obtain ⟨D, s3, h3, r3, m3⟩ := run_choose 769 _ hpure s2
  obtain ⟨s4, h4, r4, m4⟩ := run_skip IsaWitness.Forms.Impl.Mem.accSites s3
  have e4 : s4.regs = s.regs := by rw [r4, r3, r2, r1]
  have f4 : s4.mem = s.mem := by rw [m4, m3, m2, m1]
  obtain ⟨s5, h5, r5, m5⟩ := IsaWitness.Release.Export.KitLdpPost.run_baseProg Rn s4 (fun h => by rw [e4]; exact hsp h)
  obtain ⟨t1, hc, hP⟩ := hcall s5 D (r5.trans e4) (m5.trans f4)
  refine ⟨s5, t1, { t1 with regs := storeRegs t1.regs }, r5.trans e4, m5.trans f4, hP, ?_, rfl, rfl⟩
  unfold IsaWitness.Forms.Impl.LdstKit.storeProg
  rw [h1, h2]
  unfold IsaWitness.Forms.Impl.Mem.accGPRProg
  rw [h3, h4, run_peek]
  rw [h5]
  have e5 : s5.regs = s.regs := r5.trans e4
  unfold IsaWitness.Forms.Impl.LdstKit.storeDataProg
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [run_peek, run_call _ _ _ () t1 (by rw [e4, e5]; exact hc)]
  simp only [IsaWitness.Forms.Impl.LdstKit.wbTail, Bool.false_eq_true, ↓reduceIte]
  unfold IsaWitness.Forms.Impl.LdstKit.speTail
  rw [run_test]
  split
  · rename_i hs
    rw [run_setRegs]
    simp only [storeRegs] at hs ⊢
    simp only [hs, ↓reduceIte]
    rfl
  · rename_i hs
    simp only [storeRegs] at hs ⊢
    simp only [Bool.not_eq_true] at hs
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    rfl

theorem unscaledStoreRun (dsz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64)
    (s : State) (hsp : Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad s.regs = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : State → State → Prop)
    (hcall : ∀ (st : State) (Dc : AccessDescriptor), st.regs = s.regs → st.mem = s.mem →
      ∃ t, (Call.mem (Mem.Call.write (IsaWitness.Release.Export.KitLdpPost.baseVal Rn s.regs + off)
          (IsaWitness.Forms.Impl.LdstKit.dbytes dsz)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false (Rn.toNat != 31) Dc
              s.regs)
          (Sail.BitVec.castWidth (m := IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8) (IsaWitness.Forms.Impl.LdstKit.storeData dsz Rt s.regs)))).run st =
          .ok () t ∧ P st t)
    (site₁ : Nat := 4614) (site₂ : Nat := 4615) :
    ∃ st t1 t, st.regs = s.regs ∧ st.mem = s.mem ∧ P st t1 ∧
      (IsaWitness.Forms.Impl.LdstKit.storeProg site₁ site₂ dsz Rn Rt off false false false false (Rn.toNat != 31)).run s = .ok () t ∧
      t.mem = t1.mem ∧
      t.regs = storeRegs t1.regs :=
  storeRunWithTag (Rn.toNat != 31) dsz Rn Rt off s hsp hpure P hcall site₁ site₂

/-- Decode and evaluate the offset before using the common store without writeback. -/
private theorem storeNoWriteback {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (cf : classifyForm w = some f) (x : D.Fields) (enc : D.encode x = w)
    (see : Int) (ks : List Nat) (sz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64)
    (tc : Bool) (site₁ site₂ : Nat) (body : Prog)
    (shape : ∀ k ∈ D.cases, BtiShape see ks body (k.prog Rat x))
    (prepareOffset : ∀ a : State, a.regs.gpr = s.regs.gpr →
      ∃ z : State, body.run a =
        (IsaWitness.Forms.Impl.LdstKit.storeProg site₁ site₂ sz Rn Rt off false false false false tc).run z ∧
        z.regs = a.regs ∧ z.mem = a.mem)
    (g : WriteGuard s w Rn (storeVAB Rn off s.regs) (dbytes sz)) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      WritePost s t (storeVAB Rn off s.regs) (dbytes sz)
        (Sail.BitVec.castWidth (storeData sz Rt s.regs)) := by
  obtain ⟨c, acc, F, B⟩ := r.start
  have H := B.H
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  let va := storeVAB Rn off s.regs
  let dat : BitVec (dbytes sz * 8) := Sail.BitVec.castWidth (storeData sz Rt s.regs)
  have site := siteStoreUB_of_view (inv := fullInventory) (hCL := hCL) (hS4 := hS4)
    w see sz Rn off H g.bt g.sep g.sp g.wr g.al g.size g.low
  have go : ∀ a, AtExec s w a → ∀ p, BtiShape see ks body p →
      ∃ b, p.run a = .ok () b ∧ Mid (Stored s va (dbytes sz) dat) a b := by
    intro a hr p hp
    obtain ⟨hb, hsp, -⟩ := site a hr
    obtain ⟨u, hu, eu, mu⟩ := btiShape_run _ _ _ _ hp a (fun t e => by
      unfold btiFault at hb ⊢
      rw [e]; exact hb)
    obtain ⟨sf, draw, reach⟩ := hr
    obtain ⟨-, -, hu_gpr⟩ := site_view hCL hS4 H reach g.sep (st := u) eu mu
    obtain ⟨z, hz, rz, zm⟩ := prepareOffset u hu_gpr
    have ez := rz.trans eu
    have mz := zm.trans mu
    have hz_gpr : z.regs.gpr = (seeReset s).regs.gpr := by rw [rz]; exact hu_gpr
    have ha_sp : a.regs.SP_EL0 = (seeReset s).regs.SP_EL0 :=
      (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) reach).2.2.2.1
    have hz_sp : z.regs.SP_EL0 = (seeReset s).regs.SP_EL0 := by rw [ez]; exact ha_sp
    have hva_z : baseVal Rn z.regs + off = va :=
      congrArg (· + off) (baseVal_congr Rn hz_gpr hz_sp)
    have hdat_z : storeData sz Rt z.regs = storeData sz Rt s.regs :=
      storeData_congr sz Rt hz_gpr
    obtain ⟨st, t1, b, est, mst, hPW, hok, hmem, hreg⟩ :=
      storeRunWithTag tc sz Rn Rt off z (fun h => by rw [ez]; exact hsp h)
        IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
        (fun st t => PlannedWritePost st va (dbytes sz) dat t)
        (fun st Dc e m => by
          haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
            IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
          have ready := WriteReadyViewAF.store_writeReady_af hCL hS4 H reach (e.trans ez)
            (m.trans mz) g.wr g.al g.size (pair := false)
            (fun h => absurd h (by decide)) g.low tc Dc
          have hval : storeVAB Rn off st.regs = va := by
            show baseVal Rn st.regs + off = va
            rw [e]; exact hva_z
          have hal : Mem.Store.isAligned (storeVAB Rn off st.regs) (dbytes sz) = true := by
            rw [hval]; exact g.al
          rw [← show storeVAB Rn off st.regs = storeVAB Rn off s.regs from hval] at ready
          obtain ⟨t', hrun, hpost⟩ := writeCall_post ready rfl rfl hal dat
          refine ⟨t', ?_, hval ▸ hpost⟩
          have e1 : baseVal Rn z.regs + off = storeVAB Rn off st.regs := hva_z.trans hval.symm
          have e3 : Sail.BitVec.castWidth (m := dbytes sz * 8) (storeData sz Rt z.regs) = dat := by
            simp only [dat, hdat_z]
          rw [e1, e3, ← e]
          exact hrun) site₁ site₂
    rw [hPW.1, est, ez] at hreg
    obtain ⟨ep, eb, es⟩ := storeRegs_frame (Register.SEE.set see a.regs)
    refine ⟨b, hu.trans (hz.trans hok), ?_⟩
    constructor
    · rw [hreg]; exact ep
    · rw [hreg]; exact eb
    · rw [hreg]; exact es
    · refine ⟨?_, ?_, fun t hmt hcfg => ?_⟩
      · rw [hreg]
        exact userKeptV1_trans ⟨userKept_see _ _, extraKept_see _ _⟩ (IsaWitness.Release.Export.KitStp.storeRegs_userV1 _)
      · rw [hreg, storeRegs_gpr]; rfl
      · exact Step.bytes_of_store hCL hS4 H reach g.sep (est.trans ez) (mst.trans mz) hPW g.na
          (hmt.symm.trans hmem) hcfg
  obtain ⟨t, cyc, a, b, f, post⟩ := straight r g.nr g.av D hdata cf x enc _ shape
    (Stored s va (dbytes sz) dat) go
  have hk := IsaWitness.Release.Export.KitBranch.userKeptV1_cycle f.proj f.ps r.el post.kept f.agree
  have hg : a.regs.gpr = s.regs.gpr := gpr_of_projRegs f.proj
  have hgb : t.regs.gpr = s.regs.gpr := by rw [gpr_of_endAgree f.agree, post.gpr, hg]
  obtain ⟨fr, rb⟩ := post.post t f.mem.symm f.cfg
  exact ⟨t, cyc.1, cyc.2.2.2, cyc, logged cyc.1, hk, f.pc, hgb, fr, rb⟩

private theorem unscaledStore {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (cf : classifyForm w = some f) (x : D.Fields) (enc : D.encode x = w)
    (see : Int) (ks : List Nat) (sz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64)
    (shape : ∀ k ∈ D.cases,
      BtiShape see ks
        (IsaWitness.Forms.Impl.LdstKit.storeProg 4614 4615 sz Rn Rt off
          false false false false (Rn.toNat != 31))
        (k.prog Rat x))
    (g : WriteGuard s w Rn (storeVAB Rn off s.regs) (dbytes sz)) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      WritePost s t (storeVAB Rn off s.regs) (dbytes sz)
        (Sail.BitVec.castWidth (storeData sz Rt s.regs)) := by
  exact storeNoWriteback r D hdata cf x enc see ks sz Rn Rt off (Rn.toNat != 31) 4614 4615 _ shape
    (fun a _ => ⟨a, rfl, rfl, rfl⟩) g

/-- The memory offset is computed from the original index, including ZR. -/
def indexOffset (rm : BitVec 5) (opt : BitVec 3) (shift : Nat)
    (g : Vector (BitVec 64) 31) : BitVec 64 :=
  IsaWitness.Forms.Impl.Forms.AddSubExtend.regValue (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind opt) shift (IsaWitness.Release.Export.KitL1.rd64G rm g)

private theorem prepareStoreOffset (sz : Nat) (rn rt rm : BitVec 5) (opt : BitVec 3)
    (shift : Nat) (a : State) (g : Vector (BitVec 64) 31) (ha : a.regs.gpr = g) :
    ∃ z : State, (LdstKit.regStoreProg sz rn rt rm (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind opt) shift).run a =
      (IsaWitness.Forms.Impl.LdstKit.storeProg 4546 4547 sz rn rt (indexOffset rm opt shift g)
        false false false false true).run z ∧ z.regs = a.regs ∧ z.mem = a.mem := by
  obtain ⟨z, run, regs, mem⟩ := IsaWitness.Release.Export.KitLoad.bumps_run IsaWitness.Forms.Impl.Forms.AddSubExtend.extendSites a
  refine ⟨z, ?_, regs, mem⟩
  unfold LdstKit.regStoreProg
  rw [run_peek, run, ← ha]
  rfl

theorem strbRegExt {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : StrbReg.Fields) (cf : classifyForm w = some StrbReg.form)
    (enc : StrbReg.encode x = w) (opt : x.opt.getLsbD 1 = true)
    (g : WriteGuard s w x.Rn (storeVAB x.Rn (indexOffset x.Rm x.opt (StrbReg.shiftOf x) s.regs.gpr) s.regs) (dbytes (StrbReg.dsz x))) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      WritePost s t (storeVAB x.Rn (indexOffset x.Rm x.opt (StrbReg.shiftOf x) s.regs.gpr) s.regs) (dbytes (StrbReg.dsz x))
        (Sail.BitVec.castWidth (storeData (StrbReg.dsz x) x.Rt s.regs)) := by
  let body := LdstKit.regStoreProg (StrbReg.dsz x) x.Rn x.Rt x.Rm (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind x.opt) (StrbReg.shiftOf x)
  refine storeNoWriteback r StrbReg.data rfl cf x enc StrbReg.form.seeIndex
    [4572,4573,4574] (StrbReg.dsz x) x.Rn x.Rt (indexOffset x.Rm x.opt (StrbReg.shiftOf x) s.regs.gpr) true 4546 4547 body ?_ ?_ g
  · intro k hk
    have hD (b : Bool) : StrbReg.D b x =
        LdstKit.regDecode true b [4572,4573,4574] body := by
      unfold StrbReg.D
      rw [opt]
    rcases List.mem_cons.mp hk with rfl | h
    · refine ⟨false, ?_⟩
      change IsaWitness.Forms.Impl.BtiStep.decodePrefix StrbReg.form.seeIndex [] (StrbReg.D false x) = _
      rw [hD]; rfl
    · rcases List.mem_cons.mp h with rfl | h
      · refine ⟨true, ?_⟩
        change IsaWitness.Forms.Impl.BtiStep.decodePrefix StrbReg.form.seeIndex [] (StrbReg.D true x) = _
        rw [hD]; rfl
      · cases h
  · intro a ha
    exact prepareStoreOffset _ _ _ _ _ _ a _ ha

theorem strReg {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : StrReg.Fields) (cf : classifyForm w = some StrReg.form)
    (enc : StrReg.encode x = w) (opt : x.opt.getLsbD 1 = true)
    (g : WriteGuard s w x.Rn (storeVAB x.Rn (indexOffset x.Rm x.opt (StrReg.shiftOf x) s.regs.gpr) s.regs) (dbytes (StrReg.dsz x))) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      WritePost s t (storeVAB x.Rn (indexOffset x.Rm x.opt (StrReg.shiftOf x) s.regs.gpr) s.regs) (dbytes (StrReg.dsz x))
        (Sail.BitVec.castWidth (storeData (StrReg.dsz x) x.Rt s.regs)) := by
  let body := LdstKit.regStoreProg (StrReg.dsz x) x.Rn x.Rt x.Rm (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind x.opt) (StrReg.shiftOf x)
  refine storeNoWriteback r StrReg.data rfl cf x enc StrReg.form.seeIndex
    [4569,4570,4571] (StrReg.dsz x) x.Rn x.Rt (indexOffset x.Rm x.opt (StrReg.shiftOf x) s.regs.gpr) true 4546 4547 body ?_ ?_ g
  · intro k hk
    have hD (b : Bool) : StrReg.D b x =
        LdstKit.regDecode true b [4569,4570,4571] body := by
      unfold StrReg.D
      rw [opt]
    rcases List.mem_cons.mp hk with rfl | h
    · refine ⟨false, ?_⟩
      change IsaWitness.Forms.Impl.BtiStep.decodePrefix StrReg.form.seeIndex [] (StrReg.D false x) = _
      rw [hD]; rfl
    · rcases List.mem_cons.mp h with rfl | h
      · refine ⟨true, ?_⟩
        change IsaWitness.Forms.Impl.BtiStep.decodePrefix StrReg.form.seeIndex [] (StrReg.D true x) = _
        rw [hD]; rfl
      · cases h
  · intro a ha
    exact prepareStoreOffset _ _ _ _ _ _ a _ ha

theorem strhReg {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : StrhReg.Fields) (cf : classifyForm w = some StrhReg.form)
    (enc : StrhReg.encode x = w) (opt : x.opt.getLsbD 1 = true)
    (g : WriteGuard s w x.Rn (storeVAB x.Rn (indexOffset x.Rm x.opt (StrhReg.shiftOf x) s.regs.gpr) s.regs) (dbytes (StrhReg.dsz x))) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      WritePost s t (storeVAB x.Rn (indexOffset x.Rm x.opt (StrhReg.shiftOf x) s.regs.gpr) s.regs) (dbytes (StrhReg.dsz x))
        (Sail.BitVec.castWidth (storeData (StrhReg.dsz x) x.Rt s.regs)) := by
  let body := LdstKit.regStoreProg (StrhReg.dsz x) x.Rn x.Rt x.Rm (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind x.opt) (StrhReg.shiftOf x)
  refine storeNoWriteback r StrhReg.data rfl cf x enc StrhReg.form.seeIndex
    [4575,4576,4577] (StrhReg.dsz x) x.Rn x.Rt (indexOffset x.Rm x.opt (StrhReg.shiftOf x) s.regs.gpr) true 4546 4547 body ?_ ?_ g
  · intro k hk
    have hD (b : Bool) : StrhReg.D b x =
        LdstKit.regDecode true b [4575,4576,4577] body := by
      unfold StrhReg.D
      rw [opt]
    rcases List.mem_cons.mp hk with rfl | h
    · refine ⟨false, ?_⟩
      change IsaWitness.Forms.Impl.BtiStep.decodePrefix StrhReg.form.seeIndex [] (StrhReg.D false x) = _
      rw [hD]; rfl
    · rcases List.mem_cons.mp h with rfl | h
      · refine ⟨true, ?_⟩
        change IsaWitness.Forms.Impl.BtiStep.decodePrefix StrhReg.form.seeIndex [] (StrhReg.D true x) = _
        rw [hD]; rfl
      · cases h
  · intro a ha
    exact prepareStoreOffset _ _ _ _ _ _ a _ ha

/-- A byte store at an unshifted X-register offset. The offset comes from
the pre-store GPR file, including when the index aliases the source. -/
theorem strbReg {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : StrbReg.Fields) (cf : classifyForm w = some StrbReg.form)
    (enc : StrbReg.encode x = w) (opt : x.opt = 3#3) (scale : x.S = 0#1)
    (rn : x.Rn.toNat ≠ 31)
    (g : WriteGuard s w x.Rn (storeVAB x.Rn (IsaWitness.Release.Export.KitL1.rd64G x.Rm s.regs.gpr) s.regs) (dbytes (StrbReg.dsz x))) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      WritePost s t (storeVAB x.Rn (IsaWitness.Release.Export.KitL1.rd64G x.Rm s.regs.gpr) s.regs) (dbytes (StrbReg.dsz x))
        (Sail.BitVec.castWidth (storeData (StrbReg.dsz x) x.Rt s.regs)) := by
  -- Keep the original named premise for existing callers. The general step allows SP.
  have sh : StrbReg.shiftOf x = 0 :=
    congrArg (fun bit : BitVec 1 => if bit = 1#1 then (0 : Nat) else 0) scale
  have off : indexOffset x.Rm x.opt (StrbReg.shiftOf x) s.regs.gpr =
      IsaWitness.Release.Export.KitL1.rd64G x.Rm s.regs.gpr := by
    unfold indexOffset
    rw [opt, sh]
    exact Step.KitLoadReg.regOff_lsl0 x.Rm s.regs
  rw [← off] at g ⊢
  exact strbRegExt r x cf enc (by rw [opt]; decide) g

theorem stur {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : Stur.Fields) (cf : classifyForm w = some Stur.form)
    (enc : Stur.encode x = w)
    (g : WriteGuard s w x.Rn (storeVAB x.Rn (Stur.offset x) s.regs) (dbytes (Stur.dsz x))) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      WritePost s t (storeVAB x.Rn (Stur.offset x) s.regs) (dbytes (Stur.dsz x))
        (Sail.BitVec.castWidth (storeData (Stur.dsz x) x.Rt s.regs)) :=
  unscaledStore r Stur.data rfl cf x enc Stur.form.seeIndex [4637, 4638, 4639]
    (Stur.dsz x) x.Rn x.Rt (Stur.offset x)
    (fun k hk => by
      rcases List.mem_cons.mp hk with rfl | h
      · exact ⟨false, rfl⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨true, rfl⟩
        · cases h) g

theorem sturb {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : Sturb.Fields) (cf : classifyForm w = some Sturb.form)
    (enc : Sturb.encode x = w)
    (g : WriteGuard s w x.Rn (storeVAB x.Rn (Sturb.offset x) s.regs) (dbytes (Sturb.dsz x))) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      WritePost s t (storeVAB x.Rn (Sturb.offset x) s.regs) (dbytes (Sturb.dsz x))
        (Sail.BitVec.castWidth (storeData (Sturb.dsz x) x.Rt s.regs)) :=
  unscaledStore r Sturb.data rfl cf x enc Sturb.form.seeIndex [4640, 4641, 4642]
    (Sturb.dsz x) x.Rn x.Rt (Sturb.offset x)
    (fun k hk => by
      rcases List.mem_cons.mp hk with rfl | h
      · exact ⟨false, rfl⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨true, rfl⟩
        · cases h) g

theorem sturh {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : Sturh.Fields) (cf : classifyForm w = some Sturh.form)
    (enc : Sturh.encode x = w)
    (g : WriteGuard s w x.Rn (storeVAB x.Rn (Sturh.offset x) s.regs) (dbytes (Sturh.dsz x))) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      WritePost s t (storeVAB x.Rn (Sturh.offset x) s.regs) (dbytes (Sturh.dsz x))
        (Sail.BitVec.castWidth (storeData (Sturh.dsz x) x.Rt s.regs)) :=
  unscaledStore r Sturh.data rfl cf x enc Sturh.form.seeIndex [4643, 4644, 4645]
    (Sturh.dsz x) x.Rn x.Rt (Sturh.offset x)
    (fun k hk => by
      rcases List.mem_cons.mp hk with rfl | h
      · exact ⟨false, rfl⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨true, rfl⟩
        · cases h) g

end CertiFFI.Card.Walk
end
