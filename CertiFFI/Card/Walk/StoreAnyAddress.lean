/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunAnyAddress
public import CertiFFI.Card.Rules.Release.Export.WriteReadyNormalAF
public import CertiFFI.Card.Walk.OpStepMem

/-! Stores of 2, 4 or 8 bytes with a fixed offset at an address that need not be a multiple of their size: `STR`, `STUR`, `STRH` and `STURH`.
Every byte must lie in ordinary memory (`WriteNormalOK` says so); alignment checking is off (part of `At`, the state of the processor).
Not said here: the machine may do such a store in pieces. Whoever reads the same bytes at the same time from elsewhere can see old and new ones side by side. -/

section
open IsaWitness.Release.Export.KitLdpPost (baseVal_congr baseVal_see)
open IsaWitness.Release.Export.KitLoad (extraKept_loadRegs loadRegs_frame userKept_loadRegs)
open IsaWitness.Release.Export.SvebM1b (btiShape_run extraKept_see userKeptV1_trans userKept_see)
open IsaWitness.Release.Export.Walk (BranchOk loadRegs_all loadRunWithTag)
open IsaWitness.Release.Export.Walk.Site (ldr_readReadyN)
open IsaWitness.Release.Export.SvebM1b (BtiShape)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.KitLdpPost (baseVal)
open IsaWitness.Release.Export.KitLoad (plannedReadU_run)
open IsaWitness.Release.Export.SvebM1b (PlannedReadPost reachFetchHyp run_peek site_view)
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
open Forms.LoadStore KitLoad IsaWitness.Release.Export.KitLdpPost
open IsaWitness.Forms.Impl.LdstKit (dbytes loadVal)
open IsaWitness.Std.Mem.Store
open CertiFFI.Card.Walk.Site

open IsaWitness.Release.Export.KitMem (PlannedWritePost InFoot WriteNoAlias)
open IsaWitness.Release.Export.KitStore (storeData_congr storeRegs storeRegs_gpr storeVAB)
open IsaWitness.Release.Export.SvebM1b (speGPR_frame gpr_of_endAgree gpr_of_projRegs site_bti)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Forms.Impl.LdstKit (storeData)
local instance : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts :=
  IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StoreLocal_Facts

/-- What a store at any address needs in the state before it. -/
structure WriteNormalGuard (s : State) (w : BitVec 32) (rn : BitVec 5) (va : BitVec 64) (n : Nat) : Prop where
  nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true
  av : FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid w
  bt : BranchOk s
  oa : ∀ c, cfgAt (seeReset s) s.regs._PC = some c → c.oaBits < 56
  sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)
  na : WriteNoAlias (seeReset s) va n
  sp : rn.toNat = 31 → (s.regs.SP_EL0 != Align_bits s.regs.SP_EL0 16) = false
  wr : ∀ i < n, (el0Write? (seeReset s) (va + BitVec.ofNat 64 i)).isSome
  normal : ∀ j < n, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (va + BitVec.ofNat 64 j)
  size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16
  low : va.toNat + n ≤ 2 ^ 55

private theorem storeFrameNormal (r : Regs) :
    (storeRegs r)._PC = r._PC ∧
      Register.__BranchTaken.get (storeRegs r) = Register.__BranchTaken.get r ∧
      (storeRegs r).PSTATE = r.PSTATE := by
  unfold storeRegs
  split
  · exact speGPR_frame r
  · exact ⟨rfl, rfl, rfl⟩

/-- A store of one register at ANY address: nothing is asked about its alignment. -/
theorem storeNormal {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (cf : classifyForm w = some f) (x : D.Fields) (enc : D.encode x = w)
    (site₁ site₂ : Nat) (see : Int) (ks : List Nat) (sz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64)
    (shape : ∀ k ∈ D.cases,
      BtiShape see ks
        (IsaWitness.Forms.Impl.LdstKit.storeProg site₁ site₂ sz Rn Rt off
          false false false false (Rn.toNat != 31))
        (k.prog Rat x))
    (g : WriteNormalGuard s w Rn (storeVAB Rn off s.regs) (dbytes sz)) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      WritePost s t (storeVAB Rn off s.regs) (dbytes sz)
        (Sail.BitVec.castWidth (storeData sz Rt s.regs)) := by
  let body := IsaWitness.Forms.Impl.LdstKit.storeProg site₁ site₂ sz Rn Rt off false false false false (Rn.toNat != 31)
  obtain ⟨c, acc, F, B⟩ := r.start
  have H := B.H
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  let va := storeVAB Rn off s.regs
  let dat : BitVec (dbytes sz * 8) := Sail.BitVec.castWidth (storeData sz Rt s.regs)
  have go : ∀ a, AtExec s w a → ∀ p, BtiShape see ks body p →
      ∃ b, p.run a = .ok () b ∧ Mid (Stored s va (dbytes sz) dat) a b := by
    intro a hr p hp
    obtain ⟨sf, draw, reach⟩ := hr
    have hb := site_bti hS4 see H reach g.bt
    have hsp : Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set see a.regs) = false := by
      intro h31
      have e : a.regs.SP_EL0 = (seeReset s).regs.SP_EL0 :=
        (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) reach).2.2.2.1
      unfold IsaWitness.Forms.Impl.LdstKit.spBad
      rw [show (Register.SEE.set see a.regs).SP_EL0 = a.regs.SP_EL0 from rfl, e, show (seeReset s).regs.SP_EL0 = s.regs.SP_EL0 from rfl, g.sp h31, Bool.and_false]
    obtain ⟨u, hu, eu, mu⟩ := btiShape_run _ _ _ _ hp a (fun t e => by
      unfold btiFault at hb ⊢
      rw [e]; exact hb)
    obtain ⟨-, -, hu_gpr⟩ := site_view hCL hS4 H reach g.sep (st := u) eu mu
    have hu_sp : u.regs.SP_EL0 = (seeReset s).regs.SP_EL0 := by
      rw [eu]
      exact (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) reach).2.2.2.1
    have hva_z : baseVal Rn u.regs + off = va :=
      congrArg (· + off) (baseVal_congr Rn hu_gpr hu_sp)
    have hdat_z : storeData sz Rt u.regs = storeData sz Rt s.regs :=
      storeData_congr sz Rt hu_gpr
    obtain ⟨st, t1, b, est, mst, hPW, hok, hmem, hreg⟩ :=
      unscaledStoreRun sz Rn Rt off u (fun h => by rw [eu]; exact hsp h)
        IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
        (fun st t => PlannedWritePost st va (dbytes sz) dat t)
        (fun st Dc e m => by
          haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
            IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
          have ready := WriteReadyViewAF.store_writeReady_normal_af hCL hS4 H reach (e.trans eu)
            (m.trans mu) g.wr
            (fun i hi => IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_site hCL hS4 H reach
              (e.trans eu) (m.trans mu) (g.normal i hi)) g.size (pair := false)
            (fun h => absurd h (by decide)) g.low (Rn.toNat != 31) Dc
          have hval : storeVAB Rn off st.regs = va := by
            show baseVal Rn st.regs + off = va
            rw [e]; exact hva_z
          rw [← show storeVAB Rn off st.regs = storeVAB Rn off s.regs from hval] at ready
          obtain ⟨t', hrun, hpost⟩ := IsaWitness.Release.Export.TwoRunAnyAddress.writeCallNormal ready rfl rfl dat
          refine ⟨t', ?_, hval ▸ hpost⟩
          have e1 : baseVal Rn u.regs + off = storeVAB Rn off st.regs := hva_z.trans hval.symm
          have e3 : Sail.BitVec.castWidth (m := dbytes sz * 8) (storeData sz Rt u.regs) = dat := by
            simp only [dat, hdat_z]
          rw [e1, e3, ← e]
          exact hrun) site₁ site₂
    rw [hPW.1, est, eu] at hreg
    obtain ⟨ep, eb, es⟩ := storeFrameNormal (Register.SEE.set see a.regs)
    refine ⟨b, hu.trans hok, ?_⟩
    constructor
    · rw [hreg]; exact ep
    · rw [hreg]; exact eb
    · rw [hreg]; exact es
    · refine ⟨?_, ?_, fun t hmt hcfg => ?_⟩
      · rw [hreg]
        exact userKeptV1_trans ⟨userKept_see _ _, extraKept_see _ _⟩ (IsaWitness.Release.Export.KitStp.storeRegs_userV1 _)
      · rw [hreg, storeRegs_gpr]; rfl
      · exact Step.bytes_of_store hCL hS4 H reach g.sep (est.trans eu) (mst.trans mu) hPW g.na
          (hmt.symm.trans hmem) hcfg
  obtain ⟨t, cyc, a, b, f, post⟩ := straight r g.nr g.av D hdata cf x enc _ shape
    (Stored s va (dbytes sz) dat) go
  have hk := IsaWitness.Release.Export.KitBranch.userKeptV1_cycle f.proj f.ps r.el post.kept f.agree
  have hg : a.regs.gpr = s.regs.gpr := gpr_of_projRegs f.proj
  have hgb : t.regs.gpr = s.regs.gpr := by rw [gpr_of_endAgree f.agree, post.gpr, hg]
  obtain ⟨fr, rb⟩ := post.post t f.mem.symm f.cfg
  exact ⟨t, cyc.1, cyc.2.2.2, cyc, logged cyc.1, hk, f.pc, hgb, fr, rb⟩

private theorem strUNormal {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : StrImmU.Fields) (cf : classifyForm w = some StrImmU.form)
    (enc : StrImmU.encode x = w)
    (g : WriteNormalGuard s w x.Rn (storeVAB x.Rn (StrImmU.offset x) s.regs) (dbytes (StrImmU.dsz x))) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      WritePost s t (storeVAB x.Rn (StrImmU.offset x) s.regs) (dbytes (StrImmU.dsz x))
        (Sail.BitVec.castWidth (storeData (StrImmU.dsz x) x.Rt s.regs)) :=
  storeNormal r StrImmU.data rfl cf x enc 4463 4464 StrImmU.form.seeIndex [4525,4526,4527]
    (StrImmU.dsz x) x.Rn x.Rt (StrImmU.offset x)
    (fun k hk => by
      rcases List.mem_cons.mp hk with rfl | h
      · exact ⟨false, rfl⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨true, rfl⟩
        · cases h) g

private theorem sturNormal {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : Stur.Fields) (cf : classifyForm w = some Stur.form)
    (enc : Stur.encode x = w)
    (g : WriteNormalGuard s w x.Rn (storeVAB x.Rn (Stur.offset x) s.regs) (dbytes (Stur.dsz x))) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      WritePost s t (storeVAB x.Rn (Stur.offset x) s.regs) (dbytes (Stur.dsz x))
        (Sail.BitVec.castWidth (storeData (Stur.dsz x) x.Rt s.regs)) :=
  storeNormal r Stur.data rfl cf x enc 4614 4615 Stur.form.seeIndex [4637,4638,4639]
    (Stur.dsz x) x.Rn x.Rt (Stur.offset x)
    (fun k hk => by
      rcases List.mem_cons.mp hk with rfl | h
      · exact ⟨false, rfl⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨true, rfl⟩
        · cases h) g

private theorem strhUNormal {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : StrhImmU.Fields) (cf : classifyForm w = some StrhImmU.form)
    (enc : StrhImmU.encode x = w)
    (g : WriteNormalGuard s w x.Rn (storeVAB x.Rn (StrhImmU.offset x) s.regs) (dbytes (StrhImmU.dsz x))) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      WritePost s t (storeVAB x.Rn (StrhImmU.offset x) s.regs) (dbytes (StrhImmU.dsz x))
        (Sail.BitVec.castWidth (storeData (StrhImmU.dsz x) x.Rt s.regs)) :=
  storeNormal r StrhImmU.data rfl cf x enc 4463 4464 StrhImmU.form.seeIndex [4543,4544,4545]
    (StrhImmU.dsz x) x.Rn x.Rt (StrhImmU.offset x)
    (fun k hk => by
      rcases List.mem_cons.mp hk with rfl | h
      · exact ⟨false, rfl⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨true, rfl⟩
        · cases h) g

private theorem sturhNormal {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : Sturh.Fields) (cf : classifyForm w = some Sturh.form)
    (enc : Sturh.encode x = w)
    (g : WriteNormalGuard s w x.Rn (storeVAB x.Rn (Sturh.offset x) s.regs) (dbytes (Sturh.dsz x))) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      WritePost s t (storeVAB x.Rn (Sturh.offset x) s.regs) (dbytes (Sturh.dsz x))
        (Sail.BitVec.castWidth (storeData (Sturh.dsz x) x.Rt s.regs)) :=
  storeNormal r Sturh.data rfl cf x enc 4614 4615 Sturh.form.seeIndex [4643,4644,4645]
    (Sturh.dsz x) x.Rn x.Rt (Sturh.offset x)
    (fun k hk => by
      rcases List.mem_cons.mp hk with rfl | h
      · exact ⟨false, rfl⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨true, rfl⟩
        · cases h) g


end CertiFFI.Card.Walk

namespace CertiFFI.Card.Walk.OpStep
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk
open CertiFFI.Card.Walk.Region
open KitMem S3Rebuild S3RebuildCfg SvebM1b CycleKeepsUser
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.LdstKit (dbytes pbytes2 storeData loadVal)
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open KitLoadReg
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

theorem stepStrUNormalTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : StrImmU.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StrImmU.form)
    (enc : StrImmU.encode x = w)
    (addr : baseOf g sp x.Rn + StrImmU.offset x = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes (StrImmU.dsz x)))
    (wr : WriteNormalOK E s₀ b (dbytes (StrImmU.dsz x))) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V b (dbytes (StrImmU.dsz x))
        (fun j => (Sail.BitVec.castWidth (m := dbytes (StrImmU.dsz x) * 8)
          (storeData (StrImmU.dsz x) x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) :=
  contractOfStoreTimed good det mem nextMem hw hnext wr.access.low wr.inW fun s _ cur hSt => by
    have hva : IsaWitness.Release.Export.KitStore.storeVAB x.Rn (StrImmU.offset x) s.regs = b := by
      change IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + StrImmU.offset x = b
      rw [baseVal_of_atState hSt, addr]
    obtain ⟨t, hc, hel, wp⟩ := strUNormal cur.ready x cf enc
      (by
        have acc := wr.access.carry hSt.1
        refine ⟨nr, IsaWitness.Release.Export.SvebM1b.formAvoidsOkPL_append_left hw.av, cur.bt,
          cur.small, cur.sep, ?_, ?_, ?_, ?_, sz, ?_⟩
        · rw [hva]; exact acc.alias
        · rw [hSt.2.2.1]; exact hsp
        · rw [hva]; exact acc.wr
        · rw [hva]; exact fun j hj => hSt.1.normal (wr.normal j hj)
        · rw [hva]; exact acc.low)
    rw [hva, storeData_of_atState hSt] at wp
    exact ⟨t, hc, hel, wp⟩

theorem stepSturNormalTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : Stur.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Stur.form)
    (enc : Stur.encode x = w)
    (addr : baseOf g sp x.Rn + Stur.offset x = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes (Stur.dsz x)))
    (wr : WriteNormalOK E s₀ b (dbytes (Stur.dsz x))) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V b (dbytes (Stur.dsz x))
        (fun j => (Sail.BitVec.castWidth (m := dbytes (Stur.dsz x) * 8)
          (storeData (Stur.dsz x) x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) :=
  contractOfStoreTimed good det mem nextMem hw hnext wr.access.low wr.inW fun s _ cur hSt => by
    have hva : IsaWitness.Release.Export.KitStore.storeVAB x.Rn (Stur.offset x) s.regs = b := by
      change IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + Stur.offset x = b
      rw [baseVal_of_atState hSt, addr]
    obtain ⟨t, hc, hel, wp⟩ := sturNormal cur.ready x cf enc
      (by
        have acc := wr.access.carry hSt.1
        refine ⟨nr, IsaWitness.Release.Export.SvebM1b.formAvoidsOkPL_append_left hw.av, cur.bt,
          cur.small, cur.sep, ?_, ?_, ?_, ?_, sz, ?_⟩
        · rw [hva]; exact acc.alias
        · rw [hSt.2.2.1]; exact hsp
        · rw [hva]; exact acc.wr
        · rw [hva]; exact fun j hj => hSt.1.normal (wr.normal j hj)
        · rw [hva]; exact acc.low)
    rw [hva, storeData_of_atState hSt] at wp
    exact ⟨t, hc, hel, wp⟩

theorem stepStrhUNormalTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : StrhImmU.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StrhImmU.form)
    (enc : StrhImmU.encode x = w)
    (addr : baseOf g sp x.Rn + StrhImmU.offset x = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes (StrhImmU.dsz x)))
    (wr : WriteNormalOK E s₀ b (dbytes (StrhImmU.dsz x))) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V b (dbytes (StrhImmU.dsz x))
        (fun j => (Sail.BitVec.castWidth (m := dbytes (StrhImmU.dsz x) * 8)
          (storeData (StrhImmU.dsz x) x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) :=
  contractOfStoreTimed good det mem nextMem hw hnext wr.access.low wr.inW fun s _ cur hSt => by
    have hva : IsaWitness.Release.Export.KitStore.storeVAB x.Rn (StrhImmU.offset x) s.regs = b := by
      change IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + StrhImmU.offset x = b
      rw [baseVal_of_atState hSt, addr]
    obtain ⟨t, hc, hel, wp⟩ := strhUNormal cur.ready x cf enc
      (by
        have acc := wr.access.carry hSt.1
        refine ⟨nr, IsaWitness.Release.Export.SvebM1b.formAvoidsOkPL_append_left hw.av, cur.bt,
          cur.small, cur.sep, ?_, ?_, ?_, ?_, sz, ?_⟩
        · rw [hva]; exact acc.alias
        · rw [hSt.2.2.1]; exact hsp
        · rw [hva]; exact acc.wr
        · rw [hva]; exact fun j hj => hSt.1.normal (wr.normal j hj)
        · rw [hva]; exact acc.low)
    rw [hva, storeData_of_atState hSt] at wp
    exact ⟨t, hc, hel, wp⟩

theorem stepSturhNormalTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : Sturh.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Sturh.form)
    (enc : Sturh.encode x = w)
    (addr : baseOf g sp x.Rn + Sturh.offset x = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes (Sturh.dsz x)))
    (wr : WriteNormalOK E s₀ b (dbytes (Sturh.dsz x))) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V b (dbytes (Sturh.dsz x))
        (fun j => (Sail.BitVec.castWidth (m := dbytes (Sturh.dsz x) * 8)
          (storeData (Sturh.dsz x) x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) :=
  contractOfStoreTimed good det mem nextMem hw hnext wr.access.low wr.inW fun s _ cur hSt => by
    have hva : IsaWitness.Release.Export.KitStore.storeVAB x.Rn (Sturh.offset x) s.regs = b := by
      change IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + Sturh.offset x = b
      rw [baseVal_of_atState hSt, addr]
    obtain ⟨t, hc, hel, wp⟩ := sturhNormal cur.ready x cf enc
      (by
        have acc := wr.access.carry hSt.1
        refine ⟨nr, IsaWitness.Release.Export.SvebM1b.formAvoidsOkPL_append_left hw.av, cur.bt,
          cur.small, cur.sep, ?_, ?_, ?_, ?_, sz, ?_⟩
        · rw [hva]; exact acc.alias
        · rw [hSt.2.2.1]; exact hsp
        · rw [hva]; exact acc.wr
        · rw [hva]; exact fun j hj => hSt.1.normal (wr.normal j hj)
        · rw [hva]; exact acc.low)
    rw [hva, storeData_of_atState hSt] at wp
    exact ⟨t, hc, hel, wp⟩

end CertiFFI.Card.Walk.OpStep
end
end
