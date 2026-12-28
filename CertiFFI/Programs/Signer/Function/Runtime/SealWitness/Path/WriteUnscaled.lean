/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Unscaled
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Sites
import CertiFFI.Card.Bridge.Release.Export.UserSveReached
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.WriteU
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Sites2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Store
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Load
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

open IsaWitness.Release.Export.KitLdpPost (baseVal_congr)
open IsaWitness.Release.Export.KitMem (PlannedWritePost)
open IsaWitness.Release.Export.KitStore (storeCallB storeData_congr storeRegs storeVAB writeCall_post)
open IsaWitness.Release.Export.SvebM1b (UserKeptV1 btiShape_run extraKept_see gpr_of_endAgree gpr_of_projRegs run_call userKept_see)
open IsaWitness.Release.Export.SvebM1b (BtiShape)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.SvebM1b (reachFetchHyp run_bump run_choose run_peek run_setRegs run_skip run_test site_view)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.SealWitness.Path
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
open Forms.LoadStore IsaWitness.Release.Export.KitStore KitMem IsaWitness.Release.Export.KitLdpPost
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step
open IsaWitness.Forms.Impl.LdstKit (dbytes storeData)
open IsaWitness.ModelIface.ModelFacts
local instance : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts :=
  IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StoreLocal_Facts


theorem storeUnscaledRun (dsz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64)
    (s : State) (hsp : Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad s.regs = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : State → State → Prop)
    (hcall : ∀ (st : State) (Dc : AccessDescriptor), st.regs = s.regs → st.mem = s.mem →
      ∃ t, (storeCallB dsz Rn Rt off Dc s.regs).run st = .ok () t ∧ P st t) :
    ∃ st t1 t, st.regs = s.regs ∧ st.mem = s.mem ∧ P st t1 ∧
      (IsaWitness.Forms.Impl.LdstKit.storeProg 4614 4615 dsz Rn Rt off false false false false (Rn.toNat != 31)).run s = .ok () t ∧
      t.mem = t1.mem ∧ t.regs = storeRegs t1.regs := by
  obtain ⟨s1, h1, r1, m1⟩ := run_bump 4614 s
  obtain ⟨s2, h2, r2, m2⟩ := run_bump 4615 s1
  obtain ⟨D, s3, h3, r3, m3⟩ := run_choose 769 _ hpure s2
  obtain ⟨s4, h4, r4, m4⟩ := run_skip IsaWitness.Forms.Impl.Mem.accSites s3
  have e4 : s4.regs = s.regs := by rw [r4, r3, r2, r1]
  have f4 : s4.mem = s.mem := by rw [m4, m3, m2, m1]
  obtain ⟨s5, h5, r5, m5⟩ := IsaWitness.Release.Export.KitLdpPost.run_baseProg Rn s4 (fun h => by rw [e4]; exact hsp h)
  obtain ⟨t1, hc, hP⟩ := hcall s5 D (r5.trans e4) (m5.trans f4)
  refine ⟨s5, t1, { t1 with regs := storeRegs t1.regs }, r5.trans e4, m5.trans f4, hP, ?_, rfl,
    rfl⟩
  unfold IsaWitness.Forms.Impl.LdstKit.storeProg
  rw [h1, h2]
  unfold IsaWitness.Forms.Impl.Mem.accGPRProg
  rw [h3, h4, run_peek]
  rw [h5]
  simp only [IsaWitness.Forms.Impl.LdstKit.storeDataProg, Bool.false_eq_true, ↓reduceIte]
  rw [run_peek]
  rw [run_call _ _ _ () t1 (by rw [e4, r5.trans e4]; exact hc)]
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

def Written (see : Int) (va : BitVec 64) (n : Nat) (v : BitVec (n * 8)) (a b : State) : Prop :=
  b.regs = Register.SEE.set see a.regs ∧ ∃ st t1, st.regs = Register.SEE.set see a.regs ∧
    st.mem = a.mem ∧ PlannedWritePost st va n v t1 ∧ b.mem = t1.mem

theorem finishWritten {s a b t : State} {pc : BitVec 64} {w : BitVec 32}
    {rn : BitVec 5} {va : BitVec 64} {n : Nat} {v : BitVec (n * 8)} {see : Int}
    (r : Ready s pc w) (g : WriteGuard s w rn va n) (f : Frame s t w a b)
    (cyc : UserCycle Rat fullInventory s t) (post : Written see va n v a b) :
    WritePost s t va n v := by
  obtain ⟨_, _, _, B⟩ := r.start
  obtain ⟨sf, draw, reach⟩ := f.reach
  obtain ⟨reg, st, u, er, em, pw, mem⟩ := post
  obtain ⟨hf, hb⟩ := Step.bytes_of_store IsaWitness.Export.C2.cfgAtControlLocal
    IsaWitness.Export.S4.s4_fetchInstr B.H reach g.sep er em pw g.na (f.mem.trans mem) f.cfg
  have kept : UserKeptV1 a.regs b.regs := by
    rw [reg]
    exact ⟨userKept_see _ _, extraKept_see _ _⟩
  refine ⟨cyc, logged cyc.1, IsaWitness.Release.Export.KitBranch.userKeptV1_cycle f.proj f.ps r.el kept f.agree, f.pc,
    ?_, hf, hb⟩
  rw [gpr_of_endAgree f.agree, reg]
  exact gpr_of_projRegs f.proj

theorem sturForm {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (cf : classifyForm w = some f) (x : D.Fields) (enc : D.encode x = w)
    (see : Int) (ks : List Nat) (sz : Nat) (rn rt : BitVec 5) (off : BitVec 64)
    (shape : ∀ k ∈ D.cases, BtiShape see ks
      (IsaWitness.Forms.Impl.LdstKit.storeProg 4614 4615 sz rn rt off false false false false
        (rn.toNat != 31)) (k.prog Rat x))
    (g : WriteGuard s w rn (storeVAB rn off s.regs) (dbytes sz)) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      WritePost s t (storeVAB rn off s.regs) (dbytes sz)
        (Sail.BitVec.castWidth (storeData sz rt s.regs)) := by
  obtain ⟨_, _, _, B⟩ := r.start
  have H := B.H
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have site := siteStoreUB_of_view (inv := fullInventory) (hCL := hCL) (hS4 := hS4)
    w see sz rn off B.H g.bt g.sep g.sp g.wr g.al g.size g.low
  let eff := Written see (storeVAB rn off s.regs) (dbytes sz)
    (Sail.BitVec.castWidth (storeData sz rt s.regs))
  suffices h : ∃ t, UserCycle Rat fullInventory s t ∧ ∃ a b, Frame s t w a b ∧ eff a b by
    obtain ⟨t, cyc, a, b, fr, post⟩ := h
    exact ⟨t, cyc.1, cyc.2.2.2, finishWritten r g fr cyc post⟩
  apply straight r g.nr g.av D hdata cf x enc _ shape
  intro a hr p hp
  obtain ⟨hb, hsp, hc⟩ := site a hr
  obtain ⟨z, hz, ez, mz⟩ := btiShape_run _ _ _ _ hp a (fun t e => by
    unfold btiFault at hb ⊢
    rw [e]; exact hb)
  obtain ⟨sf, draw, reach⟩ := hr
  obtain ⟨st, u, b, er, em, pw, run, mem, reg⟩ :=
    storeUnscaledRun sz rn rt off z (fun h => by rw [ez]; exact hsp h)
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
      (fun st u => PlannedWritePost st (storeVAB rn off st.regs) (dbytes sz)
        (Sail.BitVec.castWidth (storeData sz rt st.regs)) u) (by
        intro st desc hr hm
        obtain ⟨hw, al⟩ := hc st desc (hr.trans ez) (hm.trans mz)
        obtain ⟨t, ht, post⟩ := writeCall_post hw rfl rfl al
          (Sail.BitVec.castWidth (storeData sz rt st.regs))
        exact ⟨t, by rw [← hr]; exact ht, post⟩)
  have idle := (IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp H) reach H.memCfg).1.1.off.speIdle
  have rb : b.regs = Register.SEE.set see a.regs := by
    rw [reg, pw.1, er, ez]
    unfold storeRegs
    simp only [show Register.SPESampleInFlight.get (Register.SEE.set see a.regs) = false from idle,
      Bool.false_eq_true, ↓reduceIte]
  obtain ⟨_, _, hg⟩ := site_view hCL hS4 H reach g.sep (er.trans ez) (em.trans mz)
  have sp : st.regs.SP_EL0 = (seeReset s).regs.SP_EL0 := by
    rw [er, ez]
    exact (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) reach).2.2.2.1
  unfold storeVAB at pw
  rw [baseVal_congr _ hg sp, storeData_congr _ _ hg] at pw
  exact ⟨b, hz.trans run, by rw [rb]; rfl, by rw [rb]; rfl, by rw [rb]; rfl,
    rb, st, u, er.trans ez, em.trans mz, pw, mem⟩

theorem stur {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : Stur.Fields) (cf : classifyForm w = some Stur.form)
    (enc : Stur.encode x = w)
    (g : WriteGuard s w x.Rn (storeVAB x.Rn (Stur.offset x) s.regs) (dbytes (Stur.dsz x))) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      WritePost s t (storeVAB x.Rn (Stur.offset x) s.regs) (dbytes (Stur.dsz x))
        (Sail.BitVec.castWidth (storeData (Stur.dsz x) x.Rt s.regs)) := by
  apply sturForm r Stur.data rfl cf x enc Stur.form.seeIndex [4637,4638,4639]
    (Stur.dsz x) x.Rn x.Rt (Stur.offset x) _ g
  intro k hk
  rcases List.mem_cons.mp hk with rfl | h
  · exact ⟨false, rfl⟩
  · rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    · cases h

theorem sturb {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : Sturb.Fields) (cf : classifyForm w = some Sturb.form)
    (enc : Sturb.encode x = w)
    (g : WriteGuard s w x.Rn (storeVAB x.Rn (Sturb.offset x) s.regs) (dbytes (Sturb.dsz x))) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      WritePost s t (storeVAB x.Rn (Sturb.offset x) s.regs) (dbytes (Sturb.dsz x))
        (Sail.BitVec.castWidth (storeData (Sturb.dsz x) x.Rt s.regs)) := by
  apply sturForm r Sturb.data rfl cf x enc Sturb.form.seeIndex [4640,4641,4642]
    (Sturb.dsz x) x.Rn x.Rt (Sturb.offset x) _ g
  intro k hk
  rcases List.mem_cons.mp hk with rfl | h
  · exact ⟨false, rfl⟩
  · rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, rfl⟩
    · cases h

end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
