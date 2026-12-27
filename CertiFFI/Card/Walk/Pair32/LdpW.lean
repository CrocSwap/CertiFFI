/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Straight
public import CertiFFI.Card.Walk.PairOff
public import CertiFFI.Card.Rules.Release.Export.ReadReadyViewTc
public import CertiFFI.Card.Rules.Release.Export.SvebSiteFrame
public import CertiFFI.Card.Rules.Release.Export.KitLoadFrame

/-! 32-bit signed-offset load pair (`LDP Wt, Wt2, [Xn|SP, #imm]`, `sf = 0#1`), zero-extending
each 32-bit word into `X[Rt]` and `X[Rt2]` (D2936 Step 1). -/

open IsaWitness.Release.Export.SvebM1b (BtiShape)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.ReadReadyView (MachineScope readReady_congr readReady_of_view unalignedReadOk_of_normal)
open IsaWitness.Release.Export.SvebM1b (PlannedReadPost eq_of_bytes plannedRead_view reachFetchHyp run_bump run_choose run_peek run_setRegs run_skip run_test site_mem site_view)
open IsaWitness.Release.Export.Walk (AtExec)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Pair32
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.SvebM1b.P
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.KitLdpPost
open CertiFFI.Card.Rules.Release.Export.KitLoad
open CertiFFI.Card.Rules.Release.Export.ReadReadyView
open CertiFFI.Card.Rules.Release.Export.ReadReadyViewTc
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open CertiFFI.Card.Walk
open CertiFFI.Card.Walk.Site
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.LoadStore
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

/-- Two 32-bit little-endian words packed into 8 bytes (low word first). -/
def pair8 (lo hi : BitVec 32) : BitVec (8 * 8) := (hi ++ lo).cast (by decide)

/-- Register update of 32-bit  on raw 8-byte data . -/
def pairWRegs (d e : BitVec 5) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 32 * 8))
    (r : Regs) : Regs :=
  let h := IsaWitness.Forms.Impl.LdstKit.halves 32 (IsaWitness.Forms.Impl.LdstKit.bigEnd r)
    (Sail.BitVec.castWidth v)
  let r1 := IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 e (IsaWitness.Forms.Impl.LdstKit.pval false h.2)
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d (IsaWitness.Forms.Impl.LdstKit.pval false h.1) r)
  if Register.SPESampleInFlight.get r1 then IsaWitness.Forms.Impl.LdstKit.speGPR r1 else r1

private theorem pairWRegs_gpr (d e : BitVec 5) (hd : d.toNat ≠ 31) (he : e.toNat ≠ 31)
    (lo hi : BitVec 32) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 32 * 8)) (r : Regs)
    (hbe : IsaWitness.Forms.Impl.LdstKit.bigEnd r = false)
    (hv : v = (pair8 lo hi).cast (by decide)) :
    (pairWRegs d e v r).gpr =
      (r.gpr.setIfInBounds d.toNat (Sail.BitVec.zeroExtend lo 64)).setIfInBounds
        e.toNat (Sail.BitVec.zeroExtend hi 64) := by
  have hh : IsaWitness.Forms.Impl.LdstKit.halves 32 false (Sail.BitVec.castWidth v) = (lo, hi) := by
    subst hv
    unfold IsaWitness.Forms.Impl.LdstKit.halves pair8 Sail.BitVec.castWidth Sail.BitVec.extractLsb
    simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
    constructor
    · change BitVec.extractLsb 31 0 (hi +++ lo) = lo
      exact BitVec.extractLsb'_append_eq_right
    · change BitVec.extractLsb 63 32 (hi +++ lo) = hi
      exact BitVec.extractLsb'_append_eq_left
  unfold pairWRegs IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64
    IsaWitness.Forms.Impl.LdstKit.speGPR IsaWitness.Forms.Impl.LdstKit.pval
  simp only [hbe, hh, hd, he, Bool.false_eq_true, ↓reduceIte]
  split <;> simp

private theorem pairWRegs_frame (d e : BitVec 5)
    (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 32 * 8)) (r : Regs) :
    (pairWRegs d e v r)._PC = r._PC ∧
    Register.__BranchTaken.get (pairWRegs d e v r) = Register.__BranchTaken.get r ∧
    (pairWRegs d e v r).PSTATE = r.PSTATE ∧
    UserKeptV1 r (pairWRegs d e v r) := by
  have hset : ∀ (k : BitVec 5) (val : BitVec 64) (q : Regs),
      (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 k val q)._PC = q._PC ∧
      Register.__BranchTaken.get (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 k val q) =
        Register.__BranchTaken.get q ∧
      (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 k val q).PSTATE = q.PSTATE ∧
      UserKeptV1 q (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 k val q) := by
    intro k val q
    unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64
    by_cases hk : k.toNat = 31 <;> simp [hk, UserKeptV1, UserKept, ExtraKept]
  have hspe : ∀ q : Regs,
      (if Register.SPESampleInFlight.get q then IsaWitness.Forms.Impl.LdstKit.speGPR q else q)._PC = q._PC ∧
      Register.__BranchTaken.get (if Register.SPESampleInFlight.get q then IsaWitness.Forms.Impl.LdstKit.speGPR q else q) =
        Register.__BranchTaken.get q ∧
      (if Register.SPESampleInFlight.get q then IsaWitness.Forms.Impl.LdstKit.speGPR q else q).PSTATE = q.PSTATE ∧
      UserKeptV1 q (if Register.SPESampleInFlight.get q then IsaWitness.Forms.Impl.LdstKit.speGPR q else q) := by
    intro q
    by_cases h : Register.SPESampleInFlight.get q = true
    · simp only [h, ↓reduceIte]; unfold IsaWitness.Forms.Impl.LdstKit.speGPR; simp [UserKeptV1, UserKept, ExtraKept]
    · simp only [h]; simp [UserKeptV1, UserKept, ExtraKept]
  unfold pairWRegs
  dsimp only
  let h := IsaWitness.Forms.Impl.LdstKit.halves 32 (IsaWitness.Forms.Impl.LdstKit.bigEnd r) (Sail.BitVec.castWidth v)
  let r0 := IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d (IsaWitness.Forms.Impl.LdstKit.pval false h.1) r
  let r1 := IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 e (IsaWitness.Forms.Impl.LdstKit.pval false h.2) r0
  have a := hset d (IsaWitness.Forms.Impl.LdstKit.pval false h.1) r
  have b := hset e (IsaWitness.Forms.Impl.LdstKit.pval false h.2) r0
  have c := hspe r1
  exact ⟨c.1.trans (b.1.trans a.1), c.2.1.trans (b.2.1.trans a.2.1),
    c.2.2.1.trans (b.2.2.1.trans a.2.2.1),
    userKeptV1_trans a.2.2.2 (userKeptV1_trans b.2.2.2 c.2.2.2)⟩

/-- 8-byte view for 32-bit `LDP Wt, Wt2, [Xn|SP, #imm]`. -/
def LdpWView (va : BitVec 64) (lo hi : BitVec 32) (u : State) : Prop :=
  IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint u ∧
  (∀ i < 8, Translate.el0ReadByte? u (va + BitVec.ofNat 64 i) =
    some ((pair8 lo hi).extractLsb' (8 * i) 8)) ∧
  (∀ i < 8, IsaWitness.Release.Export.ReadReadyView.NormalLeaf u (va + BitVec.ofNat 64 i)) ∧
  va.toNat + 8 ≤ 2 ^ 55

structure PairWGuard (s : State) (w : BitVec 32) (x : LdpOffset.Fields) (lo hi : BitVec 32) : Prop where
  cf : classifyForm w = some LdpOffset.form
  enc : LdpOffset.encode x = w
  sf : x.sf = 0#1
  ov : LdpOffset.ovLDP x = false
  rt : x.Rt.toNat ≠ 31
  rt2 : x.Rt2.toNat ≠ 31
  nr : CardNoRetry.NonRaiserWord w = true
  av : FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid w
  bt : BranchOk s
  sp : x.Rn.toNat = 31 → (s.regs.SP_EL0 != Align_bits s.regs.SP_EL0 16) = false
  view : LdpWView (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + LdpOffset.offset x) lo hi (seeReset s)

structure PairWLoaded (s : State) (x : LdpOffset.Fields) (lo hi : BitVec 32) (a b : State) : Prop where
  kept : UserKeptV1 a.regs b.regs
  gpr : b.regs.gpr = (a.regs.gpr.setIfInBounds x.Rt.toNat (Sail.BitVec.zeroExtend lo 64)).setIfInBounds
    x.Rt2.toNat (Sail.BitVec.zeroExtend hi 64)
  read : ∃ u, b.mem = u.mem ∧
    (∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? u q = el0ReadByte? (seeReset s) q) ∧
    ∀ q, cfgAt u q = cfgAt (seeReset s) q

private theorem PairWLoaded.finish {s t a b : State} {w : BitVec 32} {x : LdpOffset.Fields}
    {lo hi : BitVec 32} (l : PairWLoaded s x lo hi a b) (f : Frame s t w a b)
    (cyc : UserCycle Rat fullInventory s t) (el : s.regs.PSTATE.EL = 0#2) :
    PairResult s t x (Sail.BitVec.zeroExtend lo 64) (Sail.BitVec.zeroExtend hi 64) := by
  have hk := KitBranch.userKeptV1_cycle f.proj f.ps el l.kept f.agree
  have hg : a.regs.gpr = s.regs.gpr := gpr_of_projRegs f.proj
  refine ⟨cyc, logged cyc.1, hk.1.2.2.2.2.2.2, hk.2, f.pc, ?_, hk.1.1, f.flags, ?_⟩
  · rw [gpr_of_endAgree f.agree, l.gpr, hg]
  · obtain ⟨u, hm, fr, cfg⟩ := l.read
    intro q hq
    rw [IsaWitness.Cycle.Proof.User.Translation.el0ReadByte_of_cfg
      (fun q => (f.cfg q).trans (cfg q).symm) (f.mem.trans hm) q]
    exact fr q hq

private theorem pairLoadW_run (Rn Rt Rt2 : BitVec 5) (off : BitVec 64) (tc : Bool)
    (s : State) (hsp : Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad s.regs = false)
    (hlse : featureAt s.regs .FEAT_LSE2 = true)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 32 * 8) → State → State → Prop)
    (hcall : ∀ (st : State) (D : AccessDescriptor), st.regs = s.regs → st.mem = s.mem →
      ∃ v t, (Call.mem (Mem.Call.readP (IsaWitness.Release.Export.KitLdpPost.baseVal Rn s.regs + off)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 32)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false tc D s.regs) true)).run st =
          .ok v t ∧ P v st t) :
    ∃ st v t1 t, st.regs = s.regs ∧ st.mem = s.mem ∧ P v st t1 ∧
      (IsaWitness.Forms.Impl.LdstKit.pairLoadProg 32 false Rn Rt Rt2 off false false false false
          tc).run s =
        .ok () t ∧ t.mem = t1.mem ∧ t.regs = pairWRegs Rt Rt2 v t1.regs := by
  obtain ⟨s1, h1, r1, m1⟩ := run_bump 4456 s
  obtain ⟨s2, h2, r2, m2⟩ := run_bump 4457 s1
  obtain ⟨s3, h3, r3, m3⟩ := run_bump 4458 s2
  obtain ⟨D, s4, h4, r4, m4⟩ := run_choose 769 _ hpure s3
  obtain ⟨s5, h5, r5, m5⟩ := run_skip IsaWitness.Forms.Impl.Mem.accSites s4
  have e5 : s5.regs = s.regs := by rw [r5, r4, r3, r2, r1]
  have f5 : s5.mem = s.mem := by rw [m5, m4, m3, m2, m1]
  obtain ⟨s5', h5', r5', m5'⟩ := IsaWitness.Release.Export.KitLdpPost.run_baseProg Rn s5 (fun h => by rw [e5]; exact hsp h)
  obtain ⟨v, t1, hc, hP⟩ := hcall s5' D (r5'.trans e5) (m5'.trans f5)
  obtain ⟨s6, h6, r6, m6⟩ := run_bump 739 t1
  obtain ⟨s7, h7, r7, m7⟩ := run_skip IsaWitness.Forms.Impl.LdstKit.regime0Sites s6
  obtain ⟨s8, h8, r8, m8⟩ := run_bump 667 s7
  have e8 : s8.regs = t1.regs := by rw [r8, r7, r6]
  have f8 : s8.mem = t1.mem := by rw [m8, m7, m6]
  refine ⟨s5', v, t1, { s8 with regs := pairWRegs Rt Rt2 v t1.regs }, r5'.trans e5, m5'.trans f5,
    hP, ?_, f8, rfl⟩
  unfold IsaWitness.Forms.Impl.LdstKit.pairLoadProg
  rw [h1, h2, h3]
  unfold IsaWitness.Forms.Impl.Mem.accGPRProg
  rw [h4, h5, run_peek, h5', run_test]
  have hl : (featureAt s5'.regs .FEAT_LSE2 && !false) = true := by rw [r5', e5, hlse]; rfl
  rw [ite_eq_left_of_eq_true _ _ (eq_true hl)]
  rw [run_call _ _ _ v t1 (by rw [e5]; exact hc)]
  unfold IsaWitness.Forms.Impl.LdstKit.bigEndProg
  rw [(h6 _), (h7 _), (h8 _), run_peek, e8]
  unfold IsaWitness.Forms.Impl.LdstKit.setPair IsaWitness.Forms.Impl.LdstKit.wbTail
      IsaWitness.Forms.Impl.LdstKit.speTail IsaWitness.Forms.Impl.LdstKit.setX
  rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true),
      ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true),
      run_setRegs, run_setRegs, run_test]
  dsimp only
  rw [← e8]
  split
  · rename_i hs
    rw [run_setRegs]
    simp only [pairWRegs, e8] at hs ⊢
    simp only [hs, ↓reduceIte]
    rfl
  · rename_i hs
    simp only [pairWRegs, e8] at hs ⊢
    simp only [Bool.not_eq_true] at hs
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    rfl

theorem ldpW_readReady
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    {canon inv : InventoryWitnesses} {s sF s0 st : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : ArmFull.__InstrEnc × BitVec 32} {w : BitVec 32} {see : Int}
    (H : S3HypFullG canon inv s c acc) (reach : ReachExec s sF s0 drawn w)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s)
    (hr : st.regs = Register.SEE.set see s0.regs) (hm : st.mem = s0.mem)
    {va : BitVec 64} (hb : ∀ i < 8, (el0ReadByte? s (va + BitVec.ofNat 64 i)).isSome)
    (hn : ∀ i < 8, IsaWitness.Release.Export.ReadReadyView.NormalLeaf st (va + BitVec.ofNat 64 i))
    (hlow : va.toNat + 8 ≤ 2 ^ 55) (tc : Bool) (D : AccessDescriptor) :
    IsaWitness.Std.Leak.ReadReady st va
      (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false tc D
        (Register.SEE.set see s0.regs)) 8 true := by
  let U : State := { s0 with regs := Register.SEE.set see s0.regs }
  have hrU : st.regs = U.regs := hr
  have hmU : st.mem = U.mem := hm
  obtain ⟨bu, mu, eu, -, -⟩ := site_mem see H reach
  obtain ⟨rd, dis, -⟩ := site_view hCL hS4 H reach sep hr hm
  have cst : ∀ x, cfgAt st x = cfgAt U x := fun x =>
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only U st x hrU
  have mo : memOf st = memOf U := by unfold memOf; rw [hmU]
  have rdU : ∀ x, el0ReadByte? U x = el0ReadByte? st x := fun x =>
    (IsaWitness.Cycle.Proof.User.Translation.el0ReadByte_of_cfg cst hmU x).symm
  have disU : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint U :=
    (IsaWitness.Memory.Translation.read_frame (fun x => (cst x).symm) hmU.symm).1 dis
  have hbU : ∀ i < 8, (el0ReadByte? U (va + BitVec.ofNat 64 i)).isSome := fun i hi => by
    rw [rdU, rd]; exact hb i hi
  have hnU : ∀ i < 8, IsaWitness.Release.Export.ReadReadyView.NormalLeaf U (va + BitVec.ofNat 64 i) :=
    fun i hi c' hc' => by
      rw [← cst] at hc'
      have := hn i hi c' hc'
      rwa [mo] at this
  have hNonSec : IsaWitness.Std.UserView.NonSecureCycle U.regs := eu.1.1.1.2
  have hTme : featureAt U.regs .FEAT_TME = false := eu.1.1.2.1.1.2.1
  have hss : IsaWitness.Std.Mem.security0 U.regs = SecurityState.SS_NonSecure := by
    have h1 := hNonSec.1; have h2 := hNonSec.2.1; have h3 := hNonSec.2.2
    unfold IsaWitness.Std.Mem.security0; rw [h1, h2, h3]; rfl
  have htme : IsaWitness.Std.Mem.tmeFlag U.regs = false := by
    simp [IsaWitness.Std.Mem.tmeFlag, hTme]
  have A := dataLoadAcc_accGPR0T tc D U.regs
  have S := accScope_accGPR0T tc D U.regs hss htme
  have M : MachineScope U (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false tc D U.regs) := by
    obtain ⟨c1, sc⟩ := IsaWitness.Std.Cycle.Proof.S3V2Surge.inScope_of_execInvW' bu eu va _
      S.el0 S.nonsecure S.kind S.plain
    refine ⟨?_, sc.execEL0, sc.aarch64, sc.aa64el0, sc.noA32, sc.curSS, sc.noSPE, sc.debugQuiet⟩
    intro x c' hc'
    obtain ⟨c2, sc2⟩ := IsaWitness.Std.Cycle.Proof.S3V2Surge.inScope_of_execInvW' bu eu x _
      S.el0 S.nonsecure S.kind S.plain
    rw [sc2.cfg] at hc'; cases hc'; exact sc2.s1on
  have R := readReady_of_view U va _ 8 true bu mu disU A S M hbU
    (fun _ i hi => unalignedReadOk_of_normal (hbU i hi) (hnU i hi)) (by decide) (by decide)
    (by intro h; cases tc <;> simp [IsaWitness.Std.Mem.accGPR0, IsaWitness.Std.Mem.accGPR] at h)
    hlow
  exact readReady_congr hrU hmU R

theorem pairOffW {s : State} {pc : BitVec 64} {w : BitVec 32} {x : LdpOffset.Fields}
    {lo hi : BitVec 32} (r : Ready s pc w) (g : PairWGuard s w x lo hi) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      PairResult s t x (Sail.BitVec.zeroExtend lo 64) (Sail.BitVec.zeroExtend hi 64) := by
  obtain ⟨c, acc, F, B⟩ := r.start
  have H := B.H
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  let see := LdpOffset.form.seeIndex
  let body := IsaWitness.Forms.Impl.LdstKit.pairLoadProg 32 false x.Rn x.Rt x.Rt2
    (LdpOffset.offset x) false false false false (LdpOffset.tc x)
  have hdsz : LdpOffset.dsz x = 32 := by simp [LdpOffset.dsz, g.sf]
  have shape : ∀ k ∈ LdpOffset.data.cases, BtiShape see [] body (k.prog Rat x) := by
    intro k hk
    rcases List.mem_cons.mp hk with rfl | h
    · exact ⟨false, by simp [IsaWitness.Forms.Impl.EodCases.caseB, LdpOffset.D,
        LdpOffset.ovWB, g.ov, hdsz, IsaWitness.Forms.Impl.LdstKit.pairOverlapLD,
        IsaWitness.Forms.Impl.LdstKit.ldpOverlap, IsaWitness.Forms.Impl.EodCases.eodW, body]; rfl⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨true, by simp [IsaWitness.Forms.Impl.EodCases.caseB, LdpOffset.D,
          LdpOffset.ovWB, g.ov, hdsz, IsaWitness.Forms.Impl.LdstKit.pairOverlapLD,
          IsaWitness.Forms.Impl.LdstKit.ldpOverlap, IsaWitness.Forms.Impl.EodCases.eodW,
          IsaWitness.Forms.Impl.EodCases.bteCall, body]; rfl⟩
      · cases h
  obtain ⟨sep, hb, hn, hlow⟩ := g.view
  have go : ∀ a, AtExec s w a → ∀ p, BtiShape see [] body p →
      ∃ b, p.run a = .ok () b ∧ Mid (PairWLoaded s x lo hi) a b := by
    intro a hr p hp
    obtain ⟨sf, draw, reach⟩ := hr
    have hbti := site_bti hS4 see H reach g.bt
    obtain ⟨-, -, -, hbe, hlse⟩ := site_mem see H reach
    have hspA : x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad
        (Register.SEE.set see a.regs) = false := fun h31 => by
      have hsp := (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) reach).2.2.2.1
      unfold IsaWitness.Forms.Impl.LdstKit.spBad
      rw [show (Register.SEE.set see a.regs).SP_EL0 = a.regs.SP_EL0 from rfl, hsp,
        show (seeReset s).regs.SP_EL0 = s.regs.SP_EL0 from rfl, g.sp h31, Bool.and_false]
    obtain ⟨z, hz, ez, mz⟩ := btiShape_run _ _ _ _ hp a (fun t e => by
      unfold btiFault at hbti ⊢; rw [e]; exact hbti)
    have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn a.regs = IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn (seeReset s).regs := by
      have hg : a.regs.gpr = (seeReset s).regs.gpr :=
        (site_view hCL hS4 H reach sep (st := { a with regs := Register.SEE.set see a.regs }) rfl rfl).2.2
      have hsp := (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) reach).2.2.2.1
      exact KitLdpPost.baseVal_congr x.Rn hg hsp
    have hbase_s : IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn a.regs + LdpOffset.offset x =
        IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + LdpOffset.offset x := by
      rw [hbase]; unfold seeReset; rw [KitLdpPost.baseVal_see]
    obtain ⟨st, v, u, b, est, mst, ⟨hv, hveq⟩, hok, hmem, hreg⟩ :=
      pairLoadW_run x.Rn x.Rt x.Rt2 (LdpOffset.offset x) (LdpOffset.tc x) z
        (fun h => by rw [ez]; exact hspA h) (by rw [ez]; exact hlse)
        IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
        (fun v st t => PlannedReadPost st (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + LdpOffset.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 32) v t ∧ v = (pair8 lo hi).cast (by decide))
        (fun st D e m => by
          have hst_e : st.regs = Register.SEE.set see a.regs := e.trans ez
          have hst_m : st.mem = a.mem := m.trans mz
          have hrr := ldpW_readReady hCL hS4 H reach sep hst_e hst_m
            (fun i hi => by rw [hb i hi]; rfl)
            (fun i hi => IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_site
              hCL hS4 H reach hst_e hst_m (hn i hi))
            hlow (LdpOffset.tc x) D
          have hva_z : IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn z.regs + LdpOffset.offset x =
              IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + LdpOffset.offset x := by
            rw [ez, KitLdpPost.baseVal_see, hbase_s]
          rw [hva_z]
          have hrr' : IsaWitness.Std.Leak.ReadReady st
              (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + LdpOffset.offset x)
              (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false (LdpOffset.tc x) D z.regs)
              (IsaWitness.Forms.Impl.LdstKit.pbytes2 32) true := by
            rw [ez]; exact hrr
          obtain ⟨v, t, hrun, post⟩ := plannedRead_run hrr'
          obtain ⟨rd, dis, -⟩ := site_view hCL hS4 H reach sep hst_e hst_m
          have hr' : ∀ i < 8, (el0ReadByte? st (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + LdpOffset.offset x +
              BitVec.ofNat 64 i)).isSome := fun i hi => by rw [rd, hb i hi]; rfl
          have pv := plannedRead_view (n := 8) (v := v) post dis hr' (fun _ i hi =>
            unalignedReadOk_of_normal (hr' i hi)
              (IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_site
                hCL hS4 H reach hst_e hst_m (hn i hi)))
          have hve : (v : BitVec (8 * 8)) = pair8 lo hi := eq_of_bytes fun i hi' =>
            Option.some.inj ((pv i hi').symm.trans ((rd _).trans (hb i hi')))
          exact ⟨v, t, hrun, post, hve⟩)
    rw [hv.1, est, ez] at hreg
    obtain ⟨ep, eb, es, hk⟩ := pairWRegs_frame x.Rt x.Rt2 v (Register.SEE.set see a.regs)
    refine ⟨b, hz.trans hok, ?_⟩
    constructor
    · rw [hreg]; exact ep
    · rw [hreg]; exact eb
    · rw [hreg]; exact es
    · constructor
      · rw [hreg]; exact userKeptV1_trans ⟨userKept_see _ _, extraKept_see _ _⟩ hk
      · rw [hreg, pairWRegs_gpr x.Rt x.Rt2 g.rt g.rt2 lo hi v _ hbe hveq]; rfl
      · have hsv := site_view hCL hS4 H reach sep (est.trans ez) (mst.trans mz)
        obtain ⟨-, cfg, -⟩ := IsaWitness.Std.SveV1.fetchTaken hCL hS4 (reachFetchHyp H) reach
        obtain ⟨-, -, -, -, -, hfr⟩ := hv.2
        refine ⟨u, hmem, fun q hq => (hfr hsv.2.1 q hq).trans (hsv.1 q), fun q => ?_⟩
        exact ((IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
          st u q hv.1).trans
          ((IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
            { a with regs := Register.SEE.set see a.regs } st q (est.trans ez)).trans
            (IsaWitness.ModelIface.Step.S3Undef.Facts.see_cfgAt a _ q))).trans (cfg q)
  obtain ⟨t, cyc, a, b, f, post⟩ := straight r g.nr g.av LdpOffset.data rfl g.cf x g.enc _ shape
    (PairWLoaded s x lo hi) go
  exact ⟨t, cyc.1, cyc.2.2.2, post.finish f cyc r.el⟩

end CertiFFI.Card.Walk.Pair32
end
