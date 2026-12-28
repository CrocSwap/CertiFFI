/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.OpStep
public import CertiFFI.Card.Walk.Straight
import IsaWitness.Release.Export.UserSveReached

/-! Register branches share a two-successor step. The test depends only on
the GPR snapshot, and both arms preserve the snapshot and readable bytes. -/
open IsaWitness.Release.Export.CardCycle (FormRunOkAt)
open IsaWitness.Release.Export.KitBranch (ProfKeeps branchProg_run_K notTaken_run_K pc_bt_of_ambient userKeptV1_cycle)
open IsaWitness.Release.Export.SvebM1b (UserKeptV1 btiCases_shapeG btiShape_run case_transfer extraKept_of_ambient gpr_of_ambient gpr_of_endAgree gpr_of_projRegs hfw_of_fetch kit_hend_of normAddr_id retWrite site_bti userKeptV1_trans userKept_of_ambient)
open IsaWitness.Release.Export.Proof (projRegs_of_execForm)
open IsaWitness.Release.Export.SvebM1b (BtiShape)
open IsaWitness.Release.Export.SvebM1b (canon_eq_full reachFetchHyp reach_regs run_peek run_test site_mem)
open IsaWitness.Release.Export.Walk (AtExec)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.OpStep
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
open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.CardCycle


open IsaWitness.Forms IsaWitness.Cycle.Proof.User
open IsaWitness.Release.Export.KitBranch IsaWitness.Release.Export.ExcCallOk
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open IsaWitness.Forms.Impl.Forms
open KitMem S3Rebuild CycleKeepsUser

local macro "uk_rfl" : tactic =>
  `(tactic| exact
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩)

def tbzIsZero (b5 : BitVec 1) (b40 rt : BitVec 5) (g : Vector (BitVec 64) 31) : Bool :=
  Branch.BitTest.bitMatches 0#1 b5 b40 (Branch.Compare.operand b5 rt.toNat (IsaWitness.Release.Export.KitL1.onGpr g))

private def testProg {n : Nat} (take : Regs → Bool) (imm : BitVec n) : Prog :=
  IsaWitness.Forms.Impl.SimdAccess.testRegs take
    (Prog.peek (fun r => Table.destination r._PC imm) fun addr =>
      Branch.branchProg addr .BranchType_DIR true)
    Branch.Cond.notTaken

private theorem test_run_K {n : Nat} (take : Regs → Bool) (imm : BitVec n)
    (s : State) (K : State → Prop)
    (hK0 : ∀ st : State, st.regs = s.regs → st.mem = s.mem → K st)
    (hK : ∀ st : State, st.regs = Register.Branchtypetaken.set .BranchType_DIR s.regs →
      st.mem = s.mem → K st)
    (hprof : ProfKeeps K) :
    ∃ t, (testProg take imm).run s = .ok () t ∧
      ∃ u, K u ∧ t.mem = u.mem ∧
      (take s.regs = true →
        t.regs = retWrite (Impl.Forms.Branch.normalizedAddress
          (Register.Branchtypetaken.set .BranchType_DIR s.regs)
          (Table.destination s.regs._PC imm)) u.regs) ∧
      (take s.regs = false →
        t.regs = u.regs) := by
  unfold testProg Impl.SimdAccess.testRegs
  rw [run_test]
  split
  · rename_i hc
    rw [run_peek]
    obtain ⟨t, ht, u, ku, et, mt⟩ := branchProg_run_K (Table.destination s.regs._PC imm)
      .BranchType_DIR true s K hK hprof
    refine ⟨t, ht, u, ku, mt, fun _ => et, fun hf => ?_⟩
    simp only [hf] at hc; cases hc
  · rename_i hc
    obtain ⟨t, ht, kt⟩ := notTaken_run_K s K hK0 hprof
    exact ⟨t, ht, t, kt, rfl, fun ht' => absurd ht' (by simpa using hc), fun _ => rfl⟩


private structure TestPost {n : Nat} (take : Regs → Bool) (imm : BitVec n)
    (see : Int) (a b : State) : Prop where
  kept : UserKeptV1 a.regs b.regs
  gpr : b.regs.gpr = a.regs.gpr
  mem : b.mem = a.mem
  taken : take a.regs = true →
    b.regs._PC = Branch.normalizedAddress
      (Register.Branchtypetaken.set .BranchType_DIR (Register.SEE.set see a.regs))
      (Table.destination a.regs._PC imm) ∧ Register.__BranchTaken.get b.regs = true
  fall : take a.regs = false →
    b.regs._PC = a.regs._PC ∧ Register.__BranchTaken.get b.regs = false

private theorem testStepTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D) (x : D.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hcf : classifyForm w = some f) (hx : D.encode x = w)
    {n : Nat} (imm : BitVec n) (take : Regs → Bool) (cond : Bool)
    (congr : ∀ {a b : Regs}, a.gpr = b.gpr → take a = take b)
    (hcond : take (IsaWitness.Release.Export.KitL1.onGpr g) = cond)
    (hc : ∀ k ∈ D.cases, BtiShape f.seeIndex [] (testProg take imm) (k.prog Rat x))
    (hlow : (Table.destination pc imm).toNat < 2 ^ 55)
    (hnext : (if cond then Table.destination pc imm else pc + 4#64) = nextPC) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V) (atState s₀ g sp none V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst w'
  have rg := regGuardOf cur hw nr
  have r := cur.ready
  obtain ⟨c, acc, _, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  let shape := BtiShape f.seeIndex [] (testProg take imm)
  have run : ∀ a, AtExec s w a → ∀ p, shape p →
      ∃ b, p.run a = .ok () b ∧ TestPost take imm f.seeIndex a b := by
    rintro a ⟨sf, drawn, hre⟩ p hp
    have hb0 := site_bti IsaWitness.Export.S4.s4_fetchInstr f.seeIndex B.H hre rg.bt
    have hR0 : StepReady a :=
      (IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp H) hre H.memCfg).1.1
    obtain ⟨-, -, eu, -, -⟩ := site_mem f.seeIndex H hre
    have hSR : StepReady
        { a with regs := Register.SEE.set f.seeIndex a.regs } :=
      eu.1.1.1.1
    have hbX : Register.__BranchTaken.get a.regs = false :=
      (IsaWitness.Std.SveV1.reachedPc ⟨H.ready, H.hacc, H.tr, H.noResidual, H.noStep,
        H.hnoReset, H.hnoIllegal, H.syncCfg, H.nonSecure, H.hdataBacked⟩ hre).2
    have hWK := IsaWitness.Export.BranchWriteKeep.stepReady_dir a
      f.seeIndex .BranchType_DIR (fun h => by cases h) hR0
    let K : State → Prop := fun st => StepReady st ∧ st.regs.gpr = a.regs.gpr ∧
      st.mem = a.mem ∧ st.regs._PC = a.regs._PC ∧ Register.__BranchTaken.get st.regs = false ∧
      UserKeptV1 a.regs st.regs
    have hprofK : ProfKeeps K := fun st op ⟨hs, hg, hmm, hp, hb, hu⟩ => by
      obtain ⟨t2, run, mem, tags, ev, -, rest⟩ :=
        IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.profileOff st op hs.off hs.user
      have dbg :=
        IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.call_profile_readinessDebug_of_off
          hs.off op run
      obtain ⟨ep, eb⟩ := pc_bt_of_ambient rest
      exact ⟨t2, run, IsaWitness.Std.UserView.CycleExecuteFrames.stepReady_of_quiet hs mem
        tags ev rest dbg, (gpr_of_ambient rest).trans hg, mem.trans hmm, ep.trans hp,
        eb.trans hb, userKeptV1_trans hu ⟨userKept_of_ambient rest, extraKept_of_ambient rest⟩⟩
    obtain ⟨s', hrun, e', m'⟩ := btiShape_run _ _ _ _ hp a (by
      intro y hy
      unfold btiFault at hb0 ⊢
      rw [hy]; exact hb0)
    obtain ⟨t1, hok, u', ⟨-, ug, um, up, ub, uk⟩, hm, htk, hnt⟩ :=
      test_run_K take imm s' K
        (fun st h1 h2 => ⟨IsaWitness.Std.UserView.CycleReads.stepReady_same_regs
          (s := { a with regs := (Register.SEE.set f.seeIndex
            a.regs) }) (by rw [h1, e']) hSR,
          by rw [h1, e']; rfl, h2.trans m', by rw [h1, e']; rfl, by rw [h1, e']; exact hbX,
          by rw [h1, e']; uk_rfl⟩)
        (fun st h1 h2 => ⟨IsaWitness.Std.UserView.CycleReads.stepReady_same_regs
          (s := { a with regs := (Register.Branchtypetaken.set .BranchType_DIR
            (Register.SEE.set f.seeIndex a.regs)) })
            (by rw [h1, e']) hWK,
          by rw [h1, e']; rfl, h2.trans m', by rw [h1, e']; rfl, by rw [h1, e']; exact hbX,
          by rw [h1, e']; uk_rfl⟩)
        hprofK
    have htest : take s'.regs = take a.regs := congr (by rw [e']; rfl)
    refine ⟨t1, hrun.trans hok, ?_, ?_, hm.trans um, fun h => ?_, fun h => ?_⟩
    · cases h : take s'.regs
      · rw [hnt h]; exact uk
      · rw [htk h]; exact userKeptV1_trans uk (by uk_rfl)
    · cases h : take s'.regs
      · rw [hnt h]; exact ug
      · rw [htk h]; exact ug
    · rw [htk (htest.trans h), e']; exact ⟨rfl, rfl⟩
    · rw [hnt (htest.trans h)]; exact ⟨up, ub⟩
  have exec : ∀ {a e : State} {d : DecodedForm fullInventory} {cs : Case d.witness.spec.Fields},
      AtExec s w a → ExecForm Rat fullInventory w a e d cs →
      e = a ∧ ∃ b, (cs.prog Rat d.fields).run e = .ok () b ∧ TestPost take imm f.seeIndex e b := by
    intro a e d cs hr hf
    have go := fun (d' : DecodedForm fullInventory) (hd : classify fullInventory w = some d')
        (k : Case d'.witness.spec.Fields) (hk : k ∈ d'.witness.spec.cases) =>
      run a hr _ (case_transfer I₀ rfl (real := Rat) H.invCanon f D hdata w hcf x hx shape hc d' hd k hk)
    obtain ⟨hcs, _, harm⟩ := hf
    rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0, _, hd0, hc0, _, herr, _⟩
    · exact ⟨rfl, go d hd cs hcs⟩
    · obtain ⟨_, hok, _⟩ := go d0 hd0 c0 hc0
      rw [hok] at herr
      cases herr
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have arm : FormRunOkAt Rat fullInventory (seeReset s) w := by
    intro sf a e drawn d cs hr hf
    obtain ⟨he, b, hb, post⟩ := exec ⟨sf, drawn, hr⟩ hf
    refine ⟨b, hb, ?_⟩
    rw [post.kept.1.2.1, he, (reach_regs hS4 H hr).2.2]
    exact r.el
  obtain ⟨t, cyc⟩ := IsaWitness.Release.Export.Walk.Ready.progress r nr arm
  obtain ⟨_, h1, h2⟩ := Step.cycle_hops B rg.av cyc
  have cfg : ∀ q, cfgAt t q = cfgAt (seeReset s) q := by
    intro q
    rw [← IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset t q]
    exact (h2.2 q).trans (h1.2 q)
  have hend := kit_hend_of (w := w) H B.hcs B.hWR B.hRS cyc.1
  have hout := cyc.2.1
  cases hout with
  | exc cls h => exact absurd h (cyc.2.2.1 cls)
  | instr v sFetch a e b d cs hform hfetch hexec hmid he _ =>
    have hword := hfw_of_fetch B.hfetch _ _ hfetch
    subst v
    have ha := hend a e b d cs hform hexec
    obtain ⟨hes, y, hok, post⟩ := exec hexec hform
    have hm : (cs.prog Rat d.fields).run e = .ok () b := by
      rcases hmid with h | ⟨h, _⟩
      · exact h
      · rw [hok] at h; cases h
    rw [hok] at hm
    cases hm
    subst e
    obtain ⟨sF, drawn, hre⟩ := hexec
    have hp := projRegs_of_execForm IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
      ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
      (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl) (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
      H hre hform
    have hbr := IsaWitness.Std.SveV1.reachedPc ⟨H.ready, H.hacc, H.tr, H.noResidual, H.noStep,
      H.hnoReset, H.hnoIllegal, H.syncCfg, H.nonSecure, H.hdataBacked⟩ hre
    have hps := (reach_regs hS4 H hre).2.2
    have hk := userKeptV1_cycle hp hps r.el post.kept (ha hok)
    have hg : a.regs.gpr = s.regs.gpr := gpr_of_projRegs hp
    have ht : take a.regs = cond :=
      (congr (b := IsaWitness.Release.Export.KitL1.onGpr g) (hg.trans hSt.2.1)).trans hcond
    have hpc : a.regs._PC = pc := hbr.1.trans atPC
    have htpc : t.regs._PC = nextPC := by
      rw [he.pcAdvance, ← hnext, ← ht]
      cases h : take a.regs
      · obtain ⟨ep, eb⟩ := post.fall h
        simp only [eb, Bool.false_eq_true, ↓reduceIte, ep, hpc]
      · obtain ⟨ep, eb⟩ := post.taken h
        simp only [eb, ↓reduceIte, ep, hpc, normAddr_id _ _ hlow]
    have frame := Step.bytes_of_reach IsaWitness.Export.C2.cfgAtControlLocal
      IsaWitness.Export.S4.s4_fetchInstr H hre rg.sep (he.memPreserved.trans post.mem) cfg
    obtain ⟨run, hAt'⟩ := Region.stepNoWrite good mem nextMem atPC cur hw cyc htpc
      hk.2 hk.1.2.2.2.2.2.2 (fun q _ => frame q)
    refine ⟨t, .succ cyc (.zero _), run, hAt', hSt.1.trans run.walk, ?_, ?_, trivial, ?_⟩
    · rw [gpr_of_endAgree (ha hok), post.gpr, hg, hSt.2.1]
    · exact hk.1.1.trans hSt.2.2.1
    · intro q hq
      rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, frame q]
      exact hSt.2.2.2.2 q hq

theorem tbz_taken_eq (base entry : BitVec 64) (idx tgt : Nat) (imm14 : BitVec 14)
    (h : Table.destination (BitVec.ofNat 64 (4 * idx)) imm14 = BitVec.ofNat 64 (4 * tgt)) :
    Table.destination (base + entry + BitVec.ofNat 64 (4 * idx)) imm14 =
      base + entry + BitVec.ofNat 64 (4 * tgt) := by
  unfold Table.destination at h ⊢
  rw [BitVec.add_assoc, h]

theorem stepCbnzTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : Branch.CBNZ.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (cf : classifyForm w = some Branch.CBNZ.form)
    (enc : Branch.CBNZ.encode x = w)
    (hlow : (Table.destination pc x.imm19).toNat < 2 ^ 55)
    (hnext : (if (!cbzIsZero x.sf x.Rt g) then Table.destination pc x.imm19 else pc + 4#64) = nextPC) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V) (atState s₀ g sp none V) := by
  refine testStepTimed good det Branch.CBNZ.data rfl x mem nextMem hw nr cf enc
    x.imm19 (fun r => IsZero (Branch.Compare.operand x.sf x.Rt.toNat r) == false) _ ?_ ?_
    (btiCases_shapeG Branch.CBNZ.exec _ [] x _ rfl Rat) hlow hnext
  · intro a b h
    simp only [Branch.Compare.operand, Branch.Compare.gprValue, h]
  · simp [cbzIsZero]

theorem stepCbnz {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : Branch.CBNZ.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (cf : classifyForm w = some Branch.CBNZ.form)
    (enc : Branch.CBNZ.encode x = w)
    (hlow : (Table.destination pc x.imm19).toNat < 2 ^ 55)
    (hnext : (if (!cbzIsZero x.sf x.Rt g) then Table.destination pc x.imm19 else pc + 4#64) = nextPC) :
    Contract E pc nextPC (atState s₀ g sp fl V) (atState s₀ g sp none V) :=
  Timed.forget (stepCbnzTimed good det x mem nextMem hw nr cf enc hlow hnext)

theorem stepTbzTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : Branch.TBZ.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (cf : classifyForm w = some Branch.TBZ.form)
    (enc : Branch.TBZ.encode x = w)
    (hlow : (Table.destination pc x.imm14).toNat < 2 ^ 55)
    (hnext : (if tbzIsZero x.b5 x.b40 x.Rt g then Table.destination pc x.imm14 else pc + 4#64) = nextPC) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V) (atState s₀ g sp none V) := by
  refine testStepTimed good det Branch.TBZ.data rfl x mem nextMem hw nr cf enc
    x.imm14 (fun r => Branch.BitTest.bitMatches 0#1 x.b5 x.b40 (Branch.Compare.operand x.b5 x.Rt.toNat r)) _ ?_ ?_
    (btiCases_shapeG Branch.TBZ.exec _ [] x _ rfl Rat) hlow hnext
  · intro a b h
    simp only [Branch.Compare.operand, Branch.Compare.gprValue, h]
  · rfl

theorem stepTbz {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : Branch.TBZ.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (cf : classifyForm w = some Branch.TBZ.form)
    (enc : Branch.TBZ.encode x = w)
    (hlow : (Table.destination pc x.imm14).toNat < 2 ^ 55)
    (hnext : (if tbzIsZero x.b5 x.b40 x.Rt g then Table.destination pc x.imm14 else pc + 4#64) = nextPC) :
    Contract E pc nextPC (atState s₀ g sp fl V) (atState s₀ g sp none V) :=
  Timed.forget (stepTbzTimed good det x mem nextMem hw nr cf enc hlow hnext)

theorem stepTbnzTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : Branch.TBNZ.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (cf : classifyForm w = some Branch.TBNZ.form)
    (enc : Branch.TBNZ.data.encode x = w)
    (hlow : (Table.destination pc x.imm14).toNat < 2 ^ 55)
    (hnext : (if (!tbzIsZero x.b5 x.b40 x.Rt g) then Table.destination pc x.imm14 else pc + 4#64) = nextPC) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V) (atState s₀ g sp none V) := by
  refine testStepTimed good det Branch.TBNZ.data rfl x mem nextMem hw nr cf enc
    x.imm14 (fun r => Branch.BitTest.bitMatches 1#1 x.b5 x.b40 (Branch.Compare.operand x.b5 x.Rt.toNat r)) _ ?_ ?_
    (btiCases_shapeG Branch.TBNZ.exec _ [] x _ rfl Rat) hlow hnext
  · intro a b h
    simp only [Branch.Compare.operand, Branch.Compare.gprValue, h]
  · have flip : ∀ v : BitVec 1, (v == 1#1) = (!(v == 0#1)) := by decide +kernel
    unfold tbzIsZero Branch.BitTest.bitMatches
    exact flip _

theorem stepTbnz {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : Branch.TBNZ.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (cf : classifyForm w = some Branch.TBNZ.form)
    (enc : Branch.TBNZ.data.encode x = w)
    (hlow : (Table.destination pc x.imm14).toNat < 2 ^ 55)
    (hnext : (if (!tbzIsZero x.b5 x.b40 x.Rt g) then Table.destination pc x.imm14 else pc + 4#64) = nextPC) :
    Contract E pc nextPC (atState s₀ g sp fl V) (atState s₀ g sp none V) :=
  Timed.forget (stepTbnzTimed good det x mem nextMem hw nr cf enc hlow hnext)

end CertiFFI.Card.Walk.OpStep
end
