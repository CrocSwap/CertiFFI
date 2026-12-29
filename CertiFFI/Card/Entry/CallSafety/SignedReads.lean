/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.OpStepMem
public import IsaWitness.Release.Export.TwoRunReadPair
public import IsaWitness.Release.Export.TwoRunClz
public import IsaWitness.Release.Export.TwoRunStepParts

/-! Scalar reads with one or two sign-extended results. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.SignedReads
open CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model Sail ArmFull
open IsaWitness.Release.Export.SvebM1b
open IsaWitness.Release.Export.Walk (AtExec Ready)
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf unalignedReadOk_of_normal)
open IsaWitness.Release.Export.KitLoad (plannedReadU_run)
open IsaWitness.Release.Export.TwoRunStepParts.SignedReads
open IsaWitness.Release.Export.Walk.Site (ldr_readReadyN)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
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
attribute [local instance] IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts

structure Stage (s₀ : State) (x : StateSnap) (s a u : State) (pc : BitVec 64)
    (w : BitVec 32) (see : Int) : Prop where
  pre : atSnap s₀ x s
  ready : Ready s pc w
  sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)
  exec : AtExec s w a
  regs : u.regs = Register.SEE.set see a.regs
  mem : u.mem = a.mem
  idle : Register.SPESampleInFlight.get u.regs = false
  pos : u.regs._PC = pc
  gpr : u.regs.gpr = x.g
  sp : u.regs.SP_EL0 = x.sp

structure Effect (s : State) (y : StateSnap) (a b : State) : Prop where
  gpr : b.regs.gpr = y.g
  sp : b.regs.SP_EL0 = y.sp
  vec : b.regs._Z = a.regs._Z
  extra : ExtraKept a.regs b.regs
  read : ∃ t, b.mem = t.mem ∧ Preserved s t

variable {s₀ s a u b st : State} {x y : StateSnap} {pc nextPC : BitVec 64}
  {w nextW : BitVec 32} {see : Int} {E : Env}

theorem timed (good : E.Safe) (det : CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    {f : Form} (D : FormData f) (hd : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (cf : classifyForm w = some f) (fields : D.Fields) (enc : D.encode fields = w)
    (body : Prog) (shape : ∀ c ∈ D.cases, BtiShape f.seeIndex [] body (c.prog Rat fields))
    (fl : y.fl = x.fl) (vm : y.V = x.V)
    (go : ∀ s a u, Stage s₀ x s a u pc w f.seeIndex →
      ∃ b, body.run u = .ok () b ∧ Mid (Effect s y) a b) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ y) := by
  intro s enter pre
  obtain ⟨pos, w', mem', cur⟩ := enter
  obtain rfl := det pc w' w mem' mem
  have guard := regGuardOf cur hw nr
  obtain ⟨_, _, _, B⟩ := cur.ready.start
  have s4 := IsaWitness.Export.S4.s4_fetchInstr
  have casesRun : ∀ a, AtExec s w' a → ∀ p, BtiShape f.seeIndex [] body p →
      ∃ b, p.run a = .ok () b ∧ Mid (Effect s y) a b := by
    rintro a ⟨sf, draw, reach⟩ p hp
    have hb := site_bti s4 f.seeIndex B.H reach guard.bt
    obtain ⟨u, hu, eu, mu⟩ := btiShape_run _ _ _ _ hp a (fun t e => by
      unfold btiFault at hb ⊢
      rw [e]; exact hb)
    rw [hu]
    have pv := IsaWitness.Std.SveV1.prefixView s4 (reachFetchHyp B.H) reach
    refine go s a u ⟨pre, cur.ready, guard.sep, ⟨sf, draw, reach⟩, eu, mu, ?_, ?_, ?_, ?_⟩
    · rw [eu]; exact (IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp B.H) reach B.H.memCfg).1.1.off.speIdle
    · rw [eu]; exact (reach_regs s4 B.H reach).2.1.trans pos
    · rw [eu]; exact pv.2.2.1.trans pre.2.1
    · rw [eu]; exact pv.2.2.2.1.trans pre.2.2.1
  obtain ⟨t, cyc, a, b, fr, out⟩ := straight cur.ready nr guard.av D hd cf fields enc
    (BtiShape f.seeIndex [] body) shape (Effect s y) casesRun
  have kept := IsaWitness.Release.Export.KitL1.kept_of_endAgree fr.agree
  have vec (i : Fin 32) : (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128 := by
    rw [kept.2.1, out.vec]
    exact congrFun (congrArg UserRegs.vlow fr.proj) i
  have bytes (q : BitVec 64) : el0ReadByte? t q = el0ReadByte? (seeReset s) q := by
    obtain ⟨z, hm, view⟩ := out.read
    rw [IsaWitness.Cycle.Proof.User.Translation.el0ReadByte_of_cfg
      (fun v => (fr.cfg v).trans (view.cfg v).symm) (fr.mem.trans hm) q]
    exact view.bytes q
  have extra := extraKept_trans (extraKept_of_prefix fr.proj fr.ps)
    (extraKept_trans out.extra (extraKept_of_endAgree fr.agree))
  obtain ⟨path, after⟩ := stepNoWrite good mem nextMem pos cur hw cyc
    (fr.pc.trans (by rw [pos,hnext])) extra vec (fun q _ => bytes q)
  refine ⟨t, .succ cyc (.zero _), path, after, pre.1.trans path.walk,
    (gpr_of_endAgree fr.agree).trans out.gpr, kept.1.trans out.sp, ?_, ?_⟩
  · rw [fl]
    exact flagsMatch_of_eq pre.2.2.2.1 fr.flags.1 fr.flags.2.1 fr.flags.2.2.1 fr.flags.2.2.2
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, bytes, vm]
    exact pre.2.2.2.2 q hq

variable {va vb : BitVec 64} {d e : BitVec 32} {acc : AccessDescriptor}
theorem Stage.word (site : Stage s₀ x s a u pc w see) (read : ReadOK s₀ x.V va 4 d)
    (er : st.regs = u.regs) (em : st.mem = u.mem) (tc : Bool) (D : AccessDescriptor) :
    Preserved s st ∧ Word s st va d (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false tc D u.regs) := by
  obtain ⟨_, _, _, B⟩ := site.ready.start
  obtain ⟨_, _, reach⟩ := site.exec
  have cl := IsaWitness.Export.C2.cfgAtControlLocal
  have s4 := IsaWitness.Export.S4.s4_fetchInstr
  have hr := er.trans site.regs
  have hm := em.trans site.mem
  obtain ⟨rd, dis, _⟩ := site_view cl s4 B.H reach site.sep hr hm
  obtain ⟨_, cfg, _⟩ := IsaWitness.Std.SveV1.fetchTaken cl s4 (reachFetchHyp B.H) reach
  have hb := bytes_of_readOK site.pre read
  have hn : ∀ i < 4, NormalLeaf st (va + BitVec.ofNat 64 i) := fun i hi =>
    IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_site cl s4 B.H reach hr hm (site.pre.1.normal (read.normal i hi))
  refine ⟨⟨dis, rd, fun q => ?_⟩, ?_, hn, hb⟩
  · exact ((IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
      { a with regs := Register.SEE.set see a.regs } st q hr).trans
      (IsaWitness.ModelIface.Step.S3Undef.Facts.see_cfgAt a _ q)).trans (cfg q)
  · rw [site.regs]
    exact ldr_readReadyN cl s4 B.H reach site.sep hr hm (n := 4) (by decide)
      (fun i hi => by rw [hb i hi]; rfl) hn read.low tc D

open IsaWitness.Forms.Impl.Forms.AddSubShift (writeX64)
open IsaWitness.Release.Export.KitL1 (writeX64_gprA writeX64_kept extraKept_writeX64S)

structure Changes (a : State) (x : StateSnap) (r : Regs) : Prop where
  pc : r._PC = a.regs._PC
  bt : Register.__BranchTaken.get r = Register.__BranchTaken.get a.regs
  ps : r.PSTATE = a.regs.PSTATE
  idle : Register.SPESampleInFlight.get r = false
  gpr : r.gpr = x.g
  sp : r.SP_EL0 = x.sp
  vec : r._Z = a.regs._Z
  extra : ExtraKept a.regs r

theorem Stage.beginRegs (site : Stage s₀ x s a u pc w see) : Changes a x u.regs := by
  refine ⟨?_, ?_, ?_, site.idle, site.gpr, site.sp, ?_, ?_⟩ <;> rw [site.regs]
  all_goals first | rfl | exact extraKept_see _ _

def put (x : StateSnap) (rd : BitVec 5) (v : BitVec 64) : StateSnap :=
  { x with g := x.g.setIfInBounds rd.toNat v }

theorem Changes.putReg {r : Regs} (h : Changes a x r) (rd : BitVec 5) (v : BitVec 64) :
    Changes a (put x rd v) (writeX64 rd v r) := by
  obtain ⟨ps, sp, vec, _⟩ := writeX64_kept rd v r
  refine ⟨?_, ?_, ps.trans h.ps, ?_, (writeX64_gprA _ _ _).trans (by rw [h.gpr]; rfl),
    sp.trans h.sp, vec.trans h.vec, extraKept_trans h.extra (extraKept_writeX64S _ _ _)⟩
  all_goals unfold writeX64; split
  all_goals first | exact h.pc | exact h.bt | exact h.idle

theorem Changes.finish {t : State} (h : Changes a y st.regs) (p : Preserved s t) (hm : st.mem = t.mem) :
    ∃ b, IsaWitness.Forms.Impl.LdstKit.speTail.run st = .ok () b ∧ Mid (Effect s y) a b := by
  refine ⟨st, ?_, h.pc, h.bt, h.ps, h.gpr, h.sp, h.vec, h.extra, t, hm, p⟩
  unfold IsaWitness.Forms.Impl.LdstKit.speTail
  rw [run_test, h.idle]
  rfl

open IsaWitness.Release.Export.TwoRunClz
open IsaWitness.Forms.Impl.Forms.LoadStore

theorem Stage.literal (site : Stage s₀ x s a u pc w see) (rt : BitVec 5) (off : BitVec 64)
    (read : ReadOK s₀ x.V (pc + off) 4 d) :
    ∃ b, (IsaWitness.Forms.Impl.LdstKit.litProg 4 true rt off).run u = .ok () b ∧
      Mid (Effect s (put x rt (d.signExtend 64))) a b := by
  obtain ⟨u1, h1, r1, m1⟩ := run_bump 4462 u
  obtain ⟨D, u2, h2, r2, m2⟩ := run_choose 769 _ IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor u1
  obtain ⟨u3, h3, r3, m3⟩ := run_skip IsaWitness.Forms.Impl.Mem.accSites u2
  have er := r3.trans (r2.trans r1)
  have em := m3.trans (m2.trans m1)
  obtain ⟨p, word⟩ := site.word read er em false D
  obtain ⟨t, rd, regs, preserved, _⟩ := word.take p
  have h : Changes a x t.regs := (regs.trans er).symm ▸ site.beginRegs
  let z := { t with regs := writeX64 rt (d.signExtend 64) t.regs }
  obtain ⟨b, tail, post⟩ := Changes.finish (st := z) (h.putReg rt (d.signExtend 64)) preserved rfl
  refine ⟨b, ?_, post⟩
  unfold IsaWitness.Forms.Impl.LdstKit.litProg IsaWitness.Forms.Impl.Mem.accGPRProg
  rw [run_peek, site.pos, h1, h2, h3, run_peek, er, run_call _ _ _ d t rd]
  unfold IsaWitness.Forms.Impl.LdstKit.setX
  rw [run_setRegs]
  exact tail

open IsaWitness.Release.Export.KitLdpPost (baseVal run_baseProg)

def update (x : StateSnap) (rn : BitVec 5) (wb : Bool) (v : BitVec 64) : StateSnap :=
  if wb then if rn.toNat = 31 then {x with sp := v} else put x rn v else x

theorem Changes.writeback {t : State} (h : Changes a y st.regs) (p : Preserved s t) (hm : st.mem = t.mem)
    (rn : BitVec 5) (wb : Bool) (v : BitVec 64) :
    ∃ b, (IsaWitness.Forms.Impl.LdstKit.wbTail rn wb false v).run st = .ok () b ∧
      Mid (Effect s (update y rn wb v)) a b := by
  cases wb
  · exact h.finish p hm
  unfold update IsaWitness.Forms.Impl.LdstKit.wbTail IsaWitness.Forms.Impl.LdstKit.setBase
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · unfold IsaWitness.Forms.Impl.LdstKit.setSP
    rw [run_setRegs]
    let z := { st with regs := {st.regs with SP_EL0 := v} }
    have ch : Changes a {y with sp := v} z.regs :=
      ⟨h.pc, h.bt, h.ps, h.idle, h.gpr, rfl, h.vec, extraKept_trans h.extra
        (show ExtraKept st.regs z.regs from ⟨rfl,rfl,rfl,rfl,rfl⟩)⟩
    exact Changes.finish (st := z) ch p hm
  · unfold IsaWitness.Forms.Impl.LdstKit.setX
    rw [run_setRegs]
    exact Changes.finish (st := {st with regs := writeX64 rn v st.regs}) (h.putReg rn v) p hm

def pairAddr (x : StateSnap) (rn : BitVec 5) (off : BitVec 64) (post : Bool) :=
  if !post then baseOf x.g x.sp rn + off else baseOf x.g x.sp rn

def pairSnap (x : StateSnap) (rn rt rt2 : BitVec 5) (off : BitVec 64) (wb : Bool) (d e : BitVec 32) :=
  update (put (put x rt (d.signExtend 64)) rt2 (e.signExtend 64)) rn wb (baseOf x.g x.sp rn + off)

theorem Stage.pair (site : Stage s₀ x s a u pc w see) (rn rt rt2 : BitVec 5) (off : BitVec 64)
    (post wb tc : Bool) (stack : stackOK x.sp rn)
    (lo : ReadOK s₀ x.V (pairAddr x rn off post) 4 d)
    (hi : ReadOK s₀ x.V (pairAddr x rn off post + 4#64) 4 e) :
    ∃ b, (IsaWitness.Forms.Impl.LdstKit.pairLoadProg 32 true rn rt rt2 off post wb false false tc).run u =
      .ok () b ∧ Mid (Effect s (pairSnap x rn rt rt2 off wb d e)) a b := by
  obtain ⟨s1, h1, r1, m1⟩ := run_bump 4456 u
  obtain ⟨s2, h2, r2, m2⟩ := run_bump 4457 s1
  obtain ⟨s3, h3, r3, m3⟩ := run_bump 4458 s2
  obtain ⟨D, s4, h4, r4, m4⟩ := run_choose 769 _ IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor s3
  obtain ⟨s5, h5, r5, m5⟩ := run_skip IsaWitness.Forms.Impl.Mem.accSites s4
  have er : s5.regs = u.regs := by rw [r5,r4,r3,r2,r1]
  have em : s5.mem = u.mem := by rw [m5,m4,m3,m2,m1]
  have spOk : rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad s5.regs = false := by
    intro h
    unfold IsaWitness.Forms.Impl.LdstKit.spBad
    rw [er, site.sp, stack h, Bool.and_false]
  have base : baseVal rn u.regs = baseOf x.g x.sp rn := by
    unfold baseVal baseOf IsaWitness.Forms.Impl.Forms.AddSubShift.rd64
    rw [site.gpr, site.sp]
    rfl
  obtain ⟨z, hz, rz, mz⟩ := run_baseProg rn s5 spOk
  obtain ⟨p, first⟩ := site.word lo (rz.trans er) (mz.trans em) tc D
  have second := (site.word hi (rz.trans er) (mz.trans em) tc D).2
  obtain ⟨mid, rd1, rm, pm, more⟩ := first.take p
  obtain ⟨t, rd2, rt', pt, _⟩ := (more _ _ second).take pm
  have eq : t.regs = u.regs := rt'.trans (rm.trans (rz.trans er))
  have ch : Changes a x t.regs := eq.symm ▸ site.beginRegs
  let out := {t with regs := writeX64 rt2 (e.signExtend 64) (writeX64 rt (d.signExtend 64) t.regs)}
  obtain ⟨b, tail, result⟩ := Changes.writeback (st := out)
    ((ch.putReg rt (d.signExtend 64)).putReg rt2 (e.signExtend 64)) pt rfl rn wb (baseOf x.g x.sp rn + off)
  refine ⟨b, ?_, result⟩
  unfold IsaWitness.Forms.Impl.LdstKit.pairLoadProg
  rw [h1,h2,h3]
  unfold IsaWitness.Forms.Impl.Mem.accGPRProg
  rw [h4,h5,run_peek,hz,run_test,ldpsw_separate,er,base]
  simp only [Bool.false_eq_true, ↓reduceIte]
  simp only [Sail.BitVec.addInt, show BitVec.ofInt 64 0 = 0#64 by rfl, BitVec.add_zero,
    show IsaWitness.Forms.Impl.LdstKit.pbytes 32 = 4 by rfl]
  unfold pairAddr at rd1 rd2
  erw [run_call (α := BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes 32 * 8)) _ _ _ d mid (by exact rd1)]
  erw [run_call (α := BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes 32 * 8)) _ _ _ e t (by exact rd2)]
  unfold IsaWitness.Forms.Impl.LdstKit.setPair IsaWitness.Forms.Impl.LdstKit.setX
  rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true),run_setRegs,run_setRegs]
  exact tail

end CertiFFI.Card.Walk.SignedReads
end
