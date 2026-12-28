/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.SimdRun
public import IsaWitness.Release.Export.TwoRunSimdPrefix
public import CertiFFI.Card.Rules.Release.Export.KitStoreVec
public import IsaWitness.Release.Export.TwoRunSimdRead
public import CertiFFI.Card.Walk.LoadPost
public import CertiFFI.Card.Walk.Straight
public import CertiFFI.Card.Bridge.Release.Export.UserSveReached
public import CertiFFI.Card.Walk.Memory
public import IsaWitness.Release.Export.TwoRunSimdBank
public import CertiFFI.Card.Walk.OpStepMem

/-! The execution site for a vector transfer and its continuation at PC + 4.
The body proves the actual memory action and its architectural register effects.
The common straight-line rule handles fetch, decode, BTI and instruction end. -/
open IsaWitness.Release.Export.KitMem (OwnWritesView)
open IsaWitness.Release.Export.SvebM1b (ExtraKept btiShape_run extraKept_of_endAgree extraKept_of_prefix extraKept_trans gpr_of_endAgree site_bti)
open IsaWitness.Release.Export.SvebM1b (BtiShape)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.SvebM1b (reachFetchHyp)
open IsaWitness.Release.Export.Walk (AtExec)
open IsaWitness.Std.Simd (Enabled KeepsControls ReadElement bank)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Simd
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Walk.Region (Env)
open KitMem
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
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


structure TransferSite (s₀ : State) (x : Snap) (s a u : State) (pc : BitVec 64)
    (w : BitVec 32) (see : Int) : Prop where
  pre : atSnap s₀ x s
  ready : Ready s pc w
  sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)
  exec : AtExec s w a
  regs : u.regs = Register.SEE.set see a.regs
  mem : u.mem = a.mem
  enabled : Enabled u
  idle : Register.SPESampleInFlight.get u.regs = false
  gpr : u.regs.gpr = x.core.g
  sp : u.regs.SP_EL0 = x.core.sp
  vec : bank u = x.v

variable {s₀ s a u b : State} {x y : Snap} {pc nextPC : BitVec 64}
  {w nextW : BitVec 32} {see : Int} {E : Env}

theorem TransferSite.base (site : TransferSite s₀ x s a u pc w see) (rn : BitVec 5) :
    IsaWitness.Release.Export.KitLdpPost.baseVal rn u.regs = OpStep.baseOf x.core.g x.core.sp rn := by
  unfold IsaWitness.Release.Export.KitLdpPost.baseVal OpStep.baseOf
  rw [site.sp]
  unfold IsaWitness.Forms.Impl.Forms.AddSubShift.rd64
  rw [site.gpr]
  rfl

theorem TransferSite.spOk (site : TransferSite s₀ x s a u pc w see) {rn : BitVec 5}
    (ok : OpStep.stackOK x.core.sp rn) :
    rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad u.regs = false := by
  intro h
  unfold IsaWitness.Forms.Impl.LdstKit.spBad
  rw [site.sp, ok h, Bool.and_false]

theorem TransferSite.element (site : TransferSite s₀ x s a u pc w see)
    {va : BitVec 64} {n : Nat} {d : BitVec (n * 8)}
    (size : Table.Width n) (read : OpStep.ReadOK s₀ x.core.V va n d) :
    ReadElement s va n d :=
  ⟨size, OpStep.bytes_of_readOK site.pre.1 read,
    fun i hi => site.pre.1.1.normal (read.normal i hi), read.low⟩

/-- Execute the data access before projecting its byte view through the end frame. -/
def TransferBytes (E : Env) (s b : State) (y : Snap) : Prop :=
  ∀ t : State, t.mem = b.mem → (∀ q, cfgAt t q = cfgAt (seeReset s) q) →
    OwnWritesView s t (TagClosed E.writes) ∧ View t y.core.V

structure TransferEnd (E : Env) (s a b : State) (y : Snap) : Prop where
  extra : ExtraKept a.regs b.regs
  gpr : b.regs.gpr = y.core.g
  sp : b.regs.SP_EL0 = y.core.sp
  vec : bank b = y.v
  bytes : TransferBytes E s b y

theorem memoryTimed (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    {f : Form} (D : FormData f) (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (cf : classifyForm w = some f) (fields : D.Fields) (enc : D.encode fields = w)
    (see : Int) (ks : List Nat) (body : Prog)
    (shape : ∀ c ∈ D.cases, BtiShape see ks body (c.prog Rat fields))
    (flags : y.core.fl = x.core.fl)
    (run : ∀ s a u, TransferSite s₀ x s a u pc w see →
      ∃ b, body.run u = .ok () b ∧ Mid (fun a b => TransferEnd E s a b y) a b) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ y) := by
  refine contractTimed good det mem nextMem hw hnext hc ?_
  intro s _ cur pre
  have g := OpStep.regGuardOf cur hw nr
  obtain ⟨_, _, _, B⟩ := cur.ready.start
  have s4 := IsaWitness.Export.S4.s4_fetchInstr
  have casesRun : ∀ a, AtExec s w a → ∀ p, BtiShape see ks body p →
      ∃ b, p.run a = .ok () b ∧ Mid (fun a b => TransferEnd E s a b y) a b := by
    intro a exec p hp
    obtain ⟨sf, drawn, reach⟩ := exec
    have hb := site_bti s4 see B.H reach g.bt
    obtain ⟨u, hu, eu, mu⟩ := btiShape_run _ _ _ _ hp a (fun t e => by
      unfold btiFault at hb ⊢
      rw [e]; exact hb)
    rw [hu]
    have pv := IsaWitness.Std.SveV1.prefixView s4 (reachFetchHyp B.H) reach
    refine run s a u ⟨pre, cur.ready, g.sep, ⟨sf, drawn, reach⟩, eu, mu,
      (pre.2.2.reach B.H reach).see u see eu, ?_, ?_, ?_, ?_⟩
    · rw [eu]
      exact (IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp B.H) reach B.H.memCfg).1.1.off.speIdle
    · rw [eu]; exact pv.2.2.1.trans pre.1.2.1
    · rw [eu]; exact pv.2.2.2.1.trans pre.1.2.2.1
    · rw [← pre.2.1]
      unfold bank
      rw [eu]
      change (fun i : Fin 32 => (a.regs._Z[i]).extractLsb' 0 128) = _
      rw [pv.2.2.2.2.1]
      rfl
  obtain ⟨t, cyc, a, b, fr, out⟩ := straight cur.ready nr g.av D hdata cf fields enc
    (BtiShape see ks body) shape (fun a b => TransferEnd E s a b y) casesRun
  have kept := IsaWitness.Release.Export.KitL1.kept_of_endAgree fr.agree
  obtain ⟨frame, bytes⟩ := out.bytes t fr.mem fr.cfg
  refine ⟨t, cyc, fr.pc, extraKept_trans (extraKept_of_prefix fr.proj fr.ps)
    (extraKept_trans out.extra (extraKept_of_endAgree fr.agree)), frame,
    (gpr_of_endAgree fr.agree).trans out.gpr, kept.1.trans out.sp, ?_, bytes, ?_⟩
  · rw [flags]
    exact OpStep.flagsMatch_of_eq pre.1.2.2.2.1 fr.flags.1 fr.flags.2.1 fr.flags.2.2.1 fr.flags.2.2.2
  · rw [← out.vec]
    unfold bank
    rw [kept.2.1]

end CertiFFI.Card.Walk.Simd
end
