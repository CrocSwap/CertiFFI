/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.SimdMoves
public import IsaWitness.Release.Export.TwoRunPrfm

@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.OpStep
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Release.Export.TwoRunPrfm
open IsaWitness.Release.Export.SvebM1b (BtiShape site_bti btiShape_run reachFetchHyp
  extraKept_trans extraKept_of_prefix extraKept_see extraKept_of_endAgree gpr_of_endAgree gpr_of_projRegs)
open IsaWitness.Release.Export.Walk (AtExec)
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Walk.Region
open IsaWitness.ModelIface.Model IsaWitness.Forms.Impl.Forms.LoadStore ArmFull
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

variable {E : Env} {pc nextPC : BitVec 64} {w nextW : BitVec 32} {s₀ : State}
  {g : Vector (BitVec 64) 31} {sp : BitVec 64} {fl : Option (BitVec 4)} {V : Bytes}

/-- The fetch frame supplies the idle fact. There is no premise about the hinted address. -/
theorem hintTimed (good : E.Safe) (det : CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    {form : Form} (D : FormData form) (data : IsaWitness.Forms.Export.Inventory.fullData form = some D)
    (cf : classifyForm w = some form) (f : D.Fields) (enc : D.encode f = w)
    (ks : List Nat) (body : Prog)
    (shape : ∀ c ∈ D.cases, BtiShape form.seeIndex ks body (c.prog Rat f)) (keeps : Keeps body) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V) (atState s₀ g sp fl V) := by
  rintro s ⟨atPC, w', mem', cur⟩ pre
  have eq := det pc w' w mem' mem
  subst w'
  have guard := regGuardOf cur hw nr
  obtain ⟨_, _, _, B⟩ := cur.ready.start
  have s4 := IsaWitness.Export.S4.s4_fetchInstr
  let effect := fun a b : State => b.regs = Register.SEE.set form.seeIndex a.regs ∧ b.mem = a.mem
  have casesRun : ∀ a, AtExec s w a → ∀ p, BtiShape form.seeIndex ks body p →
      ∃ b, p.run a = .ok () b ∧ Mid effect a b := by
    rintro a ⟨sf, drawn, reach⟩ p hp
    have hb := site_bti s4 form.seeIndex B.H reach guard.bt
    obtain ⟨u, hu, eu, mu⟩ := btiShape_run _ _ _ _ hp a (fun t e => by
      unfold btiFault at hb ⊢
      rw [e]; exact hb)
    have idle : Register.SPESampleInFlight.get u.regs = false := by
      rw [eu]
      exact (IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp B.H) reach B.H.memCfg).1.1.off.speIdle
    obtain ⟨b, hrun, regs, memB⟩ := keeps.idle u idle
    refine ⟨b, hu.trans hrun, ?_, ?_, ?_, regs.trans eu, memB.trans mu⟩
    all_goals rw [regs, eu]; rfl
  obtain ⟨t, cyc, a, b, fr, er, em⟩ := straight cur.ready nr guard.av D data cf f enc
    (BtiShape form.seeIndex ks body) shape effect casesRun
  obtain ⟨_, _, reach⟩ := fr.reach
  have bytes := Step.bytes_of_reach IsaWitness.Export.C2.cfgAtControlLocal s4 B.H reach guard.sep
    (fr.mem.trans em) fr.cfg
  have kept := IsaWitness.Release.Export.KitL1.kept_of_endAgree fr.agree
  have hp : t.regs._PC = nextPC := fr.pc.trans (by rw [atPC, hnext])
  have extra := extraKept_trans (extraKept_of_prefix fr.proj fr.ps)
    (extraKept_trans (show IsaWitness.Release.Export.SvebM1b.ExtraKept a.regs b.regs by
      rw [er]; exact extraKept_see _ _) (extraKept_of_endAgree fr.agree))
  have vec : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128 := by
    intro i
    rw [kept.2.1, er]
    exact congrFun (congrArg UserRegs.vlow fr.proj) i
  obtain ⟨hrun, stop⟩ := stepNoWrite good mem nextMem atPC cur hw cyc hp extra vec (fun q _ => bytes q)
  refine ⟨t, .succ cyc (.zero _), hrun, stop, pre.1.trans hrun.walk, ?_, ?_,
    flagsMatch_of_eq pre.2.2.2.1 fr.flags.1 fr.flags.2.1 fr.flags.2.2.1 fr.flags.2.2.2, ?_⟩
  · rw [gpr_of_endAgree fr.agree, er]
    exact (gpr_of_projRegs fr.proj).trans pre.2.1
  · rw [kept.1, er]
    exact (congrArg UserRegs.sp fr.proj).trans pre.2.2.1
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, bytes q, pre.2.2.2.2 q hq]

theorem stepPrfmImmTimed (good : E.Safe) (det : CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (f : PrfmImm.Fields) (cf : classifyForm w = some PrfmImm.form) (enc : PrfmImm.encode f = w) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V) (atState s₀ g sp fl V) :=
  hintTimed good det mem nextMem hw nr hnext PrfmImm.data rfl cf f enc _ _
    (prfmImm_program f) (prfmImm_keeps f)

theorem stepPrfmImm (good : E.Safe) (det : CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (f : PrfmImm.Fields) (cf : classifyForm w = some PrfmImm.form) (enc : PrfmImm.encode f = w) :
    Contract E pc nextPC (atState s₀ g sp fl V) (atState s₀ g sp fl V) :=
  Timed.forget (stepPrfmImmTimed good det mem nextMem hw nr hnext f cf enc)

theorem stepPrfmImmVector (good : E.Safe) (det : CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : IsaWitness.Std.Simd.KeepsControls w) (x : Simd.Snap)
    (f : PrfmImm.Fields) (cf : classifyForm w = some PrfmImm.form) (enc : PrfmImm.encode f = w) :
    Simd.Timed 1 E pc nextPC (Simd.atSnap s₀ x) (Simd.atSnap s₀ x) :=
  Simd.liftScalar (a := x.core) (z := x.core) x.v det mem hc
    (stepPrfmImmTimed good det mem nextMem hw nr hnext f cf enc)

theorem stepPrfmRegTimed (good : E.Safe) (det : CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (f : PrfmReg.Fields) (cf : classifyForm w = some PrfmReg.form) (enc : PrfmReg.encode f = w) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V) (atState s₀ g sp fl V) :=
  hintTimed good det mem nextMem hw nr hnext PrfmReg.data rfl cf f enc _ _
    (prfmReg_program f) (prfmReg_keeps f)

theorem stepPrfmReg (good : E.Safe) (det : CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (f : PrfmReg.Fields) (cf : classifyForm w = some PrfmReg.form) (enc : PrfmReg.encode f = w) :
    Contract E pc nextPC (atState s₀ g sp fl V) (atState s₀ g sp fl V) :=
  Timed.forget (stepPrfmRegTimed good det mem nextMem hw nr hnext f cf enc)

theorem stepPrfmRegVector (good : E.Safe) (det : CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : IsaWitness.Std.Simd.KeepsControls w) (x : Simd.Snap)
    (f : PrfmReg.Fields) (cf : classifyForm w = some PrfmReg.form) (enc : PrfmReg.encode f = w) :
    Simd.Timed 1 E pc nextPC (Simd.atSnap s₀ x) (Simd.atSnap s₀ x) :=
  Simd.liftScalar (a := x.core) (z := x.core) x.v det mem hc
    (stepPrfmRegTimed good det mem nextMem hw nr hnext f cf enc)

end CertiFFI.Card.Walk.OpStep
