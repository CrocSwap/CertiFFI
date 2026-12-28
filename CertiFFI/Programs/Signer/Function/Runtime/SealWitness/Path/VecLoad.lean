/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.VecExec
import CertiFFI.Card.Bridge.Release.Export.UserSveReached
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.VecRead
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Sites2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Store
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Load
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

open IsaWitness.Release.Export.KitLdpPost (baseVal_congr baseVal_see)
open IsaWitness.Release.Export.SvebM1b (ExtraKept btiShape_run extraKept_of_endAgree extraKept_of_prefix extraKept_trans gpr_of_endAgree site_bti userKept_of_proj)
open IsaWitness.Release.Export.SvebM1b (BtiShape)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.SvebM1b (reachFetchHyp reach_regs)
open IsaWitness.Release.Export.Walk (AtExec)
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
open Forms.SimdFpPair IsaWitness.Release.Export.KitLdpPost
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step
open IsaWitness.Release.Export
open IsaWitness.Forms.Impl.LdstKit (ldrVectorPairProg)

theorem pairShape (x : LdpOffset.Fields) (opc : x.opc = 2#2) (dup : duplicates x.rt x.rt2 = false) :
    ∀ k ∈ LdpOffset.data.cases, BtiShape LdpOffset.form.seeIndex []
      (ldrVectorPairProg .offset .quad x.rn (pairRegister x.rt) (pairRegister x.rt2)
        (pairOffset .quad x.imm) false) (k.prog Rat x) := by
  let body := ldrVectorPairProg .offset .quad x.rn (pairRegister x.rt) (pairRegister x.rt2)
    (pairOffset .quad x.imm) false
  have prog (b : Bool) : LdpOffset.program b x = IsaWitness.Forms.Impl.EodCases.eodW b body := by
    unfold LdpOffset.program pairDecodeProg
    rw [opc, dup]
    rfl
  intro k hk
  rcases List.mem_cons.mp hk with rfl | h
  · exact ⟨false, congrArg (IsaWitness.Std.BtiStep.decodePrefix LdpOffset.form.seeIndex []) (prog false)⟩
  · rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, congrArg (IsaWitness.Std.BtiStep.decodePrefix LdpOffset.form.seeIndex []) (prog true)⟩
    · cases h

structure VecPost (s t : State) (i j : Fin 32) (v u : BitVec 128) : Prop where
  cycle : UserCycle Rat fullInventory s t
  log : Logged s t
  vec : ∀ k : Fin 32, (t.regs._Z[k]).extractLsb' 0 128 =
    if k = j then u else if k = i then v else (s.regs._Z[k]).extractLsb' 0 128
  extra : ExtraKept s.regs t.regs
  pc : t.regs._PC = s.regs._PC + 4#64
  sp : t.regs.SP_EL0 = s.regs.SP_EL0
  gpr : t.regs.gpr = s.regs.gpr
  flags : t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V
  frame : ∀ q, el0ReadByte? t q = el0ReadByte? (seeReset s) q

theorem ldpQ {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w)
    (x : LdpOffset.Fields) (cf : classifyForm w = some LdpOffset.form)
    (enc : LdpOffset.encode x = w) (opc : x.opc = 2#2) (dup : duplicates x.rt x.rt2 = false)
    (rn : x.rn.toNat ≠ 31) (v u : BitVec 128)
    (lo : QView s w LdpOffset.form.seeIndex (QAddr x.rn (pairOffset .quad x.imm) s.regs 0) v)
    (hi : QView s w LdpOffset.form.seeIndex (QAddr x.rn (pairOffset .quad x.imm) s.regs 16) u)
    (cfg : ∀ a, AtExec s w a → VecConfig a.regs ∧ vlQ a.regs = 128) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      VecPost s t (pairRegister x.rt) (pairRegister x.rt2) v u := by
  obtain ⟨c, ac, F, B⟩ := r.start
  have H := B.H
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  let see := LdpOffset.form.seeIndex
  let off := pairOffset .quad x.imm
  let i := pairRegister x.rt
  let j := pairRegister x.rt2
  let body := ldrVectorPairProg .offset .quad x.rn i j off false
  let eff := fun (a b : State) => ∃ z y, b.mem = a.mem ∧
    b.regs = putQ j u y (putQ i v z (Register.SEE.set see a.regs))
  have go : ∀ a, AtExec s w a → ∀ p, BtiShape see [] body p →
      ∃ b, p.run a = .ok () b ∧ Mid eff a b := by
    intro a hr p hp
    obtain ⟨gc, vl⟩ := cfg a hr
    obtain ⟨sf, draw, reach⟩ := hr
    have hb := site_bti hS4 see H reach g.bt
    obtain ⟨z, hz, ez, mz⟩ := btiShape_run _ _ _ _ hp a (fun t e => by
      unfold btiFault at hb ⊢
      rw [e]; exact hb)
    have idle : Register.SPESampleInFlight.get z.regs = false := by
      rw [ez]
      exact (IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp H) reach H.memCfg).1.1.off.speIdle
    have sp := (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) reach).2.2.2.1
    have addr (k : Int) : QAddr x.rn off z.regs k = QAddr x.rn off s.regs k := by
      unfold QAddr
      rw [ez, baseVal_see, baseVal_congr _ (reach_regs hS4 H reach).1 sp]
      rfl
    obtain ⟨b, l, h, run, mem, reg⟩ := runPairQ x.rn i j off z rn
      (by rw [ez]; exact ⟨gc.el1,gc.el2,gc.tfp,gc.el3⟩) (by rw [ez]; exact vl) idle v u (by
        intro st D er em k val hv
        rw [addr]
        rcases hv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact qRead r g.sep ⟨sf, draw, reach⟩ see _ _ lo st D true (er.trans ez) (em.trans mz)
        · exact qRead r g.sep ⟨sf, draw, reach⟩ see _ _ hi st D true (er.trans ez) (em.trans mz))
    rw [ez] at reg
    exact ⟨b, hz.trans run, by rw [reg]; rfl, by rw [reg]; rfl, by rw [reg]; rfl,
      l, h, mem.trans mz, reg⟩
  obtain ⟨t, cyc, a, b, f, l, h, mem, reg⟩ := straight r g.nr g.av LdpOffset.data rfl
    cf x enc _ (pairShape x opc dup) eff go
  obtain ⟨sf, draw, reach⟩ := f.reach
  have kept := IsaWitness.Release.Export.KitL1.kept_of_endAgree f.agree
  have pre := userKept_of_proj f.proj r.el (by rw [f.ps]; exact r.el)
  refine ⟨t, cyc.1, cyc.2.2.2, cyc, logged cyc.1, ?_, ?_, f.pc, ?_, ?_, f.flags,
    Step.bytes_of_reach IsaWitness.Export.C2.cfgAtControlLocal hS4 H reach g.sep (f.mem.trans mem) f.cfg⟩
  · intro k
    rw [kept.2.1, reg, putLow, putLow]
    exact congrArg (fun a => if k = j then u else if k = i then v else a) (pre.2.2.2.2.2.2 k)
  · refine extraKept_trans (extraKept_of_prefix f.proj f.ps)
      (extraKept_trans ?_ (extraKept_of_endAgree f.agree))
    rw [reg]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · rw [kept.1, reg]; exact pre.1
  · rw [gpr_of_endAgree f.agree, reg]; exact (reach_regs hS4 H reach).1
end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
