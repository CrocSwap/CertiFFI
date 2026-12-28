/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.VecResult
import CertiFFI.Card.Bridge.Release.Export.UserSveReached
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.VecLoad
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Sites2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Store
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Load
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

open IsaWitness.Release.Export.SvebM1b (btiShape_run extraKept_of_endAgree extraKept_of_prefix extraKept_trans gpr_of_endAgree site_bti userKept_of_proj)
open IsaWitness.Release.Export.SvebM1b (BtiShape)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.SvebM1b (reach_regs)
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
open Forms.VectorLogical Forms.VectorTransfer
open IsaWitness.Release.Export

theorem vectorForm {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (cfg : ∀ a, AtExec s w a → SimdOn a.regs)
    {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (cf : classifyForm w = some f) (x : D.Fields) (enc : D.encode x = w)
    (see : Int) (ks sites : List Nat) (i : Fin 32) {n : Nat} (hn : n = 128)
    (val : Regs → BitVec n) (dep : ∀ a b : Regs, a.gpr = b.gpr → val a = val b)
    (shape : ∀ k ∈ D.cases, BtiShape see ks
      (IsaWitness.Forms.Impl.VectorResult.prog sites i val) (k.prog Rat x)) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      VecPost s t i i ((val s.regs).setWidth 128) ((val s.regs).setWidth 128) := by
  obtain ⟨c, ac, F, B⟩ := r.start
  have H := B.H
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  let v := (val s.regs).setWidth 128
  let eff := fun (a b : State) => ∃ z, b.mem = a.mem ∧
    b.regs = putQ i v z (Register.SEE.set see a.regs)
  have go : ∀ a, AtExec s w a → ∀ p, BtiShape see ks
      (IsaWitness.Forms.Impl.VectorResult.prog sites i val) p →
      ∃ b, p.run a = .ok () b ∧ Mid eff a b := by
    intro a hr p hp
    obtain ⟨gc, sm, vl⟩ := cfg a hr
    obtain ⟨sf, draw, reach⟩ := hr
    have hb := site_bti hS4 see H reach g.bt
    obtain ⟨z, hz, ez, mz⟩ := btiShape_run _ _ _ _ hp a (fun t e => by
      unfold btiFault at hb ⊢
      rw [e]; exact hb)
    have gc' : SimdOn z.regs := by
      rw [ez]
      exact ⟨⟨gc.el1,gc.el2,gc.tfp,gc.el3⟩,sm,vl⟩
    obtain ⟨b, l, run, mem, reg⟩ := runVector sites i hn val z gc'
    have he : val z.regs = val s.regs := dep _ _ (by rw [ez]; exact (reach_regs hS4 H reach).1)
    rw [he, ez] at reg
    exact ⟨b, hz.trans run, by rw [reg]; rfl, by rw [reg]; rfl, by rw [reg]; rfl,
      l, mem.trans mz, reg⟩
  obtain ⟨t, cyc, a, b, f, l, mem, reg⟩ := straight r g.nr g.av D hdata cf x enc _ shape eff go
  obtain ⟨sf, draw, reach⟩ := f.reach
  have kept := IsaWitness.Release.Export.KitL1.kept_of_endAgree f.agree
  have pre := userKept_of_proj f.proj r.el (by rw [f.ps]; exact r.el)
  refine ⟨t, cyc.1, cyc.2.2.2, cyc, logged cyc.1, ?_, ?_, f.pc, ?_, ?_, f.flags,
    Step.bytes_of_reach IsaWitness.Export.C2.cfgAtControlLocal hS4 H reach g.sep (f.mem.trans mem) f.cfg⟩
  · intro k
    rw [kept.2.1, reg, putLow]
    by_cases h : k = i
    · simp only [h, ↓reduceIte]; rfl
    · simp only [h, ↓reduceIte]; exact pre.2.2.2.2.2.2 k
  · refine extraKept_trans (extraKept_of_prefix f.proj f.ps)
      (extraKept_trans ?_ (extraKept_of_endAgree f.agree))
    rw [reg]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · rw [kept.1, reg]; exact pre.1
  · rw [gpr_of_endAgree f.agree, reg]; exact (reach_regs hS4 H reach).1

theorem movi {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (cfg : ∀ a, AtExec s w a → SimdOn a.regs)
    (x : Movi.Fields) (cf : classifyForm w = some Movi.form)
    (enc : Movi.encode x = w) (q : x.q = 1#1)
    (ok : Movi.option x = some .ImmediateOp_MOVI) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      VecPost s t (Movi.dst x) (Movi.dst x)
        ((Movi.value x s.regs).setWidth 128) ((Movi.value x s.regs).setWidth 128) := by
  refine vectorForm r g cfg Movi.data rfl cf x enc Movi.form.seeIndex (Movi.preSites x)
    Forms.VectorLogical.Imm.execSites (Movi.dst x) ?_ (Movi.value x) ?_ ?_
  · unfold Movi.wide
    rw [q]; rfl
  · intro a b h
    unfold Movi.value Forms.VectorLogical.Imm.arithmetic Movi.kind
    rw [ok]
    rfl
  · have he : Movi.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog
        Forms.VectorLogical.Imm.execSites (Movi.dst x) (Movi.value x) := by
      simp only [Movi.exec, ok, Option.isSome_some, ↓reduceIte]
      rfl
    rw [← he]
    intro k hk
    rcases List.mem_cons.mp hk with rfl | h
    · exact ⟨false, rfl⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨true, rfl⟩
      · cases h

theorem dupGeneral {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (cfg : ∀ a, AtExec s w a → SimdOn a.regs)
    (x : DupGeneral.Fields) (cf : classifyForm w = some DupGeneral.form)
    (enc : DupGeneral.encode x = w) (q : x.q = 1#1)
    (ok : DupGeneral.valid x.imm5 x.q = true) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      VecPost s t (DupGeneral.dst x) (DupGeneral.dst x)
        ((DupGeneral.result x s.regs).setWidth 128) ((DupGeneral.result x s.regs).setWidth 128) := by
  refine vectorForm r g cfg DupGeneral.data rfl cf x enc DupGeneral.form.seeIndex []
    [4103] (DupGeneral.dst x) ?_ (DupGeneral.result x) ?_ ?_
  · unfold Forms.VectorTransfer.ElemSize.dupWidth
    rw [q]; rfl
  · intro a b h
    have he : Forms.VectorTransfer.readGpr (DupGeneral.src x) a =
        Forms.VectorTransfer.readGpr (DupGeneral.src x) b := by
      unfold Forms.VectorTransfer.readGpr
      rw [h]
    unfold DupGeneral.result Forms.VectorTransfer.dupValue
    generalize DupGeneral.selectedSize x.imm5 = size
    cases size <;> simp only [Forms.VectorTransfer.Source.value, Forms.VectorTransfer.readGeneral, he]
  · have he : DupGeneral.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog
        [4103] (DupGeneral.dst x) (DupGeneral.result x) := by
      simp only [DupGeneral.exec, ok, ↓reduceIte]
      rfl
    rw [← he]
    intro k hk
    rcases List.mem_cons.mp hk with rfl | h
    · exact ⟨false, rfl⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨true, rfl⟩
      · cases h

end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
