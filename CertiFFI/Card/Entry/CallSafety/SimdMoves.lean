/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.SimdSteps

/-! One recorded step for MOVI, the instruction that fills a vector register with a constant. Compilers use it to clear a struct. It reads no register,
touches no memory and does not branch. `paths` writes one use of `movi` for each such instruction. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Simd
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Walk.Region (Env)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open IsaWitness.Std.Simd (KeepsControls vectorRun writeMem)
open IsaWitness.Forms.Impl.Forms.VectorLogical
open Sail ArmFull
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

variable {s₀ s a u : State} {x : Snap} {pc nextPC : BitVec 64} {w nextW : BitVec 32} {see : Int} {E : Env}

/-- An instruction whose only effect is a new value in the vector register `rd`. -/
theorem TransferSite.result (site : TransferSite s₀ x s a u pc w see) {n : Nat} (sites : List Nat) (rd : BitVec 5) (value : Regs → BitVec n) :
    ∃ b, (IsaWitness.Forms.Impl.VectorResult.prog sites rd.toFin value).run u = .ok () b ∧
      Mid (fun a b => TransferEnd E s a b (withLoad x rd (value u.regs))) a b := by
  obtain ⟨r, er, em, run⟩ := vectorRun sites rd.toFin value u site.enabled
  refine ⟨_, run, ((site.start.same er).load rd (value u.regs)).mid ?_⟩
  intro z hm hc
  obtain ⟨_, _, _, B⟩ := site.ready.start
  obtain ⟨_, _, reach⟩ := site.exec
  have eq := Step.bytes_of_reach IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr B.H reach site.sep
    (hm.trans ((writeMem _ _ _).trans (em.trans site.mem))) hc
  refine ⟨fun q _ _ => (eq q).trans (IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset s q), ?_⟩
  intro q hq
  rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, eq q]
  exact site.pre.1.2.2.2.2 q hq

theorem stepMovi (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Movi.Fields) (cf : classifyForm w = some Movi.form) (enc : Movi.encode f = w)
    (op : Movi.option f = some .ImmediateOp_MOVI) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.val.rd (Imm.repeatImm (Movi.wide f) (Movi.immediate f)))) := by
  have shape : ∀ c ∈ Movi.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape Movi.form.seeIndex (Movi.preSites f)
      (IsaWitness.Forms.Impl.VectorResult.prog Imm.execSites f.val.rd.toFin (Movi.value f)) (c.prog Rat f) := by
    rw [← IsaWitness.Release.Export.TwoRunSimdSteps.movi_program f op]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  refine memoryTimed good det mem nextMem hw hnext hc nr Movi.data rfl cf f enc _ _ _ shape rfl ?_
  intro s a u site
  have done := site.result (E := E) Imm.execSites f.val.rd (Movi.value f)
  have value : Movi.value f u.regs = Imm.repeatImm (Movi.wide f) (Movi.immediate f) := by
    simp only [Movi.value, Movi.kind, op, Option.getD_some, Imm.arithmetic]
  rwa [value] at done

end CertiFFI.Card.Walk.Simd

namespace CertiFFI.Card.Entry.CallSafety.SimdRecord
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Forms.Impl.Forms.VectorLogical
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : VA → Prop} {pc next : VA} {w : BitVec 32} {s : State}

/-- MOVI: afterwards the lower 128 bits of the register are `d`. -/
theorem movi (f : Movi.Unrestricted.Fields) (apart : Movi.Unrestricted.encode f &&& 3220708352#32 ≠ 788534272#32)
    (h : Site plan E pc next (.plain w)) (x : Simd.Snap) (enc : Movi.Unrestricted.encode f = w) (cf : classifyForm w = some Movi.form)
    (op : Movi.option ⟨f, apart⟩ = some .ImmediateOp_MOVI) (d : BitVec 128)
    (value : (Imm.repeatImm (Movi.wide ⟨f, apart⟩) (Movi.immediate ⟨f, apart⟩)).zeroExtend 128 = d) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd d)) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepMovi (s₀ := s) h.good h.det h.code after c n h.step k x ⟨f, apart⟩ cf enc op
  have same : Simd.withLoad x f.rd (Imm.repeatImm (Movi.wide ⟨f, apart⟩) (Movi.immediate ⟨f, apart⟩)) = Simd.withLoad x f.rd d := by
    unfold Simd.withLoad
    rw [value, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]
  have sh : shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then Shape.noData else Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh (same ▸ step)

end CertiFFI.Card.Entry.CallSafety.SimdRecord
end
