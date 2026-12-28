/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.OpStep
public import CertiFFI.Card.Walk.EnvelopeSys

/-! NOP is the HINT #0 case of the pinned inventory. -/
open IsaWitness.Release.Export.SvebM1b (eretTop)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.OpStep
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Forms.Impl
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk.Region
open SvebM1b S3RebuildCfg
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

theorem stepNopTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW)
    (ne : w.extractLsb' 12 20 ≠ eretTop) (hnext : pc + 4#64 = nextPC)
    (enc : Forms.System.Hint.encode ⟨0#4, 0#3, by decide +kernel⟩ = w) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V) (atState s₀ g sp fl V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  obtain ⟨t, post⟩ := nopStep cur.ready enc ne cur.bt cur.sep
  have hp : t.regs._PC = nextPC := by rw [post.pc, atPC, hnext]
  obtain ⟨sys, hAt'⟩ := stepSysNoWriteOfPost good mem nextMem atPC cur post hp
  have run := sys.toRun post.dit post.ssbs
  refine ⟨t, .succ post.cycle (.zero _), run, hAt', hSt.1.trans run.walk,
    post.gpr.trans hSt.2.1, post.sp.trans hSt.2.2.1,
    flagsMatch_of_eq hSt.2.2.2.1 post.flags.1 post.flags.2.1 post.flags.2.2.1 post.flags.2.2.2, ?_⟩
  intro q hu
  rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, post.frame q hu.low, hSt.2.2.2.2 q hu]

theorem stepNop {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW)
    (ne : w.extractLsb' 12 20 ≠ eretTop) (hnext : pc + 4#64 = nextPC)
    (enc : Forms.System.Hint.encode ⟨0#4, 0#3, by decide +kernel⟩ = w) :
    Contract E pc nextPC (atState s₀ g sp fl V) (atState s₀ g sp fl V) :=
  Timed.forget (stepNopTimed good det mem nextMem ne hnext enc)

end CertiFFI.Card.Walk.OpStep
end
