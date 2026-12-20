/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.GotSite
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.MemorySites

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl
open OSWitness.Contract OSWitness.Linux OSWitness.Machine
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step (el0ReadByte_seeReset)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local instance] SveV1Closed.modelFacts_ForArch SveV1Closed.step_StepFacts
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk

open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Function.Card.IsCanonical
open KitMem
variable {r : LaunchRecord} {a : IscRt} {e : IscE Scalar} {s t : State}

open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
open CertiFFI.Programs.Signer.Spec.Secp256k1.Words (scalarModulus)
open CertiFFI.Card.OS.Standard (abiView)
open IsaWitness.Std.UserView.Abi (read64 addr)
variable {k : LinuxK} {xi : XI r e k s} {z u : State}
variable {y f : State}

variable {v : State}

open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
variable {real : Type} [Sail.SailReal real] {p : RunStep} {m a₀ : State}
    {Rel : State → State → Prop} {Stop : State → State → State → exception → State → Prop}
    {R : List Loc} {okCall : {α : Type} → State → Call α → Prop}
    (w : Warm a r e s) (h : SiteInputs (SignerFootprint r) p m a₀ Rel Stop R @okCall)

include w h

theorem memory0 (row : Front (caller xi) (args e.a r.base s) 0 p.pre) (clean : Unchanged p) :
    Replay.SiteAt real Rel Stop R @okCall m a₀ (word 0) := by
  have whole := warmSpan w (b := e.pa) (n := 72) (by simp [IscRt.words])
  have sp : SpanAt (SignerFootprint r) (e.pa + 8#64) 16 8 :=
    whole.narrow 8 (by decide) rfl (by have := whole.aligned; bv_omega)
  memory_site h, sp, clean.span sp
  change m.regs.gpr[0] + 8#64 = _
  have pa : (args e.a r.base s).a = e.pa := xi.entry.1.x0
  rw [h.gpr,row.g,(args e.a r.base s).g0_0,← pa]

theorem memory1 (row : Front (caller xi) (args e.a r.base s) 1 p.pre) (clean : Unchanged p) :
    Replay.SiteAt real Rel Stop R @okCall m a₀ (word 1) := by
  have whole := warmSpan w (b := e.pa) (n := 72) (by simp [IscRt.words])
  have sp : SpanAt (SignerFootprint r) (e.pa + 24#64) 16 8 :=
    whole.narrow 24 (by decide) rfl (by have := whole.aligned; bv_omega)
  memory_site h, sp, clean.span sp
  change m.regs.gpr[0] + 24#64 = _
  have pa : (args e.a r.base s).a = e.pa := xi.entry.1.x0
  rw [h.gpr,row.g,(args e.a r.base s).g1_0,← pa]

theorem memory2 (row : Front (caller xi) (args e.a r.base s) 2 p.pre) (clean : Unchanged p) :
    Replay.SiteAt real Rel Stop R @okCall m a₀ (word 2) := by
  have whole := warmSpan w (b := e.pa) (n := 72) (by simp [IscRt.words])
  have sp : SpanAt (SignerFootprint r) (e.pa + 40#64) 16 8 :=
    whole.narrow 40 (by decide) rfl (by have := whole.aligned; bv_omega)
  memory_site h, sp, clean.span sp
  change m.regs.gpr[0] + 40#64 = _
  have pa : (args e.a r.base s).a = e.pa := xi.entry.1.x0
  rw [h.gpr,row.g,(args e.a r.base s).g2_0,← pa]

theorem memory6 (row : Front (caller xi) (args e.a r.base s) 6 p.pre) (clean : Unchanged p) :
    Replay.SiteAt real Rel Stop R @okCall m a₀ (word 6) := by
  have whole := warmSpan w (b := e.pa) (n := 72) (by simp [IscRt.words])
  have sp : SpanAt (SignerFootprint r) (e.pa + 56#64) 16 8 :=
    whole.narrow 56 (by decide) rfl (by have := whole.aligned; bv_omega)
  memory_site h, sp, clean.span sp
  change m.regs.gpr[0] + 56#64 = _
  have pa : (args e.a r.base s).a = e.pa := xi.entry.1.x0
  rw [h.gpr,row.g,(args e.a r.base s).g6_0,← pa]

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
