/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.CompareSites
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.LoadSites
public import CertiFFI.Card.Interrupt.Allowed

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
open Forms.LoadStore
open IsaWitness.Forms.Impl.LdstKit (dbytes)

theorem gotSpan {p : RunStep} {m : State}
    (w : Warm a r e s) (h : Building (caller xi) (blockArgs r t) 3 p.pre)
    (regs : m.regs.gpr = p.pre.regs.gpr) :
    SpanAt (SignerFootprint r) (KitLdpPost.baseVal x29.Rn m.regs + LdrImmU.offset x29)
      (dbytes (LdrImmU.dsz x29)) (dbytes (LdrImmU.dsz x29)) := by
  have eq : KitLdpPost.baseVal x29.Rn m.regs + LdrImmU.offset x29 = (blockArgs r t).gotA := by
    change m.regs.gpr[10] + LdrImmU.offset x29 = _
    rw [regs,h.g,SegB.Ent.g3_10,SegB.Ent.pg,BitVec.add_assoc]
    rfl
  rw [eq]
  exact warmSpan w (b := Seal.addr r Facts.got.dataSlot) (n := 8) (by simp [IscRt.words])

theorem gotSite {p : RunStep} {m a₀ : State}
    {Rel : State → State → Prop} {Stop : State → State → State → exception → State → Prop}
    {R : List Loc} {okCall : {α : Type} → State → Call α → Prop}
    (w : Warm a r e s) (h : Building (caller xi) (blockArgs r t) 3 p.pre)
    (regs : m.regs.gpr = p.pre.regs.gpr) (clean : Unchanged p)
    (kit : Kit Rel Stop R replayWrites @okCall) (sub : loadLimits.reads ⊆ R)
    (bt : m.regs.PSTATE.BTYPE = 0#2)
    (calls : GprCalls Rel Stop m.mem a₀.mem (Register.SEE.set LdrImmU.form.seeIndex m.regs)
      (Register.SEE.set LdrImmU.form.seeIndex a₀.regs)
      .MemOp_LOAD (@Allowed (SignerFootprint r) p .MemOp_LOAD))
    (late : LateCalls (fun x => x = Register.SEE.set LdrImmU.form.seeIndex m.regs)
      m.mem .MemOp_LOAD (@Allowed (SignerFootprint r) p .MemOp_LOAD)) :
    Replay.SiteAt Rat Rel Stop R @okCall m a₀ (word 29) := by
  rw [← enc_29]
  have span := gotSpan w h regs
  exact ldrSite kit sub bt x29 calls late (fun bad => ((by decide : x29.Rn.toNat ≠ 31) bad).elim)
    (.load (.inr (.inr (.inr rfl))) span (clean.span span))

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
