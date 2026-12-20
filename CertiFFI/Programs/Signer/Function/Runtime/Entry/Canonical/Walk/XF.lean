/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.FreeLink
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.FreeOk
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.BindObjectText
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.BindLocalText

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

open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
theorem xf (h : Compared xi a u t z y) (w : Warm a r e s)
    (rc : (caller xi).Read 6 y f) (call : AtFree xi a y f) :
    Callees.XF r (SignerFootprint r) (freeArgs r a f) k f := by
  have run := (h.run w).append (widenRead rc)
  have stores : ∀ q, (freeArgs r a f).foot q → Hit (a.stores e.sp0) q :=
    fun _ hit => freeStores call.obj hit
  refine ⟨envAtCall xi.env call.cur.ready (rseq w run.frame),?_,
    systemAtCall xi.system.1.1 xi.quiet run.agree call.cur call.enc,
    rfl,call.cur.ready.atPC,freeOk h w rc call,freeLink w call,?_⟩
  · rintro q (fo|mf|rd|wr)
    · exact textCovered xi (off := FreeObj.foEntry) (n := FreeObj.foLen)
        (by decide) (by decide) fo
    · exact textCovered xi (off := FreeObj.mfEntry) (n := FreeObj.mfLen)
        (by decide) (by decide) mf
    · exact (freeLoads call.obj rd).apply w.covered
    · exact (stores _ wr).left.apply w.covered
  refine ⟨rfl,rfl,TwoRunRegAgree.agree_refl _ _,fun q _ => el0ReadByte_seeReset f q,
    codeAt w xi.image run.walk run.frame (by decide) (by decide) (objImage xi.image),
    codeAt w xi.image run.walk run.frame (by decide) (by decide) (localFreeImage xi.image),
    run.walk _ (fun h hop => hop.rdd h) xi.system.1.1.rdd,?_,?_,?_,fun _ => rfl,
    DecRefV2.fgt_of_agree run.agree w.trap,?_,?_,fun _ _ _ => rfl⟩
  · intro x hx
    apply aliasOfBytes
    intro j hj
    exact run.walk (fun u => WriteNoAlias u _ 1) (fun h hop => hop.wna h)
      ((stores _ ⟨x,hx,j,hj,rfl⟩).apply (P := fun q => WriteNoAlias (seeReset s) q 1) w.alias)
  · intro x hx j hj
    exact run.walk (fun u => (el0Write? u _).isSome) (fun h hop => hop.writable h)
      ((stores _ ⟨x,hx,j,hj,rfl⟩).apply (P := fun q => (el0Write? (seeReset s) q).isSome) w.writable)
  · intro x hx j hj
    exact run.walk (fun u => NormalLeaf u _)
      (fun h hop => SvebLeafFlags.normalLeaf_of_taken hop.1 hop.2 h)
      ((freeLoads (r := r) (a := a) call.obj ⟨x,hx,j,hj,rfl⟩).apply
        (P := NormalLeaf (seeReset s)) w.normal)
  · exact Eq.trans (show ArmFull.Register.TPIDR_EL0.get (seeReset f).regs =
      ArmFull.Register.TPIDR_EL0.get (seeReset s).regs from run.extra.2.2.2.1) w.thread
  · constructor <;> intro eq <;> cases eq

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
