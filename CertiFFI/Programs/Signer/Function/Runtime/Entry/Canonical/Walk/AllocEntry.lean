/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Spans
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.StepKit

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

open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
theorem allocEntry {C : Context} {m : Main.Ent} {v : BitVec 32}
    (warm : Warm a r e s) (base : m.b = r.base) (sp : m.sp = e.sp0)
    (sys : EntryS (r.base + isCanonicalOff) e.pa s)
    (run : C.Run m.foot 24 s t) (call : AtAlloc C m v t)
    (code : Step.CodeImg (seeReset t) (r.base + Alloc.entryV2) Alloc.warmBytes Alloc.warmImg) :
    Alloc.Entry (allocArgs r a t) t := by
  have st := call.sp.trans (congrArg (· - 64#64) sp)
  have stores : ∀ q, (allocArgs r a t).foot q → Hit (a.stores e.sp0) q :=
    fun _ h => allocStores st h
  refine ⟨?_,rfl,rfl,?_,?_,code,run.walk _ (fun h hop => hop.rdd h) sys.rdd,?_,?_,?_,
    DecRefV2.fgt_of_agree run.agree warm.trap⟩
  · rw [call.cur.ready.atPC,base]; rfl
  · exact Eq.trans (show ArmFull.Register.TPIDR_EL0.get (seeReset t).regs =
      ArmFull.Register.TPIDR_EL0.get (seeReset s).regs from run.extra.2.2.2.1) warm.thread
  · intro q _
    exact el0ReadByte_seeReset t q
  · intro x hx
    apply aliasOfBytes
    intro j hj
    exact run.walk (fun u => WriteNoAlias u _ 1) (fun h hop => hop.wna h)
      ((stores _ ⟨x,hx,j,hj,rfl⟩).apply (P := fun q => WriteNoAlias (seeReset s) q 1) warm.alias)
  · intro x hx j hj
    exact run.walk (fun u => (el0Write? u _).isSome) (fun h hop => hop.writable h)
      ((stores _ ⟨x,hx,j,hj,rfl⟩).apply (P := fun q => (el0Write? (seeReset s) q).isSome) warm.writable)
  · intro x hx j hj
    exact run.walk (fun u => NormalLeaf u _)
      (fun h hop => SvebLeafFlags.normalLeaf_of_taken hop.1 hop.2 h)
      ((allocLoads (r := r) (a := a) st call.live.1 ⟨x,hx,j,hj,rfl⟩).apply
        (P := NormalLeaf (seeReset s)) warm.normal)

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
