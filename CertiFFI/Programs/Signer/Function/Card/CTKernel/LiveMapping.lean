/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.RecordedScope
public import CertiFFI.Card.Entry.StoreCoverage
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryImage
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.WindowFacts

/-! The data scope consists of low addresses. Tagged aliases enter only
when widening the existing execution log for its outer consumer. -/
open IsaWitness.Release.Export.KitMem (Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Card.Walk.Region CertiFFI.Card.Entry CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export KitMem SvebM1b IsaWitness.Std.UserView
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open OSWitness.Machine OSWitness.Linux IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

variable {L : CtKernelLayout} {a : CtSignArgs}

theorem CtSignX.mappedData {img : CtKernelImage} {F : ArmFull.Feature → Bool}
    {sk msg : Bytes 32} {nd : Option (Bytes 32)} {r : LaunchRecord} {k : LinuxK} {s : State}
    (x : CtSignX L a img F sk msg nd r k s) : Standalone.Mapped (ctDataScope L a) s := by
  refine ⟨fun _ h => x.normal h,?_,?_⟩
  · intro q h
    have low := x.system.disjoint.low_half q (.inr h)
    unfold Untagged
    omega
  intro q h
  rw [IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset]
  exact x.resident.read q (.inr h)

theorem CtSignX.storeCoverage {img : CtKernelImage} {F : ArmFull.Feature → Bool}
    {sk msg : Bytes 32} {nd : Option (Bytes 32)} {r : LaunchRecord} {k : LinuxK} {s : State}
    (x : CtSignX L a img F sk msg nd r k s) :
    StoreCoverage (imageEnv L a img) (ctDataScope L a) s := by
  refine ⟨?_,x.mappedData.low,x.mappedData.normal⟩
  intro q h
  change ctWriteScope a q at h
  rcases h with stk|out
  · exact .inr (.inl stk)
  exact .inr (.inr (.inr out))

theorem dataInFull (q : VA) (h : ctDataScope L a q) : ctFullScope L a q :=
  ⟨q,.inr h,rfl⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
