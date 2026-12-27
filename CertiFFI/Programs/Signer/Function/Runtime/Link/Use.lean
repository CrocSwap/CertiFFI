/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Link.Bridge
public section
namespace CertiFFI.Programs.Signer.Runtime.Seal.Paths
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux OSWitness.Standard
open OSWitness.Standard.SealLink OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame
open OSWitness.Deploy.MemLink IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std (State)
open OSWitness.Standard.SealStep LinkConsumers
set_option autoImplicit false
variable {g : Setup} {a : Input} {r : LaunchRecord} {real : Type} [SailReal real]
  {D : DeploymentConstraints r.os} {M : RealSys} {term : LinuxK → Nat → Nat → Prop}
  {S : Seal.Source} {rp : Receipt → Nat → Prop}

variable (br : Bridge g a r real D M term S rp)
include br

theorem singleThread : ExecSingleThread r.os D r.main :=
  single structLink br.inputs

theorem histories :
    TotalProjection r real D S ∧ Corresponds S.actual r.main ∧ SealSCRun S.actual real S.atomicOK :=
  structural structLink br.inputs

/-- Range on path labels transfers to the corresponding raw occurrences.
The per-log TTW premise is needed separately. -/
theorem eventRange
    (walk : TTWCoveredArm (obsOf S rp))
    (bounds : ∀ k s seq ks os kf sf, X g a r k s → RealPath M k s seq ks os kf sf →
      ∀ (i : Nat) (st : _root_.OSWitness.Machine.RunStep) (c : CycleObs), seq[i]? = some st → st.kind = .cycle → ((os[i]?).map Prod.fst).join = some c →
      ∀ e ∈ c.trace.log, Thread.InRange e) :
    SealCovRange S.actual := by
  apply (coverage br.inputs walk).mpr
  intro b hb i st c hi hc hl
  obtain ⟨x,_,_,os,kf,sf,path,labels,_,_⟩ := br.source b hb
  rw [labels i] at hl
  apply bounds _ _ _ _ _ _ _ x path i st c hi hc
  exact hl

end CertiFFI.Programs.Signer.Runtime.Seal.Paths
end
