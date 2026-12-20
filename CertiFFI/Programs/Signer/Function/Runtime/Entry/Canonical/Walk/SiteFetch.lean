/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.IscForms
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.CalleeFetch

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

open CertiFFI.Card.Interrupt
open CertiFFI.Card.Walk (cycleEdge)

theorem callerReference {i : Nat} {p : RunStep} (hi : i < 57)
    (cur : (caller xi).At i p.pre) (edge : cycleEdge r.main k p .user k) :
    Reference (SignerFootprint r) p (word i) := by
  apply Reference.ofReady cur.ready edge
  · have := (caller xi).low
    rw [Context.pc,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  intro j hj
  apply textCovered xi (off := isCanonicalOff) (n := 228) (by decide) (by decide)
  refine ⟨4 * i + j,by omega,?_⟩
  unfold Context.pc
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  rfl

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
