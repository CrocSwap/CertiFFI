/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryLinked
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.NonceEntry
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptEntry

/-! Functional entry with the indexed nonce contract. The replay hypothesis
ranges over the actual returning run from the specified machine state. -/
@[expose] public noncomputable section
attribute [local instance] CertiFFI.Programs.Signer.Function.Card.CTKernel.Load.signed
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Walk.FirstReturn
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

variable {hp : Secp.CoprimeP} {cl : Secp.Closed hp} {ha : Secp.Assoc hp}
  (hf : Secp.FermatP) (hs : Secp.VerifyKeySound hp cl ha)

include hf in
theorem functional {a : CtSignArgs} {F : ArmFull.Feature → Bool}
    {r : LaunchRecord} {k : LinuxK} {s : State}
    {ctx : Bytes 200} {sk msg : Bytes 32} {nd : Option (Bytes 32)}
    (forms : ReturnForms r witnessLayout a (imageEnv witnessLayout a witnessImage) k s) :
    CtSignContract Replay.limit r witnessLayout a witnessImage F (Secp.spec hp cl ha hs)
      (nonceRfc6979_as_nonceCallee (Nonce.indexed r a)) ctx sk msg nd k s :=
  ctSignContract_of_linked hs (Nonce.indexed r a)
    (fun x _ _ => ⟨Inner.A.entryBodies hf hs ctx x, forms⟩)

namespace Shared

open OSWitness.Contract OSWitness.Deploy
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open CertiFFI.Card.Interrupt CertiFFI.Card.Rules.Release.Export
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-- Entry controls, the first nonce invocation and the conditional physical
inputs all use the same initial state. No returning trace is required. -/
theorem profileExercise (i : Fin 2) (hs : Secp.VerifyKeySound hp cl ha) :
    entryConfig r (ctFullScope layout args) (MachineProfile (state i)) k (state i) ∧
    (∀ (M : RealSys) (D : DeploymentConstraints r.os) (C : ChipMemConfig),
      CtSignPhysical r layout args D M C (state i) →
      Inputs r D M C (ctFullScope layout args)
        (entryConfig r (ctFullScope layout args) (MachineProfile (state i)))) ∧
    Nonce.Exercise r args k (state i)
      ((entryCall (state i) (Secp.spec hp cl ha hs) ctx (key i) msg none).inner (envBase layout)) := by
  have e := x i
  have pc := e.atEntry (core i).facts (witnessPlacement.text (a := args))
    e.system.btype e.system.os.dataBacked
  exact ⟨e.initial (core i).facts (acc i) pc, fun _ _ _ h => h.bind (core i).facts, Nonce.exercise hs i⟩

include hf in
theorem functionalExercise (i : Fin 2)
    (forms : ReturnForms r layout args (imageEnv layout args image) k (state i)) :
    Nonce.Exercise r args k (state i)
      ((entryCall (state i) (Secp.spec hp cl ha hs) ctx (key i) msg none).inner (envBase layout)) ∧
    CtSignResult Replay.limit r layout args (Secp.spec hp cl ha hs)
      (nonceRfc6979_as_nonceCallee (Nonce.indexed r args)) ctx (key i) msg none k (state i) :=
  ⟨Nonce.exercise hs i, functional hf hs forms ⟨x i, core i⟩ (acc i)⟩

end Shared
end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
