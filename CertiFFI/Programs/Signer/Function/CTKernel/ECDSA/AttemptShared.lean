/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptReach
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.SharedFacts

/-! Exercise the same first attempt and EC obligations at both shared signing entries. -/
@[expose] public noncomputable section
attribute [local instance] CertiFFI.Programs.Signer.Function.Card.CTKernel.Load.signed
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Math.Limbs4 Scalar.Math EC CertiFFI.Math.WeierstrassJac FE
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 800000

open CertiFFI.Card Walk.OpStep Walk.Region
open CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard
open Linked Gen.CtEcdsaSignInnerBlocks

variable {hp : Secp.CoprimeP} {cl : Secp.Closed hp} {ha : Secp.Assoc hp}
    (hf : Secp.FermatP) (hs : Secp.VerifyKeySound hp cl ha)

open EC.Secp256k1Table

include hf in
theorem sharedAttempts (i : Fin 2) :
    let s := Shared.state i
    let c := (entryCall s (Secp.spec hp cl ha hs) Shared.ctx (Shared.key i) Shared.msg none).inner
      (envBase witnessLayout)
    let E := imageEnv witnessLayout Shared.args witnessImage
    let base := innerBase witnessLayout
    ∃ n m t u v, SysRun E n s t ∧ At E (pcAt base 35) t ∧ atSnap s v t ∧
      AttemptArgs c (c.a.nonce 0) v ∧ AttemptAccess E s v ∧
      V.TableView s v (tableAddress pointBase) ∧ PointSlots E s (v.sp - 496#64) ∧
      Run E m t u ∧ At E (pcAt base 36) u ∧ holds s (Tried c 0) u :=
  entryFirstAttempt hf hs Shared.ctx (Shared.x i) (Shared.core i) (Shared.acc i) (Shared.range i)

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
