/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.ScalarEntry
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.SharedFacts
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.ScalarReach

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
open CertiFFI.Programs.Signer.Function.CTKernel
open ECDSA Scalar.Math
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 40000

/-- Both shared keys exercise the decode and zero test, then the first signing
attempt's in-place inversion. The runs start at the builder state for that key. -/
theorem scalar {hp : Secp.CoprimeP} {cl : Secp.Closed hp} {ha : Secp.Assoc hp}
    (hf : Secp.FermatP) (hs : Secp.VerifyKeySound hp cl ha) (i : Fin 2) :
    let s := state i
    let E := imageEnv witnessLayout args witnessImage
    let base := innerBase witnessLayout
    let c := (entryCall s (Secp.spec hp cl ha hs) ctx (key i) msg none).inner (envBase witnessLayout)
    let nonce := (scFromBytes (Inner.A.input (c.a.nonce 0))).1
    (∃ n t, 0 < n ∧ SysRun E n s t ∧ t.regs.PSTATE.DIT = 1#1 ∧ t.regs.PSTATE.SSBS = 0#1 ∧
      At E (Gen.CtEcdsaSignInnerBlocks.pcAt base 18) t ∧ holds s (Inner.Key.Tested c) t) ∧
    (∃ n m t u w, SysRun E n s t ∧ At E (Gen.CtEcdsaAttemptBlocks.pcAt base 58) t ∧ atSnap s w t ∧
      w.g[0] = w.sp + 296#64 ∧ w.g[1] = w.sp + 296#64 ∧
      Inner.V.Reads s w.V (w.sp + 296#64) nonce ∧
      Run E m t u ∧ At E (Gen.CtEcdsaAttemptBlocks.pcAt base 59) u ∧
      holds s (Inner.V.Written s w 296 (Scalar.CtScInv.inverse nonce)) u) :=
  ⟨scalarEntry hs ctx (x i) (core i) (acc i),
    Inner.A.entryInverse hf hs ctx (x i) (core i) (acc i) (range i)⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
end
