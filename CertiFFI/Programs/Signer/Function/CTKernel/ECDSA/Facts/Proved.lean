/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Facts.Group
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Facts.Sound

/-! The five mathematical premises of the ECDSA signing claim, proved with Lean's core library only (no Mathlib).
   The statements are CertiFFI's own definitions (Carrier.lean and Secp.lean). -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Facts
open CertiFFI.Programs.Signer.Function.CTKernel
open CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Secp
open CertiFFI.Programs.Signer.Function.CTKernel.EC.Secp256k1Table
set_option autoImplicit false

theorem secpP_eq : secpP = Facts.Primes.P := by decide +kernel
theorem feP_eq : FE.feP = Facts.Primes.P := by decide +kernel

theorem coprimeP : CoprimeP := by
  unfold CoprimeP; rw [secpP_eq]; exact Facts.Primes.primeP.1.2

theorem fermatP : FermatP := by
  unfold FermatP; rw [feP_eq]; exact Facts.Primes.primeP.2

/-- Addition stays on the curve, for every proof of `CoprimeP`. -/
theorem closed_all (hp : CoprimeP) : Closed hp := fun a b => Facts.Group.closed' hp a.property b.property

/-- Addition is associative, for every proof of `CoprimeP`. -/
theorem assoc_all (hp : CoprimeP) : Assoc hp := fun a b c => Facts.Group.assoc hp a.property b.property c.property

theorem closed : Closed coprimeP := fun a b => Facts.Group.closed' coprimeP a.property b.property

theorem assoc : Assoc coprimeP := fun a b c => Facts.Group.assoc coprimeP a.property b.property c.property

theorem verifyKeySound : VerifyKeySound coprimeP closed assoc := Facts.Sound.verifyKeySound coprimeP closed assoc

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Facts
end
