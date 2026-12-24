/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.SharedFacts
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.LinkedCandidate

/-! Both synthesized entries reach the first RFC6979 candidate using the
loaded image and their own key. The E1 model premises remain hypotheses. -/
@[expose] public noncomputable section
attribute [local instance] CertiFFI.Programs.Signer.Function.Card.CTKernel.Load.signed
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
open CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
set_option autoImplicit false
set_option maxRecDepth 20000

theorem firstCandidate {hp : Secp.CoprimeP} {cl : Secp.Closed hp} {ha : Secp.Assoc hp}
    (hs : Secp.VerifyKeySound hp cl ha) (i : Fin 2) :
    Linked.ReachesCandidate args (state i) (Secp.spec hp cl ha hs) ctx (key i) msg none :=
  Linked.entryCandidate hs ctx (x i) (core i) (acc i) (range i)

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
end
