/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.SharedFacts
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptEntry
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyExercise

/-! Both shared entries return. Identifying verification inside that run additionally requires
a path to the setup block at word 108 for the corresponding key and digest. -/
@[expose] public noncomputable section
attribute [local instance] CertiFFI.Programs.Signer.Function.Card.CTKernel.Load.signed
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
open CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
open OSWitness.Machine IsaWitness.Std CertiFFI.Card.Walk.Region
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 800000

variable {hp : Secp.CoprimeP} {cl : Secp.Closed hp} {ha : Secp.Assoc hp}
    (hf : Secp.FermatP) (hs : Secp.VerifyKeySound hp cl ha)

include hf hs in
/-- The full execution exists independently of which branch the attempt takes. -/
theorem returning (i : Fin 2) :
    ∃ n t, Run (imageEnv layout args image) n (state i) t ∧ t.regs._PC = args.ret :=
  Inner.V.returning hs ctx (x i) (core i) (acc i) (Inner.A.entryBodies hf hs ctx (x i))

include hf hs in
theorem verifyOnReturn (i : Fin 2) {all : List RunStep} {last : State}
    (reach : Inner.V.ReachesSetup args (state i) (Secp.spec hp cl ha hs) ctx (key i) msg none)
    (full : Inner.V.Prefix (imageEnv layout args image) r.main k (state i) all last)
    (ret : last.regs._PC = args.ret) :
    Inner.V.ContainsVerify args (state i) (Secp.spec hp cl ha hs) ctx (key i) msg none r k all last :=
  Inner.V.onReturn hf hs ctx (x i) (core i) (acc i) reach full ret

include hf hs in
theorem verifyExecuted (i : Fin 2)
    (reach : Inner.V.ReachesSetup args (state i) (Secp.spec hp cl ha hs) ctx (key i) msg none) :
    Inner.V.Executed args (state i) (Secp.spec hp cl ha hs) ctx (key i) msg none r k :=
  Inner.V.execute hf hs ctx (x i) (core i) (acc i)
    (Inner.A.entryBodies hf hs ctx (x i)) reach

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
end
