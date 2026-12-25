/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.ExactSign
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.FactsProved.ExactStatement
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Facts.CurveSpec
import CertiFFI.Card.WitnessType

/-! The exact signing claim without mathematical assumptions, and its example. The statement alone: `ExactStatement.lean`. -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Card.Walk.FirstReturn CertiFFI.Card.Interrupt
open CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

/-- **The exact signing claim**: when `ct_ecdsa_sign_envelope` reports success, and which 65 bytes it then writes.
It holds for every load address that is a multiple of 4096 (4096 times `page`).

**What it does.** When the function returns, x0 is 1 or 0. x0 = 1 exactly when the secret key is valid and the first
usable one among the first 256 nonce candidates of RFC 6979 passes the function's own final check. Then the 65 output
bytes are the signature made with that candidate: r, the low s, and the recovery byte. r and s are a valid signature of
the 32-byte message hash for that key. If x0 = 0, all 65 output bytes are zero. In both cases the function wrote only to its
output and to its own stack area, and it left zeros in the part of the stack it worked in and in x1 to x18.
`Facts.curveSpec` is ECDSA on secp256k1; its constants are in `Facts.curve_constants`.

**On which runs.** If nothing interrupts the call, it returns within a fixed number of steps (`Replay.limit`), with this
result. The same result holds on every run in which Linux pauses the call for interrupts from the timer or a device, if
the function returns. That it returns on such a run is not claimed.

**What stays assumed**, as conditions in the statement. At the start of the call: `CtSignX` (among others: the function's
code and tables are in memory at that address, the output buffer and the stack overlap neither each other nor the rest,
and the process has one thread), `OnCore` (the processor is a core of the GB10) and `EntryY.AccessOK` (the memory can be accessed). For runs with
interrupts also `CtSignPhysical` (the processor and Linux behave as in our models) and `Fetches` (a condition on each
instruction fetch). No fact about numbers or the curve is assumed. Not claimed: that ECDSA is secure, or that the function
runs in constant time. -/
theorem ctSignPageAddressExactFactsProved (page : Nat)
    (r : LaunchRecord) (regs : KernelInputs.Registers) (F : ArmFull.Feature → Bool)
    (ctx : Fin 200 → UInt8) (sk msg : Fin 32 → UInt8) (nd : Option (Fin 32 → UInt8))
    (k : LinuxK) (s : State) :
    CtSignExactContract Replay.limit r
      (KernelImage.layoutAt (KernelImage.pageBase page) (KernelImage.pageBase_aligned page)) (KernelInputs.args regs)
      KernelImage.image F Facts.curveSpec
      (nonceRfc6979_as_nonceCallee
        (Nonce.indexedAt (KernelImage.layoutAt (KernelImage.pageBase page) (KernelImage.pageBase_aligned page))
          (KernelInputs.args regs) KernelImage.image r))
      (Sha.buffer 200 ctx) (Sha.buffer 32 sk) (Sha.buffer 32 msg) (nd.map (Sha.buffer 32)) k s :=
  ctSignPageAddressExact Facts.coprimeP Facts.fermatP Facts.closed Facts.assoc Facts.verifyKeySound
    page r regs F ctx sk msg nd k s

/-- The theorem proves exactly the statement in `ExactStatement.lean`. -/
theorem ctSignPageAddressExactFactsProved_statement : CtSignPageAddressExactFactsProvedStatement :=
  ctSignPageAddressExactFactsProved

/-- One state meets all conditions on the start of the call (`CtSignX`, `OnCore`, `EntryY.AccessOK`), at the load address
0xe19a13600000, and the conclusion holds for it. The example has no hypothesis left, and no
fact about numbers or the curve is assumed. It is a statement about our models of the processor and of Linux, not about a
real machine. The state is constructed; no recorded run is part of this. It
does not show that x0 = 1 for this state, nor a machine that satisfies `CtSignPhysical`. -/
theorem ctSignPageAddressExactFactsProvedExercise : phasec_witness_type% ctSignPageAddressExactFactsProved [] [] := by
  obtain ⟨r, regs, F, sk, msg, nd, k, s, enter, access⟩ := ctSignEveryAddressPremises
  exact ⟨0xe19a13600, r, regs, F, fun _ => 0, sk, msg, nd, k, s, trivial, enter, access,
    ctSignPageAddressExactFactsProved 0xe19a13600 r regs F (fun _ => 0) sk msg nd k s enter access⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
