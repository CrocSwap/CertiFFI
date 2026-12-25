/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.KernelEveryAddress
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Facts.CurveSpec

/-! The signing statement with the load address as an argument, without mathematical assumptions. -/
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

/-- `ct_ecdsa_sign_envelope` signs correctly or reports failure, for every load address `base` that is a multiple of 4096.
This is the claim `ctSignPageAddressFactsProved`, with the address and its condition as two arguments.

When the function returns, x0 is 1 or 0. If x0 = 1, the secret key is valid
and the first 64 output bytes (r, then s) are a valid signature of the 32-byte message hash for that key, with s at most
n/2; its nonce is one of the first 256 candidates of RFC 6979. Output byte 65, the recovery byte, is not described here.
If x0 = 0, all 65 output bytes are zero. In both cases the function wrote only to its output and to its own stack area,
and it left zeros in the part of the stack it worked in and in x1 to x18.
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
theorem ctSignEveryAddressFactsProved (base : BitVec 64) (page : base.toNat % 4096 = 0)
    (r : LaunchRecord) (regs : KernelInputs.Registers) (F : ArmFull.Feature → Bool)
    (ctx : Fin 200 → UInt8) (sk msg : Fin 32 → UInt8) (nd : Option (Fin 32 → UInt8))
    (k : LinuxK) (s : State) :
    CtSignContract Replay.limit r (KernelImage.layoutAt base page) (KernelInputs.args regs) KernelImage.image F
      Facts.curveSpec
      (nonceRfc6979_as_nonceCallee
        (Nonce.indexedAt (KernelImage.layoutAt base page) (KernelInputs.args regs) KernelImage.image r))
      (Sha.buffer 200 ctx) (Sha.buffer 32 sk) (Sha.buffer 32 msg) (nd.map (Sha.buffer 32)) k s :=
  ctSignEveryAddress Facts.coprimeP Facts.fermatP Facts.closed Facts.assoc Facts.verifyKeySound
    base page r regs F ctx sk msg nd k s

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
