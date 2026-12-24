/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Values
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryCard

/-! Connect the retry-loop result to the signing card after envelope return.
One logical-content preservation fact supplies both E1 and the card frame. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open OSWitness.Machine OSWitness.Linux IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Std.UserView OSWitness.Contract OSWitness.Deploy OSWitness.Standard
open CertiFFI.Card.Contract CertiFFI.Card.Interrupt
open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open IsaWitness.Std.MemModel CertiFFI.Programs.Signer.Runtime.EntryCard
set_option autoImplicit false

theorem Finish.post {r : LaunchRecord} {L : CtKernelLayout} {a : CtSignArgs}
    {es : EcdsaSpec} {args : Inputs} {k l : LinuxK} {s t : State} {out : Bytes 65}
    (rc : NonceRfc6979Contract (LinuxK × State) CycleObs (ctSignFrame r L a) Drbg.model)
    (h : Finish es args t.regs.gpr[0] out)
    (read : readSig65 r a (l,t) out)
    (clear : CtSignScrubbed r a s (l,t))
    (abi : CertiFFI.Card.PreservedV1 (userSide s) (userSide t))
    (mem : (ctSignFrame r L a).rel (k,s) (l,t)) :
    CtSignPost r L a es (nonceRfc6979_as_nonceCallee rc)
      args.ctx args.sk args.msg args.nd k s l t := by
  obtain ⟨i, hi, e1⟩ := h.e1 (clear := CtSignScrubbed r a s)
    (nonceRfc6979_as_nonceCallee rc) (fun _ _ => rfl) mem clear
  exact ctSignPost_of_e1 hi read h.bit e1 h.zero
    ⟨abi, fun v hv away _ => (mem v hv away).symm⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
end
