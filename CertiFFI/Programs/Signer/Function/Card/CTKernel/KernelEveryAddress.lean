/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.KernelLoad
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EnvelopeResult

public section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Card.Walk.FirstReturn CertiFFI.Card.Interrupt
open CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle

/-- The signing statement for every load address. It differs from `ctSignKernel` only in the layout: the program may be loaded at
any address that is a multiple of 4096. That the function's code, tables, stack area, inputs and output lie
below 2^48 is already a condition of
`CtSignX`, for the old statement as well.

`base` is not `r.base`: neither this statement nor `ctSignKernel` uses the field `base` of the launch record. -/
theorem ctSignEveryAddress (hp : Secp.CoprimeP) (hf : Secp.FermatP) (cl : Secp.Closed hp)
    (ha : Secp.Assoc hp) (hs : Secp.VerifyKeySound hp cl ha)
    (base : BitVec 64) (page : base.toNat % 4096 = 0)
    (r : LaunchRecord) (regs : KernelInputs.Registers) (F : ArmFull.Feature → Bool)
    (ctx : Fin 200 → UInt8) (sk msg : Fin 32 → UInt8) (nd : Option (Fin 32 → UInt8))
    (k : LinuxK) (s : State) :
    CtSignContract Replay.limit r (KernelImage.layoutAt base page) (KernelInputs.args regs)
      KernelImage.image F (Secp.spec hp cl ha hs)
      (nonceRfc6979_as_nonceCallee
        (Nonce.indexedAt (KernelImage.layoutAt base page) (KernelInputs.args regs) KernelImage.image r))
      (Sha.buffer 200 ctx) (Sha.buffer 32 sk) (Sha.buffer 32 msg) (nd.map (Sha.buffer 32)) k s := by
  rintro ⟨x, core⟩ acc
  obtain ⟨load, same⟩ := KernelImage.loadAt x.system.disjoint
  revert x acc
  rw [same]
  intro x acc
  rw [KernelImage.nonce]
  exact EnvelopeRows.recordedResult hf hs (Sha.buffer 200 ctx) (KernelImage.entry.mp x) core acc

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
