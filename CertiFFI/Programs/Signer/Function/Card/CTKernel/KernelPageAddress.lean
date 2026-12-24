/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.KernelEveryAddressPremises
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.ModelExercise
import CertiFFI.Card.WitnessType

/-! The signing claim for every load address, with the number of the page as a plain number, and one example. The state of
the example is the constructed one of `KernelEveryAddressPremises`, at the load address 0xe19a13600000. The conclusion comes
from the theorem itself; no recorded run is part of this. -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Programs.Signer.Runtime.Seal
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card.Walk.FirstReturn CertiFFI.Card.Interrupt
open CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

/-- The load address with the number `page`: 4096 times `page`, as a 64-bit address. -/
def KernelImage.pageBase (page : Nat) : BitVec 64 := BitVec.ofNat 64 (4096 * page)

theorem KernelImage.pageBase_aligned (page : Nat) : (KernelImage.pageBase page).toNat % 4096 = 0 := by
  rw [KernelImage.pageBase, BitVec.toNat_ofNat]
  omega

/-- Every address that is a multiple of 4096 is one of these. So `ctSignPageAddress` is about every such address. -/
theorem KernelImage.pageBase_every (base : BitVec 64) (page : base.toNat % 4096 = 0) :
    KernelImage.pageBase (base.toNat / 4096) = base := by
  apply BitVec.eq_of_toNat_eq
  have := base.isLt
  rw [KernelImage.pageBase, BitVec.toNat_ofNat]
  omega

/-- The signing statement for every load address: `ctSignEveryAddress`, with the address given by the number of its page.
`KernelImage.pageBase_every` says that no multiple of 4096 is left out. -/
theorem ctSignPageAddress (hp : Secp.CoprimeP) (hf : Secp.FermatP) (cl : Secp.Closed hp)
    (ha : Secp.Assoc hp) (hs : Secp.VerifyKeySound hp cl ha) (page : Nat)
    (r : LaunchRecord) (regs : KernelInputs.Registers) (F : ArmFull.Feature → Bool)
    (ctx : Fin 200 → UInt8) (sk msg : Fin 32 → UInt8) (nd : Option (Fin 32 → UInt8))
    (k : LinuxK) (s : State) :
    CtSignContract Replay.limit r
      (KernelImage.layoutAt (KernelImage.pageBase page) (KernelImage.pageBase_aligned page)) (KernelInputs.args regs)
      KernelImage.image F (Secp.spec hp cl ha hs)
      (nonceRfc6979_as_nonceCallee
        (Nonce.indexedAt (KernelImage.layoutAt (KernelImage.pageBase page) (KernelImage.pageBase_aligned page))
          (KernelInputs.args regs) KernelImage.image r))
      (Sha.buffer 200 ctx) (Sha.buffer 32 sk) (Sha.buffer 32 msg) (nd.map (Sha.buffer 32)) k s :=
  ctSignEveryAddress hp hf cl ha hs _ _ r regs F ctx sk msg nd k s

/-- The machine is chosen before any mathematical assumption. Under the five assumptions, the conclusion holds for the
same machine. -/
theorem ctSignPageAddressExercise :
    phasec_witness_type% ctSignPageAddress [] [] assumingModels [
      "CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Secp.CoprimeP",
      "CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Secp.FermatP",
      "CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Secp.Closed",
      "CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Secp.Assoc",
      "CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Secp.VerifyKeySound"] := by
  obtain ⟨r, regs, F, sk, msg, nd, k, s, enter, access⟩ := ctSignEveryAddressPremises
  refine ⟨0xe19a13600, r, regs, F, fun _ => 0, sk, msg, nd, k, s, ⟨enter, access⟩, ?_⟩
  intro hp hf cl ha hs
  exact ModelExercise.exercises hp hf cl ha hs
    ⟨enter, access, ctSignPageAddress hp hf cl ha hs _ r regs F (fun _ => 0) sk msg nd k s enter access⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
