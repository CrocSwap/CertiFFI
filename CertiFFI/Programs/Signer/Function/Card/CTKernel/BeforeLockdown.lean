/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.KernelExact
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.BeforeLockdown

/-! The entry conditions of the signing claim can hold for a process that has installed no
system-call filter and has not set `no_new_privs`. The machine and the process are those of
`ctSignPageAddressExactPremises`; only these two settings differ. This does not say that the
signing program's own first signing call meets the conditions. -/
public section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Card.Walk.FirstReturn
open CertiFFI.Card.Interrupt.Entry
open ArmFull ArmFull.Functions
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard OSWitness.Standard.SealStep OSWitness.Standard.SealHardware
open OSWitness.Deploy.MemLink
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.MemModel
open CertiFFI.Card.Contract
open CertiFFI.Card.Interrupt
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard
set_option autoImplicit false

theorem CtSignX.withoutFilter {L : CtKernelLayout} {a : CtSignArgs} {img : CtKernelImage}
    {F : ArmFull.Feature → Bool} {sk msg : Bytes 32} {nd : Option (Bytes 32)}
    {r : LaunchRecord} {k : LinuxK} {s : State} (x : CtSignX L a img F sk msg nd r k s) :
    CtSignX L a img F sk msg nd r (Runtime.EntryCard.withoutFilter k) s :=
  ⟨x.env.withoutFilter, x.user, x.system, x.resident⟩

theorem accessWithoutFilter {P : VA → Prop} {k : LinuxK} {s : State} (x : EntryY.AccessOK P k s) :
    EntryY.AccessOK P (Runtime.EntryCard.withoutFilter k) s :=
  ⟨x.read, x.fetch, x.write, x.ram, x.aliases, x.tags, x.tables⟩

/-- The signing claim's entry conditions hold together without a filter, at a page-aligned address.
This theorem uses none of the five mathematical facts behind the claim. They are proved in `ECDSA/Facts/Proved.lean`. -/
theorem ctSignEntryWithoutFilter :
    ∃ (page : Nat) (r : LaunchRecord) (regs : KernelInputs.Registers)
      (F : ArmFull.Feature → Bool) (sk msg : Fin 32 → UInt8) (nd : Option (Fin 32 → UInt8)) (k : LinuxK)
      (s : State),
      (k.seccompFilters = [] ∧ k.noNewPrivs = false) ∧
      (CtSignX (KernelImage.layoutAt (KernelImage.pageBase page) (KernelImage.pageBase_aligned page))
        (KernelInputs.args regs) KernelImage.image F
        (Sha.buffer 32 sk) (Sha.buffer 32 msg) (nd.map (Sha.buffer 32)) r k s ∧ OnCore s) ∧
      EntryY.AccessOK (ctFullScope (KernelImage.layoutAt (KernelImage.pageBase page) (KernelImage.pageBase_aligned page))
        (KernelInputs.args regs)) k s := by
  obtain ⟨page, r, regs, F, sk, msg, nd, k, s, ⟨x, core⟩, access⟩ := ctSignPageAddressExactPremises
  exact ⟨page, r, regs, F, sk, msg, nd, Runtime.EntryCard.withoutFilter k, s, ⟨rfl, rfl⟩,
    ⟨x.withoutFilter, core⟩, accessWithoutFilter access⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
