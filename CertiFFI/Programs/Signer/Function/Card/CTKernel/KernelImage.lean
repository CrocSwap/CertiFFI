/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryCard
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.PremiseM2
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.SignerPlacement

/-! Fixed placement of the signing kernel. File offsets are obtained from
the pinned ELF facts. The two streams read the executable and read-only
segments of the same signer image used by the launch contract. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.KernelImage
open CertiFFI.Programs.Signer.Runtime
set_option autoImplicit false

/-- Selected load bias in the linked proof. It is independent of the ELF. -/
abbrev loadBias := SignerImage.loadBias

def layout : CtKernelLayout where
  textBase := BitVec.ofNat 64 (loadBias + Facts.ct.envelope)
  textLen := Facts.ct.textEnd - Facts.ct.envelope
  rodataBase := BitVec.ofNat 64 (loadBias + Facts.ct.gTable)
  rodataLen := Facts.ct.constantsEnd - Facts.ct.gTable
  envOff := 0
  innerOff := Facts.ct.inner - Facts.ct.envelope
  gTableOff := 0
  sha256KOff := Facts.ct.sha256K - Facts.ct.gTable
  gTable_in := by decide +kernel
  sha256K_in := by decide +kernel
  env_in := by decide +kernel
  inner_in := by decide +kernel
  text_align := by decide +kernel
  env_align := by decide +kernel
  inner_align := by decide +kernel

def image : CtKernelImage where
  codeByte i := (hexByteAt SignerImage.seg1 (Facts.ct.envelope + i - Facts.load1Vaddr)).getD 0
  rodataByte i := (hexByteAt SignerImage.seg0 (Facts.ct.gTable + i - Facts.load0Vaddr)).getD 0

theorem textRange {i : Nat} (h : i < layout.textLen) :
    Facts.load0Filesz ≤ Facts.ct.envelope + i ∧
    Facts.load1Vaddr ≤ Facts.ct.envelope + i ∧
    Facts.ct.envelope + i < Facts.load1Vaddr + Facts.load1Filesz := by
  have : Facts.load0Filesz ≤ Facts.ct.envelope ∧ Facts.load1Vaddr ≤ Facts.ct.envelope ∧
      Facts.ct.envelope + layout.textLen ≤ Facts.load1Vaddr + Facts.load1Filesz := by decide +kernel
  omega

theorem dataRange {i : Nat} (h : i < layout.rodataLen) :
    Facts.load0Vaddr ≤ Facts.ct.gTable + i ∧
    Facts.ct.gTable + i < Facts.load0Vaddr + Facts.load0Filesz := by
  have : Facts.load0Vaddr ≤ Facts.ct.gTable ∧
      Facts.ct.gTable + layout.rodataLen ≤ Facts.load0Vaddr + Facts.load0Filesz := by decide +kernel
  omega

end CertiFFI.Programs.Signer.Function.Card.CTKernel.KernelImage
end
