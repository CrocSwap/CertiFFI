/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.KernelTransport
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.KernelInputs

/-! The signing kernel of the signer, loaded at any address that is a multiple of 4096. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Programs.Signer.Runtime
set_option autoImplicit false
set_option maxRecDepth 40000

/-- The signing kernel of the signer when the program is loaded at `base`. Only the two start
addresses depend on `base`. All lengths and offsets are those of the program file. -/
def KernelImage.layoutAt (base : BitVec 64) (page : base.toNat % 4096 = 0) : CtKernelLayout :=
  { KernelImage.layout with
    textBase := base + BitVec.ofNat 64 Facts.ct.envelope
    rodataBase := base + BitVec.ofNat 64 Facts.ct.gTable
    text_align := by
      have aligned : Facts.ct.envelope % 4 = 0 := by decide +kernel
      generalize Facts.ct.envelope = e at aligned
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega }

/-- At the address of the example machine the new layout is the one of the signed statement. -/
theorem KernelImage.layoutAt_signed :
    KernelImage.layoutAt (BitVec.ofNat 64 Seal.ProgramWitness.bias) (by decide +kernel) = KernelImage.layout := rfl

/-- The entry conditions already bound the address: the code ends at or below 2^48. The proof needs no
further premise about how high the program lies. -/
theorem KernelImage.below {base : BitVec 64} {page : base.toNat % 4096 = 0} {a : CtSignArgs}
    (h : CtSignDisjoint (KernelImage.layoutAt base page) a) :
    (KernelImage.layoutAt base page).textBase.toNat + (KernelImage.layoutAt base page).textLen ≤ 2^48 := by
  have len : 0 < (KernelImage.layoutAt base page).textLen ∧
      (KernelImage.layoutAt base page).textLen < 2^23 := by
    show 0 < KernelImage.layout.textLen ∧ KernelImage.layout.textLen < 2^23
    decide +kernel
  have first := h.low_half _ (.inl ⟨0, len.1, rfl⟩)
  have last := h.low_half _ (.inl ⟨(KernelImage.layoutAt base page).textLen - 1, by omega, rfl⟩)
  revert first last len
  generalize (KernelImage.layoutAt base page).textLen = n
  generalize (KernelImage.layoutAt base page).textBase = t
  intro len first last
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at first last
  have := t.isLt
  omega


/-- The entry conditions give the bounds that the proof needs, for every base. -/
theorem KernelImage.loadAt {base : BitVec 64} {page : base.toNat % 4096 = 0} {a : CtSignArgs}
    (h : CtSignDisjoint (KernelImage.layoutAt base page) a) :
    ∃ load : Load, KernelImage.layoutAt base page = @Load.layout load := by
  have text := h.low_half _ (.inl ⟨0, (by decide +kernel : 0 < KernelImage.layout.textLen), rfl⟩)
  have data := h.low_half _ (.inr (.inl ⟨0, (by decide +kernel : 0 < KernelImage.layout.rodataLen), rfl⟩))
  have t : ((base + BitVec.ofNat 64 Facts.ct.envelope) + BitVec.ofNat 64 0).toNat < 2^48 := text
  have d : ((base + BitVec.ofNat 64 Facts.ct.gTable) + BitVec.ofNat 64 0).toNat < 2^48 := data
  have sum (k : Nat) : BitVec.ofNat 64 (base.toNat + k) = base + BitVec.ofNat 64 k := by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [BitVec.add_zero, ← sum, BitVec.toNat_ofNat] at t d
  let load : Load := ⟨base.toNat, page, by omega, by omega⟩
  refine ⟨load, ?_⟩
  have e1 : @Load.textAt load = base + BitVec.ofNat 64 Facts.ct.envelope := sum _
  have e2 : (@Load.layout load).rodataBase = base + BitVec.ofNat 64 Facts.ct.gTable := sum _
  unfold KernelImage.layoutAt Load.layout
  congr 1

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
