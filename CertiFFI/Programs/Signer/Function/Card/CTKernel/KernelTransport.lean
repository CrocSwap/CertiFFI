/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.KernelImage
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryWitness
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.NonceStep

/-! Relate the ELF to the linked execution proof only on the two extents
read by the contract. The caller and the nonce use the same environment. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.KernelImage
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
open OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 40000

theorem placement : layout = witnessLayout := rfl

private theorem offset (p : BitVec 64) (off len i : Nat)
    (base : p.toNat = bias + off) (fits : bias + off + len < 2^64) (hi : i < len) :
    (p + BitVec.ofNat 64 i).toNat = bias + (off + i) := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, base]
  omega

theorem textBytes (i : Nat) (hi : i < layout.textLen) :
    image.codeByte i = witnessImage.codeByte i := by
  have addr := offset witnessLayout.textBase Facts.ct.envelope layout.textLen i
    (by decide +kernel) (by decide +kernel) hi
  obtain ⟨before,lo,upper⟩ := textRange hi
  have start : ¬ bias + (Facts.ct.envelope + i) < bias := by omega
  have after : ¬ Facts.ct.envelope + i < Facts.load0Filesz := by omega
  change _ = virtualByte (witnessLayout.textBase + BitVec.ofNat 64 i)
  simp only [virtualByte, addr, Nat.add_sub_cancel_left, ite_eq_right start, ite_eq_right after,
    ite_eq_left (And.intro lo upper)] <;> rfl

theorem dataBytes (i : Nat) (hi : i < layout.rodataLen) :
    image.rodataByte i = witnessImage.rodataByte i := by
  have addr := offset witnessLayout.rodataBase Facts.ct.gTable layout.rodataLen i
    (by decide +kernel) (by decide +kernel) hi
  have start : ¬ bias + (Facts.ct.gTable + i) < bias := by omega
  have z : Facts.load0Vaddr = 0 := by decide +kernel
  have upper := (dataRange hi).2
  rw [z, Nat.zero_add] at upper
  change _ = virtualByte (witnessLayout.rodataBase + BitVec.ofNat 64 i)
  simp only [virtualByte, addr, Nat.add_sub_cancel_left, ite_eq_right start, ite_eq_left upper] <;> rfl

variable {a : CtSignArgs} {r : LaunchRecord} {k : LinuxK} {s : State}
  {F : ArmFull.Feature → Bool} {sk msg : Bytes 32} {nd : Option (Bytes 32)}

private theorem transfer {L : CtKernelLayout} {x y : CtKernelImage}
    (code : ∀ i < L.textLen, x.codeByte i = y.codeByte i)
    (data : ∀ i < L.rodataLen, x.rodataByte i = y.rodataByte i)
    (h : CtSignX L a x F sk msg nd r k s) : CtSignX L a y F sk msg nd r k s := by
  have u := h.user
  exact ⟨h.env, ⟨u.pc, u.x0, u.x1, u.x2, u.x3, u.x4, u.sp, u.link, u.el, u.ssbs,
    u.hasNdata_iff, u.skBytes, u.msgBytes, u.ndBytes,
    fun i hi => (u.codeBytes i hi).trans (congrArg some (code i hi)),
    fun i hi => (u.rodataBytes i hi).trans (congrArg some (data i hi))⟩, h.system, h.resident⟩

private theorem sameEnvironment {L : CtKernelLayout} {x y : CtKernelImage} (a : CtSignArgs)
    (code : ∀ i < L.textLen, x.codeByte i = y.codeByte i) : imageEnv L a x = imageEnv L a y := by
  have word (i : Nat) (hi : i + 4 ≤ L.textLen) : imageWord x i = imageWord y i := by
    unfold imageWord
    rw [code i (by omega), code (i+1) (by omega), code (i+2) (by omega), code (i+3) (by omega)]
  have eq : (imageEnv L a x).code = (imageEnv L a y).code := by
    funext pc w
    apply propext
    constructor
    · rintro ⟨st, i, hi, al, atPc, bytes⟩
      exact ⟨st, i, hi, al, atPc, (word i hi).symm.trans bytes⟩
    · rintro ⟨st, i, hi, al, atPc, bytes⟩
      exact ⟨st, i, hi, al, atPc, (word i hi).trans bytes⟩
  exact congrArg (fun code => { imageEnv L a x with code := code }) eq

/-! The lengths of the two extents do not depend on the load address. -/
variable [Load]

theorem entry : CtSignX Load.layout a image F sk msg nd r k s ↔
    CtSignX Load.layout a witnessImage F sk msg nd r k s :=
  ⟨transfer textBytes dataBytes,
   transfer (fun i h => (textBytes i h).symm) (fun i h => (dataBytes i h).symm)⟩

theorem environment (a : CtSignArgs) :
    imageEnv Load.layout a image = imageEnv Load.layout a witnessImage :=
  sameEnvironment a textBytes

theorem nonce (a : CtSignArgs) (r : LaunchRecord) :
    Nonce.indexedAt Load.layout a image r = Nonce.indexedLoad r a :=
  Nonce.indexedAt_congr Load.layout a r (environment a)

end CertiFFI.Programs.Signer.Function.Card.CTKernel.KernelImage
end
