/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.SharedFacts
public import CertiFFI.Grades.Interface.Observer

/-! Instruction bytes of the two entry states at physical fetch addresses. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
open IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Release.Export.CodeFetchView
open CertiFFI.Grades
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open OSWitness.Machine OSWitness.Standard
set_option autoImplicit false
set_option maxRecDepth 20000

theorem execPA (i : Fin 2) {v : VA} (h : ctCodeScope layout v) :
    el0FetchPA? (state i) v = some (pa v) := by
  have p := witness_code_mapped h
  obtain ⟨_,m,_,hp,_,_,_,_,f⟩ := readbackOf (bt := .ctKernel) v (mapped_of_page p)
  change m.pa = pa v at hp
  rw [fetchPA, f (by rw [ex,p]; rfl), hp]

private theorem byteAt (i : Fin 2) (off j : Nat) (fit : off + j < layout.textLen) :
    (state i).mem.get? (pa (layout.textBase + BitVec.ofNat 64 off) + j) =
      some (image.codeByte (off+j)) := by
  have h := mapped_of_page (witness_code_mapped ⟨off+j,fit,rfl⟩)
  have room : layout.textBase.toNat + layout.textLen < 2^64 := by decide +kernel
  have eq : pa (layout.textBase + BitVec.ofNat 64 off) + j =
      pa (layout.textBase + BitVec.ofNat 64 (off+j)) := by
    unfold pa
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [eq, ← readMapped i h]
  exact (x i).user.codeBytes _ fit

private theorem pack (a b c d : BitVec 8) :
    (d.zeroExtend 32 <<< 24 ||| c.zeroExtend 32 <<< 16 |||
      b.zeroExtend 32 <<< 8 ||| a.zeroExtend 32) = codeWord a b c d := by
  have h := BitVec.setWidth_append_append_append_eq_shiftLeft_setWidth_or
    (b := d) (b' := c) (b'' := b) (b''' := a) (w'''' := 32)
  rw [BitVec.setWidth_eq] at h
  exact h.symm

theorem codeBytes (i : Fin 2) (off : Nat) (fit : off+4 ≤ layout.textLen) :
    readWord32 (state i).mem (pa (layout.textBase + BitVec.ofNat 64 off)) =
      some (codeWord (image.codeByte off) (image.codeByte (off+1))
        (image.codeByte (off+2)) (image.codeByte (off+3))) := by
  have first := byteAt i off 0 (by omega)
  simp only [Nat.add_zero] at first
  unfold readWord32
  rw [first, byteAt i off 1 (by omega), byteAt i off 2 (by omega), byteAt i off 3 (by omega)]
  exact congrArg some (pack _ _ _ _)

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
end
