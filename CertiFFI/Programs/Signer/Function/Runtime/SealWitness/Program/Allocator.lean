/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.AllocData

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame OSWitness.Deploy
open CertiFFI.Programs.Signer.Function.Card.LessThanBit CertiFFI.Card.Runtime
open IsaWitness.Std (State)
open IsaWitness.Chip IsaWitness.Chip.GB10
open CertiFFI.Card.OS.Standard.Call
set_option autoImplicit false

def l1Entry (i : Nat) : VA := if i = 1 then 0x30020000 else 0

theorem l1Read {s : State} (read : Readback s) (i : Nat) (hi : i < 16384) :
    WordAt s (0x30000000 + BitVec.ofNat 64 (8 * i)) (l1Entry i) := by
  let p : VA := BitVec.ofNat 64 0x30000000 + BitVec.ofNat 64 (8 * i)
  have hp : p.toNat = 0x30000000 + 8 * i := by
    simp only [p, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h := heapRead read (p := p) (by omega) (by omega) (by omega)
  have eq : heapWord p.toNat = l1Entry i := by
    unfold heapWord l1Entry
    by_cases i1 : i = 1 <;> simp (disch := omega) only [ite_eq_right, ite_eq_left]
  rw [eq] at h
  exact h

theorem l2Read {s : State} (read : Readback s) (i : Nat) (hi : i < 8192) :
    WordAt s (0x30020000 + BitVec.ofNat 64 (8 * i)) (l2Entry i) := by
  let p : VA := BitVec.ofNat 64 0x30020000 + BitVec.ofNat 64 (8 * i)
  have hp : p.toNat = 0x30020000 + 8 * i := by
    simp only [p, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h := heapRead read (p := p) (by omega) (by omega) (by omega)
  have eq : heapWord p.toNat = l2Entry i := by
    unfold heapWord
    simp (disch := omega) only [ite_eq_right, ite_eq_left]
    congr 1
    omega
  rw [eq] at h
  exact h

theorem ownerRead {s : State} (read : Readback s) (i : Nat) (nz : l2Entry i ≠ 0) :
    WordAt s (l2Entry i) 0x50000800 := by
  unfold l2Entry at *
  split
  · exact wordCheck_sound read ownerWords.1
  split
  · exact wordCheck_sound read ownerWords.2.1
  split
  · exact wordCheck_sound read ownerWords.2.2
  · split at nz <;> simp_all

/-- Every level-one slot, all slots of each nonzero level-two table, the
owner of every mapped page and all abandoned counters in one user view. -/
theorem allocator {r : LaunchRecord} {s : State} (read : Readback s)
    (base : r.base = BitVec.ofNat 64 bias) (tls : (userRegs s).tlsRW = 0x50000800) :
    T3.dimensions r 43 s ∧ SealAlloc (T3.layout r 43) (userSide s) := by
  refine ⟨dimensions read base, (T3.layout_fields r 43).2.2.2.2,
          ⟨0x30000000, ?_, by decide, ?_⟩, counters read base⟩
  · change WordAt s (addr r Facts.miPageMapOff) _
    rw [pointer_eq base]
    exact wordCheck_sound read mapWord
  · intro i hi
    refine ⟨l1Entry i, l1Read read i hi, ?_⟩
    intro hn j hj
    have e : l1Entry i = 0x30020000 := by unfold l1Entry at *; split <;> simp_all
    rw [e]
    refine ⟨l2Entry j, l2Read read j hj, ?_⟩
    intro nz
    change WordAt s _ (userRegs s).tlsRW
    rw [tls]
    exact ownerRead read j nz

end CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
end
