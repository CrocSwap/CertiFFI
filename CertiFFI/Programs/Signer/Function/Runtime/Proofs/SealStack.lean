/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.ContractNonvacuous

public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Programs.Signer.Function.Deploy
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy OSWitness.Linux
open IsaWitness.Std (State)

/-- A single stack byte suffices. The reserve must still contain it at the
qualifying entry. A launch-time observation alone does not suffice. -/
theorem no_behaviour_of_stack {r : LaunchRecord} {D : DeploymentConstraints r.os}
    {P : CertiFFI.Abi.ProgramFacts} {x : RealRun} {ys : List State} {ks : List LinuxK}
    {i : Nat} {s : State} {k : LinuxK} {va : VA}
    (hit : CardEntryAt r.vvar r.vdso r.fa Rat D r.tidOf r.main r.base P (SignerFootprint r) x ys ks i s k)
    (low : SignerFootprint r va) (stack : k.stackReserve va) (L : Launcher) :
    ¬ ProgBehaviour r.vvar r.vdso r.fa Rat D r.tidOf r.main L r.base P (SignerFootprint r) := by
  intro h
  obtain ⟨_, _, _, _, away, _⟩ := h.inputsAdmissible x ys ks i s k hit
  exact away va low stack

/-- Sufficient arithmetic test for a low byte outside both alias classes. -/
theorem stack_footprint {r : LaunchRecord} {v : VA} (low : v.toNat < 2 ^ 55)
    (vend : r.vvar.toNat + vvarLen ≤ 2 ^ 56)
    (rend : r.rseqArea.toNat + 27 < 2 ^ 56)
    (vsep : v.toNat < r.vvar.toNat ∨ r.vvar.toNat + vvarLen ≤ v.toNat)
    (rsep : v.toNat < r.rseqArea.toNat ∨ r.rseqArea.toNat + 27 < v.toNat) :
    SignerFootprint r v := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← BitVec.testBit_toNat]
    exact Nat.testBit_lt_two_pow low
  · rintro ⟨w, eq, i, hi, rfl⟩
    simp [BitVec.toNat_add, BitVec.toNat_ofNat] at eq
    omega
  · rintro ⟨w, eq, b, hb, i, hi, rfl⟩
    simp only [linuxRseq, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;>
      simp [BitVec.toNat_add, BitVec.toNat_ofNat] at hi eq <;> omega

end CertiFFI.Programs.Signer.Runtime.T3
