import CertiFFI.Generic.Card.LessThanBit.EnvQuiet
import OSWitness.Linux.LaunchWitness

/-! Synthetic D2476 layout check at the D-RSEQ addresses. The launch
witness supplies a base record only. No launch or execution is claimed. -/
namespace LowSample
open OSWitness.Machine OSWitness.Contract OSWitness.Linux CertiFFI.Generic.Card.LessThanBit

noncomputable def base : LinuxK :=
  (B5Witness.linuxLaunch_init_admits.choose_spec).choose

noncomputable def sample (k : LinuxK) : LinuxK :=
 { k with
   threads := [1]
   regions := fun w => if 0xfffff7ffa000 ≤ w.toNat ∧ w.toNat < 0xfffff7ffe000 then
     some ⟨⟨true,false,false⟩, .vvar⟩ else none
   rseqReg := fun t => if t = 1 then some (0xaaaaaaaab720#64, 32, 0xd428bc00#32) else none
   syncSet := fun _ => False
   owner := fun _ => some 1 }

theorem vv (k : LinuxK) (w : VA) : VvarByte (sample k) w ↔
    0xfffff7ffa000 ≤ w.toNat ∧ w.toNat < 0xfffff7ffe000 := by
  unfold VvarByte
  by_cases h : 0xfffff7ffa000 ≤ w.toNat ∧ w.toNat < 0xfffff7ffe000 <;> simp [sample,h]

theorem positive : VvarByte (sample base) 0xfffff7ffa000#64 ∧
    (sample base).rseqReg 1 = some (0xaaaaaaaab720#64,32,0xd428bc00#32) ∧
    RseqCsIsolated 1 (sample base) := by
  refine ⟨(vv _ _).mpr (by decide), rfl, rseqCsIsolated_of_low ?_ ?_ ?_⟩
  · intro w hw
    have := (vv base w).mp hw
    omega
  · intro a ha i hi
    simp [sample] at ha
    subst a
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro a ha i hi
    simp [sample] at ha
    subst a
    refine ⟨?_, fun h => h, fun _ hn h => hn (Option.some.inj h).symm⟩
    rw [vv]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

#print axioms positive

end LowSample
