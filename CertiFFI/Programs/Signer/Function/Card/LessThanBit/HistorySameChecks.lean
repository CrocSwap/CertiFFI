/- SPDX-License-Identifier: Apache-2.0 -/
module
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistorySame
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Witness

namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
open OSWitness.Contract OSWitness.Standard OSWitness.Machine OSWitness.Deploy OSWitness.Linux
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness (stS)
open IsaWitness.Std (State)
set_option autoImplicit false

/-- The memory transfer does not require state equality. Vary the
occurrence counter and rebuild the complete pre-action entry. -/
private theorem moved {vvar vdso : VA} {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    (D : DeploymentConstraints (linuxOS vvar vdso fa)) (tid : Nat)
    (s : State) (entry : CardEntryS 0x80#64 0#64 0#64 s)
    (res : ResidentX 0x80#64 0#64 0#64 s) :
    ∃ p : State, p.choiceOcc.getD 769 0 ≠ s.choiceOcc.getD 769 0 ∧
      EnvChain (linuxOS vvar vdso fa) D tid (kW tid) s (kW tid) p ∧
      p.mem = s.mem ∧ CardEntryS 0x80#64 0#64 0#64 p ∧ ResidentX 0x80#64 0#64 0#64 p := by
  let n := s.choiceOcc.getD 769 0
  let p := {s with choiceOcc := s.choiceOcc.insert 769 (n+1)}
  have chain : EnvChain (linuxOS vvar vdso fa) D tid (kW tid) s (kW tid) p :=
    .done ⟨rfl, rfl⟩
  obtain ⟨ram, rdd, leaf, resident⟩ := segment_memory_of_eq entry res chain rfl
  refine ⟨p, ?_, chain, rfl, EntryTransfer.at_segment entry chain ram rdd
    (fun i hi => leaf _ ⟨i, hi, .inl rfl⟩) (fun i hi => leaf _ ⟨i, hi, .inr rfl⟩), resident⟩
  change (s.choiceOcc.insert 769 (n+1)).getD 769 0 ≠ n
  rw [Std.ExtHashMap.getD_insert]
  exact Nat.succ_ne_self n

example {vvar vdso : VA} {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    (D : DeploymentConstraints (linuxOS vvar vdso fa)) (tid : Nat) :
    ∃ p : State, p.choiceOcc.getD 769 0 ≠ stS.choiceOcc.getD 769 0 ∧
      EnvChain (linuxOS vvar vdso fa) D tid (kW tid) stS (kW tid) p ∧
      p.mem = stS.mem ∧ CardEntryS 0x80#64 0#64 0#64 p ∧ ResidentX 0x80#64 0#64 0#64 p :=
  moved D tid stS cardEntryS_stS residentX_stS

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
