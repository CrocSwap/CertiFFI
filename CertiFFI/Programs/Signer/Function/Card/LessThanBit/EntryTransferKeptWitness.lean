/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferKept
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferCT

open IsaWitness.Release.Export.SveV1Closed (hI0)
open IsaWitness.Release.Export.SveV1Closed (I0 missingSysValid)
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Release.Export.SveV1Closed
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (stK)
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
set_option autoImplicit false
set_option maxRecDepth 30000
attribute [local instance] missingSysValid

/-- A zero-length gap works. Swapping the two inputs keeps register values
and residency but violates the kept-content requirement at the first limb. -/
theorem kept_input (vvar vdso : BitVec 64)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction) :
    let O := OSWitness.Linux.linuxOS vvar vdso fa
    let F := InFc 0x80#64 0#64 0x40#64
    ViewKept O F (kW 0) (userSide (stK true)) (kW 0) (userSide (stK true)) ∧
    Ready I0 hI0 (real := Rat) Words.invNoLs64 1 0 0 0 0 0 0 0 0 (seeReset (stK true)) ∧
    (userSide (stK false)).regs = (userSide (stK true)).regs ∧
    ResidentX 0x80#64 0#64 0x40#64 (stK false) ∧
    ¬ ViewKept O F (kW 0) (userSide (stK true)) (kW 0) (userSide (stK false)) := by
  intro O F
  have cover : ∀ va, InFc 0x80#64 0#64 0x40#64 va → F va := fun _ h => h
  have same : ViewKept O F (kW 0) (userSide (stK true)) (kW 0) (userSide (stK true)) :=
    ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩
  refine ⟨same, ready_of_kept (ct_user true) cover same
    (resident_of_entry (ct_user true)) (ct_system true), ?_,
    resident_of_entry (ct_user false), ?_⟩
  · have lift (s t : State) (h : s.regs = t.regs) : (userSide s).regs = (userSide t).regs := by
      simp only [userSide, userRegs, UserView.projRegs, h] <;> rfl
    exact lift _ _ rfl
  intro bad
  have wrong := entry_of_kept (ct_user true) cover bad
    (resident_of_entry (ct_user false)) (ct_system false).run.el0
  have eq : (1#64) = 0#64 :=
    Option.some.inj ((wrong.objA 0 (by decide)).symm.trans ((ct_user false).objA 0 (by decide)))
  exact (by decide : (1#64) ≠ 0#64) eq

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
