/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferFramed
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0EntryWitness
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferResident
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryMemExample
public import CertiFFI.Programs.Signer.Function.Card.ContractRepackProofs

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (stK)
open CertiFFI.Programs.Signer.Function.Deploy
open CertiFFI.Card.Rules.Std.Cycle
set_option autoImplicit false

theorem resident_ct (k : Bool) : ResidentX 0x80#64 0#64 0x40#64 (stK k) :=
  resident_of_entry (ct_user k)

/-- A readable first byte on a UXN page cannot satisfy the ABI entry. -/
theorem denied_entry :
    ∃ s : State, (el0ReadByte? s 0x80#64).isSome ∧ el0FetchPA? s 0x80#64 = none ∧
      ∀ a0 a1 a2 a3 b0 b1 b2 b3 ret lb img,
        ¬ CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 0x80#64 0#64 0#64 ret lb img
          (OSWitness.Contract.userSide s) := by
  obtain ⟨s, rd, denied, bad⟩ := residentX_denied_exec_joint_witness
  exact ⟨s, rd, denied, fun _ _ _ _ _ _ _ _ _ _ _ entry => bad (resident_of_entry entry)⟩

/-- A distinct-operand model takes its first cycle. A mutation of just
the successor pending latch fails the register configuration. -/
theorem framed_input :
    ∃ t bad : State, UserCycle Rat Words.invNoLs64 (stK true) t ∧
      CardEntryS 0x80#64 0#64 0x40#64 t ∧ SysCfgR t ∧ SysCfgM t ∧
      ResidentX 0x80#64 0#64 0x40#64 t ∧
      bad = { t with regs := ArmFull.Register.BTypeNext.set 1#2 t.regs } ∧ ¬ SysCfgR bad := by
  obtain ⟨entry, _, _, _, t, _, _, raw⟩ := CT0EntryWitness.first_cycle_input
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, inv, _⟩ := entry.1
  obtain ⟨_, _, _, start, avoid, step⟩ := frame_of_ready (p := stK true) (t := t)
    (by decide) inv.2 raw.1 raw.2.2.2
  obtain ⟨entry, resident⟩ := after_frame_resident (ct_system true) (resident_ct true) start avoid step
  obtain ⟨reg, mem⟩ := ContractRepack.sysCfg_of_cardEntryS _ _ _ _ entry
  refine ⟨t, _, step, entry, reg, mem, resident, rfl, fun h => ?_⟩
  have bad : (1#2 : BitVec 2) = 0#2 := h.btypeNext
  cases bad

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
