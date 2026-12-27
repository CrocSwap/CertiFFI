/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustVSystem
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustVUser

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open OSWitness.Contract CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false

/-- At either EL0 endpoint, isolate exactly the branch and illegal-state obligations
left by the width and debug/transaction facts. The user view reads live IL only at EL0. -/
theorem run_iff {s : State} (el : s.regs.PSTATE.EL = 0#2)
    (width : s.regs.PSTATE.nRW = 0#1) (user : IsaWitness.Release.Export.CycleKeepsUserOk.userP (seeReset s)) :
    IsaWitness.Release.Export.S3RebuildStart.EntryRun (seeReset s) ↔
      BttNotReset s.regs ∧ (userSide s).regs.il = 0#1 := by
  have live : (userSide s).regs.il = s.regs.PSTATE.IL := by
    simp [userSide, OSWitness.Machine.userRegs, el]
  rw [live]
  exact ⟨fun h => ⟨h.hnoReset, h.hnoIllegal⟩,
    fun h => ⟨el, width, by change (-1 : Int) < 0; decide, user.2, h.1, h.2⟩⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
