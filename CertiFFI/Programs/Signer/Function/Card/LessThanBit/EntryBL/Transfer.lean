/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.BlWord
public import CertiFFI.Card.Bridge.Release.EntryPhases
public import CertiFFI.Card.Rules.Release.Export.SvebInvSub

/-! The direct predecessor case only. The static scan identifies the actual
instruction once the source fetch and direct displacement have been justified.
Neither a word census nor an absence of stored pointers bounds the values of
registers at reachable indirect branches. In particular, no conclusion here
excludes an indirect jump, a return, or a Linux resume to the entry. -/
open IsaWitness.Release.Export.S3Rebuild (Start)
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Std.Cycle
open S3Rebuild S3RebuildCfg
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Forms.Impl.Forms.Branch
open CertiFFI.Abi.A64Refs
open IsaWitness.Release.Export.BtypeNextCycle
set_option autoImplicit false

/-- Use the previous successful instruction or just its final userEnd action. A step of
another thread or an intervening environment action must preserve the
pending field from that end up to the call. -/
theorem pending_of_end {u v : State}
    (h : (ArmFull.Functions.__InstructionExecute (real := Rat) () : SailM Unit) u = .ok () v ∨
      userEnd u = .ok () v) :
    Register.BTypeNext.get v.regs = 0#2 := by
  rcases h with exec | finish
  · exact instructionExecute_ok_btypeNext exec
  · exact userEnd_ok_btypeNext finish

/-- At any of the eleven direct caller sites the previous successful end
clears the pending field, then the BL end copies it to the live field and
clears the pending field again. The model target is given at the actual
relocated source PC. No branch-type value is assumed at the successor. -/
theorem after_direct {pc : Nat} {lb : BitVec 64} {inv : InventoryWitnesses}
    {u v p t sF : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (src : inText pc) (hit : direct Facts.lessThanBitOff pc (segWord pc) = true)
    (atPC : p.regs._PC = lb + BitVec.ofNat 64 pc)
    (prev : (ArmFull.Functions.__InstructionExecute (real := Rat) () : SailM Unit) u = .ok () v ∨
      userEnd u = .ok () v)
    (preserved : Register.BTypeNext.get p.regs = Register.BTypeNext.get v.regs)
    (start : Start Rat inv p c acc (BitVec.ofNat 32 (segWord pc)) sF)
    (fetched : fetchWord? (seeReset p) (seeReset p).regs._PC = some (BitVec.ofNat 32 (segWord pc)))
    (aligned : p.regs._PC.toNat % 4 = 0)
    (cycle : OSWitness.Machine.SailCycleV42 Rat p t) (el : t.regs.PSTATE.EL = 0#2) :
    classifyForm (BitVec.ofNat 32 (segWord pc)) = some BL.form ∧
    BL.target (imm (pc, segWord pc)) p.regs = lb + BitVec.ofNat 64 Facts.lessThanBitOff ∧
    t.regs.PSTATE.BTYPE = 0#2 ∧ Register.BTypeNext.get t.regs = 0#2 := by
  obtain ⟨_, form, nr, ordinary, avoid, dest⟩ := call_word (direct_iff.mp ⟨src,hit⟩)
  have transition := EntryTransfer.branch_after_fetched start fetched aligned nr
    (IsaWitness.Release.Export.SvebInvSub.formAvoidsOkPL_sub start.H.invCanon avoid) ordinary cycle el
  exact ⟨form, dest lb _ atPC, transition.1.trans (preserved.trans (pending_of_end prev)), transition.2⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL
