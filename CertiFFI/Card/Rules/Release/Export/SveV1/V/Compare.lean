/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.SveV1.V.Flags
public import IsaWitness.ModelIface.Decode.Export.SveV1.V.Compare
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.S.Outcome
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.S.St1bBi
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.S.St1bBr
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Value
public import IsaWitness.Release.Export.SveV1.V.Controls
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Trace
import IsaWitness.ModelIface.Core.Export.ModelFacts

public section
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.SimdLength
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

private theorem compareFlags
    {u z : State} {pd : Fin 16} {rn : BitVec 5} {r : Regs}
    (gpr : u.regs.gpr = r.gpr)
    (h : Finish.CompareWrite pd (lengthAt r).toNat 8 64 rn 2 u z) :
    let ps := (IntKit.setNZCV (stageFlags rn r) r).PSTATE
    (z.regs.PSTATE.N, z.regs.PSTATE.Z, z.regs.PSTATE.C, z.regs.PSTATE.V) =
      (ps.N, ps.Z, ps.C, ps.V) := by
  dsimp only [Finish.CompareWrite] at h
  have width : Sail.Int.toNatChecked (Int.ediv (lengthAt r).toNat 8) =
      (lengthAt r).toNat / 8 := storeCheckedDiv _ 8
  rw [width, storeCheckedDiv _ 8] at h
  obtain ⟨init, _, zero, _, hr⟩ := h
  have eq (idx : BitVec 5) : Whilelo.operand 64 idx u.regs = Whilelo.operand 64 idx r := by
    unfold Whilelo.operand
    rw [gpr]
  have one : Sail.Int.toNatChecked (Int.ediv (8 : Nat) 8) = 1 := rfl
  rw [one] at hr
  rw [eq, eq, Whilelo.compareSeed _ _ init] at hr
  rw [hr]
  rfl

theorem whileloSiteFlags {real : Type} [SailReal real] {s f x t : State}
    {c : Translate.Cfg} {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}
    (rn : BitVec 5) (pd : BitVec 4)
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s f x drawn (Whilelo.encode ⟨0, 2, 1, rn, pd⟩))
    (ok : (__DecodeExecute (real := real) .__A64
      (Whilelo.encode ⟨0, 2, 1, rn, pd⟩) : SailM Unit) x = .ok () t) :
    let ps := (IntKit.setNZCV (stageFlags rn s.regs) s.regs).PSTATE
    (t.regs.PSTATE.N, t.regs.PSTATE.Z, t.regs.PSTATE.C, t.regs.PSTATE.V) =
      (ps.N, ps.Z, ps.C, ps.V) := by
  haveI := stepSupplier
  obtain ⟨mt, enc⟩ := reachedMatch H matched reach
  obtain ⟨u, fr, finish⟩ := whileloSuccess (real := real) ⟨0, 2, 1, rn, pd⟩ x t
    ((reachedReady H reach).1 _) (reachedPhase H reach).1 enc mt ok
  obtain ⟨_, value⟩ := Finish.whileloValue _ _ _ _ _ _ _ _ finish
  obtain ⟨_, _, gpr, _, _, _, _, len, _⟩ := fetchView H reach
  rw [len] at value
  exact compareFlags (r := s.regs) (u := u) (rn := rn)
    ((congrArg (·.gpr) fr.1).trans gpr) value

end CertiFFI.Card.Rules.Std.SveV1
