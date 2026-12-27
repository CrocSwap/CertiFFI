/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitStoreExact
public import CertiFFI.Card.Rules.Release.Export.KitLoadU

/-! Exact occurrence counters and state at an unsigned-offset scalar load. -/
open IsaWitness.Release.Export.SvebM1b (run_peek run_setRegs run_test)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.KitLoadExact
open IsaWitness.Std.TwoRun IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Forms.Impl IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.KitStoreExact
open CertiFFI.Card.Rules.Release.Export.KitTwoRunStep
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

open CertiFFI.Card.Rules.Release.Export.KitLoad
theorem loadU_run (dsz regsz : Nat) (sg : Bool) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hRn : Rn.toNat ≠ 31) (s : State)
    (Dc : AccessDescriptor) (hd : drawn s Dc)
    (v : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8)) (t1 : State)
    (hc : (Call.mem (Mem.Call.read (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn s.regs +
          off) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true Dc s.regs))).run (before s) =
          .ok v t1) :
    (IsaWitness.Forms.Impl.LdstKit.loadUProg dsz regsz sg Rn Rt off).run s =
      .ok () { t1 with regs := loadRegs Rt (IsaWitness.Forms.Impl.LdstKit.loadVal dsz
        regsz sg (Sail.BitVec.castWidth v)) t1.regs } := by
  unfold drawn at hd
  dsimp only at hd
  have ht : (Rn.toNat != 31) = true := by simpa using hRn
  unfold IsaWitness.Forms.Impl.LdstKit.loadUProg
  rw [KitStpExact.bump, KitStpExact.bump, ht]
  unfold IsaWitness.Forms.Impl.Mem.accGPRProg
  rw [hd, KitStpExact.skip, run_peek]
  unfold IsaWitness.Forms.Impl.LdstKit.baseProg
  rw [ite_eq_right_of_eq_false _ _ (eq_false hRn), run_peek]
  rw [run_call _ _ _ v t1 (by rw [KitTwoRunStep.skipState_regs]; exact hc)]
  unfold IsaWitness.Forms.Impl.LdstKit.setX IsaWitness.Forms.Impl.LdstKit.speTail
  rw [run_setRegs, run_test]
  split
  · rename_i hs
    rw [run_setRegs]
    simp only [loadRegs] at hs ⊢
    simp only [hs, ↓reduceIte]
    rfl
  · rename_i hs
    simp only [loadRegs] at hs ⊢
    simp only [Bool.not_eq_true] at hs
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    rfl

end CertiFFI.Card.Rules.Release.Export.KitLoadExact
end
