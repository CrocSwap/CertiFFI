/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Reg
public import CertiFFI.Card.Rules.Release.Export.KitL1Frame

open IsaWitness.Release.Export.KitL1 (extraKept_writeDst gprVec hWf_keep hWg_of_gpr onGpr userNZCV writeDst_gpr writeDst_hW writeDst_kept)
open IsaWitness.Release.Export.SvebM1b (btiCases_shape)
open IsaWitness.Release.Export.Walk (Ready)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open Sail ArmFull ArmFull.Functions OSWitness.Machine IsaWitness.Forms.Impl
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

open Forms.AddSubExtend KitL1

open IsaWitness.Forms.Impl.Forms.AddSubImm (op64 op32 opnd2 cin)
open IsaWitness.Forms.Impl.Forms.AddSubShift (rd64 rd32)

def extendedAdd (x : Operands) (r : Regs) : BitVec 64 × BitVec 4 :=
  if x.wide then
    AddWithCarry (op64 x.Rn r) (opnd2 false (IsaWitness.Forms.Impl.Forms.AddSubExtend.regValue (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind x.option) x.shift.toNat (rd64 x.Rm r)))
      (cin false)
  else
    let rr := AddWithCarry (op32 x.Rn r)
      (opnd2 false (IsaWitness.Forms.Impl.Forms.AddSubExtend.regValue (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind x.option) x.shift.toNat (rd32 x.Rm r))) (cin false)
    (Sail.BitVec.zeroExtend rr.1 64, rr.2)

theorem addExtend {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Add.Fields)
    (cf : classifyForm w = some Add.form) (enc : Add.data.encode x = w)
    (good : bad (Add.operands x) = false) (hn : x.Rn.toNat < 31) (hd : x.Rd.toNat < 31) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat (extendedAdd (Add.operands x) (onGpr (gprVec (projRegs s)))).1
        (userNZCV (projRegs s)) := by
  let o := Add.operands x
  have same (m : Regs) : extendedAdd o m = extendedAdd o (onGpr m.gpr) := by
    have hn' : o.Rn.toNat < 31 := hn
    simp only [extendedAdd, IsaWitness.Forms.Impl.Forms.AddSubImm.op32, IsaWitness.Forms.Impl.Forms.AddSubImm.op64, hn']
    rfl
  have hw (m : Regs) := writeDst_hW false x.Rd (extendedAdd o m).1 m
  refine regForm r g _ Add.data rfl cf _ _ sites (writeResult false false o) (footprint false o) x enc
    (btiCases_shape (execSpec false false Add.operands) _ _ x _ _ _ ?_ Rat)
    (fun m => ⟨(hw m).1, (hw m).2.1, congrArg (·.EL) (hw m).2.2⟩) x.Rd.toNat
    (fun u => (extendedAdd o (onGpr (gprVec u))).1)
    (hWg_of_gpr _ _ (fun g => (extendedAdd o (onGpr g)).1) ?_)
    userNZCV (hWf_keep _ (fun m => (hw m).2.2))
    (fun m => writeDst_kept false x.Rd (extendedAdd o m).1 m (.inl hd)) (fun m => extraKept_writeDst false x.Rd (extendedAdd o m).1 m)
  · change execProg false false (Add.operands x) = _
    unfold execProg
    rw [good]
    rfl
  · intro m
    exact (writeDst_gpr false x.Rd (extendedAdd o m).1 m).trans
      (congrArg (fun v => m.gpr.setIfInBounds x.Rd.toNat v.1) (same m))
end CertiFFI.Card.Walk
end
