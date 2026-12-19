/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Reg
public import CertiFFI.Card.Rules.Release.Export.KitL1Frame

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open Sail ArmFull ArmFull.Functions OSWitness.Machine IsaWitness.Forms.Impl
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local instance] D2049.RatCarrier.ratReal D2049.RatCarrier.ratLaws

open Forms.AddSubExtend KitL1

theorem addExtend {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Add.Fields)
    (cf : classifyForm w = some Add.form) (enc : Add.data.encode x = w)
    (good : bad (Add.operands x) = false) (hn : x.Rn.toNat < 31) (hd : x.Rd.toNat < 31) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat (result false (Add.operands x) (onGpr (gprVec (projRegs s)))).1
        (userNZCV (projRegs s)) := by
  let o := Add.operands x
  have same (m : Regs) : result false o m = result false o (onGpr m.gpr) := by
    have hn' : o.Rn.toNat < 31 := hn
    simp only [result, IsaWitness.Forms.Impl.Forms.AddSubImm.op32, IsaWitness.Forms.Impl.Forms.AddSubImm.op64, hn']
    rfl
  have hw (m : Regs) := writeDst_hW false x.Rd (result false o m).1 m
  refine regForm r g _ Add.data rfl cf _ _ sites (writeResult false false o) (footprint false o) x enc
    (btiCases_shape (execSpec false false Add.operands) _ _ x _ _ _ ?_ Rat)
    (fun m => ⟨(hw m).1, (hw m).2.1, congrArg (·.EL) (hw m).2.2⟩) x.Rd.toNat
    (fun u => (result false o (onGpr (gprVec u))).1)
    (hWg_of_gpr _ _ (fun g => (result false o (onGpr g)).1) ?_)
    userNZCV (hWf_keep _ (fun m => (hw m).2.2))
    (fun m => writeDst_kept false x.Rd _ m (.inl hd)) (fun m => extraKept_writeDst false x.Rd _ m)
  · change execProg false false (Add.operands x) = _
    unfold execProg
    rw [good]
    rfl
  · intro m
    exact (writeDst_gpr false x.Rd (result false o m).1 m).trans
      (congrArg (fun v => m.gpr.setIfInBounds x.Rd.toNat v.1) (same m))
end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
