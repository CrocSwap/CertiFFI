/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Reg
public import CertiFFI.Card.Rules.Release.Export.KitL1Frame
public import CertiFFI.Card.Rules.Release.Export.SvebCardKit
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open Sail ArmFull ArmFull.Functions OSWitness.Machine IsaWitness.Forms.Impl
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local instance] D2049.RatCarrier.ratReal D2049.RatCarrier.ratLaws

open Forms.Multiply KitL1

theorem madd {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Madd.Fields)
    (cf : classifyForm w = some Madd.form) (enc : Madd.data.encode x = w) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat (result (Madd.op x) (Madd.operands x) (onGpr (gprVec (projRegs s))))
        (userNZCV (projRegs s)) :=
  regForm r g _ Madd.data rfl cf _ _ (drawSites (Madd.op x))
    (writeResult (Madd.op x) (Madd.operands x)) (footprint (Madd.operands x)) x enc
    (btiCases_shape (execSpec Madd.op Madd.operands) _ _ x _ _ _ rfl Rat)
    (fun r => writeX64_hW _ _ r) x.Rd.toNat
    (fun u => result (Madd.op x) (Madd.operands x) (onGpr (gprVec u)))
    (hWg_of_gpr _ _ (fun g => result (Madd.op x) (Madd.operands x) (onGpr g))
      (fun r => writeX64_gprA x.Rd (result (Madd.op x) (Madd.operands x) r) r))
    userNZCV (hWf_keep _ (fun r => (writeX64_kept _ _ r).1))
    (fun r => (writeX64_kept _ _ r).2) (fun r => extraKept_writeX64S _ _ r)
end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
