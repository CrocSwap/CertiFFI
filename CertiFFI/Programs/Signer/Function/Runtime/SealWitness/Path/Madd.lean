/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Reg
public import CertiFFI.Card.Rules.Release.Export.KitL1Frame
public import CertiFFI.Card.Rules.Release.Export.SvebCardKit
open IsaWitness.Release.Export.KitL1 (extraKept_writeX64S gprVec hWf_keep hWg_of_gpr onGpr userNZCV writeX64_gprA writeX64_kept)
open IsaWitness.Release.Export.SvebM1b (btiCases_shape writeX64_hW)
open IsaWitness.Release.Export.Walk (Ready)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open Sail ArmFull ArmFull.Functions OSWitness.Machine IsaWitness.Forms.Impl
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

open Forms.Multiply KitL1

open IsaWitness.Forms.Impl.Forms.AddSubShift (rd64 rd32 writeX64)

def maddValue (x : Madd.Fields) (r : Regs) : BitVec 64 :=
  if x.sf == 1#1 then
    integer_subrange ((↑(rd64 x.Ra r).toNat : Int) +
      (↑(rd64 x.Rn r).toNat : Int) * (↑(rd64 x.Rm r).toNat : Int)) 63 0
  else
    Sail.BitVec.zeroExtend (integer_subrange ((↑(rd32 x.Ra r).toNat : Int) +
      (↑(rd32 x.Rn r).toNat : Int) * (↑(rd32 x.Rm r).toNat : Int)) 31 0) 64

theorem madd {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Madd.Fields)
    (cf : classifyForm w = some Madd.form) (enc : Madd.data.encode x = w) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat (maddValue x (onGpr (gprVec (projRegs s))))
        (userNZCV (projRegs s)) := by
  have hw : writeResult (Madd.op x) (Madd.operands x) =
      fun m => writeX64 x.Rd (maddValue x m) m := by
    have width : x.sf = 0#1 ∨ x.sf = 1#1 :=
      (show ∀ a : BitVec 1, a = 0#1 ∨ a = 1#1 by decide +kernel) x.sf
    obtain ⟨sf,rm,ra,rn,rd⟩ := x
    simp only at width
    rcases width with h | h <;> subst sf <;> rfl
  refine regForm r g _ Madd.data rfl cf _ _ (drawSites (Madd.op x))
    (fun m => writeX64 x.Rd (maddValue x m) m) (footprint (Madd.operands x)) x enc
    (by rw [← hw]; exact (btiCases_shape (execSpec Madd.op Madd.operands) _ _ x _ _ _ rfl Rat))
    (fun r => writeX64_hW x.Rd (maddValue x r) r) x.Rd.toNat
    (fun u => maddValue x (onGpr (gprVec u)))
    (hWg_of_gpr _ _ (fun g => maddValue x (onGpr g))
      (fun m => writeX64_gprA x.Rd (maddValue x m) m))
    userNZCV (hWf_keep _ (fun r => (writeX64_kept x.Rd (maddValue x r) r).1))
    (fun r => (writeX64_kept x.Rd (maddValue x r) r).2) (fun r => extraKept_writeX64S x.Rd (maddValue x r) r)
end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
