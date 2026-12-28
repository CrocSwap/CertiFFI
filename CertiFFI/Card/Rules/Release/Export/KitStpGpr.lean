/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.KitStpGpr
public import IsaWitness.Release.Export.KitStpGprDefs
public import IsaWitness.Release.Export.KitStpMem
public import IsaWitness.Release.Export.KitLdpPostGpr
public import IsaWitness.Release.Export.KitStoreUGpr
import IsaWitness.Release.Export.UserSveReached

/-!
# `Release.Export.KitStpGpr`: the store pair at the GPR file and SP (Doug D1999; kit L3)

`KitStp.stpOff_instr` / `stpPre_instr` at card level, as `KitLdpPost.ldpPost_gpr`: at EL0,
little-endian, with the paired write a planned write in one 16-byte quantity, the PC advances by
4, memory is `KitMem.PlannedWritePost` of the write of `stpLE X[Rt] X[Rt2]` (`Xt` the low 8
bytes, `Xt2` the high 8: `stpLE_lo`, `stpLE_hi`) at `base + imm`, and the GPR file is unchanged
except, for pre-index, the writeback `base + imm` (`SP_EL0` for `Rn = 31`, else `X[Rn]`).
-/

open IsaWitness.Release.Export.KitStp (stpLE)
open IsaWitness.Release.Export.KitLdpPost (baseVal)
@[expose] public noncomputable section
open IsaWitness.Release.Export.KitL1
open IsaWitness.Release.Export.KitLdpPost
open IsaWitness.Release.Export.KitMem
open IsaWitness.Release.Export.KitStore
open IsaWitness.Release.Export.SvebM1b
namespace CertiFFI.Card.Rules.Release.Export.KitStp
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
open IsaWitness.Forms.Impl IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.KitLdpPost
open IsaWitness.Release.Export.KitMem IsaWitness.Release.Export.KitStore
set_option autoImplicit false

theorem stpLE_lo (d1 d2 : BitVec 64) : (stpLE d1 d2).extractLsb' 0 64 = d1 := by
  show (d2 ++ d1).extractLsb' 0 64 = d1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  split <;> first | omega | rfl | (congr 1; omega)

theorem stpLE_hi (d1 d2 : BitVec 64) : (stpLE d1 d2).extractLsb' 64 64 = d2 := by
  show (d2 ++ d1).extractLsb' 64 64 = d2
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  split <;> first | omega | rfl | (congr 1; omega)

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

end CertiFFI.Card.Rules.Release.Export.KitStp
