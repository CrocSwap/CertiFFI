/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.KitStpW
public import IsaWitness.Release.Export.KitStpHalf
public import IsaWitness.Release.Export.KitStpWDefs
public import CertiFFI.Card.Rules.Release.Export.KitStpGpr
import IsaWitness.Release.Export.UserSveReached

/-!
# `Release.Export.KitStpW`: the 32-bit store pair, signed offset (Cards2 gap 3, Doug D2034)

`stp Wt, Wt2, [Xn|SP, #imm]` (`StpOffset`, `sf = 0`): `KitStp`'s `stpOff_*` chain at data size
32 (one paired 8-byte write of `stpDataW` at `base + imm`, `SP_EL0` for `Rn = 31`; no
writeback, so no overlap side condition beyond `ovST = false`, which the form carries). Reuses
`KitStp.stpRegs` (SPE tail), `stpRegs_frame` / `stpRegs_gpr` and `KitStore.writePCall_post`
(generic in the size `n`). Card use: the example’s `stp w8, w9, [x0]` (Plan 2).
-/

open IsaWitness.Release.Export.KitStp (stpLEW)
open IsaWitness.Release.Export.KitLdpPost (baseVal run_baseProg)
open IsaWitness.Release.Export.SvebM1b (run_bump run_choose run_peek run_setRegs run_skip run_test)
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

section
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

end

theorem stpLEW_lo (d1 d2 : BitVec 32) : (stpLEW d1 d2).extractLsb' 0 32 = d1 := by
  show (d2 ++ d1).extractLsb' 0 32 = d1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  split <;> first | omega | rfl | (congr 1; omega)

theorem stpLEW_hi (d1 d2 : BitVec 32) : (stpLEW d1 d2).extractLsb' 32 32 = d2 := by
  show (d2 ++ d1).extractLsb' 32 32 = d2
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  split <;> first | omega | rfl | (congr 1; omega)

section
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

end

section
variable [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

end

section
variable [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

end

end CertiFFI.Card.Rules.Release.Export.KitStp
