/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.KitL1Frame
public import IsaWitness.Release.Export.KitL1Cond
public import IsaWitness.Release.Export.SvebUserFrameV1
/-!
# IsaWitness.Release.Export.KitL1Frame

Card kit lane L1 (Doug D1999): the L1 forms' frame facts for `PreservedV1`, over sve-byte's
`SvebUserFrameV1` (`ExtraKept`: FPCR, `PSTATE.DIT`, `PSTATE.SSBS`, TLS; `UserKeptV1`: `UserKept`
and `ExtraKept`).

* `ExtraKept r (Wr r)` for every L1 write, flags or not (`hWx` of `regForm_extraR`):
  `addSubImm_hWx`, `logicalImm_hWx`, `moveWide_hWx`, `addrRel_hWx`, `addSub_hWx`, `logical_hWx`
  (from `extraKept_setNZCV`, `extraKept_ifNZCV`, `extraKept_writeDst`, `extraKept_writeX64S`).
  The flag writers' N/Z/C/V are `regForm_nzcv`'s (`UserKept` keeps the flags, so those forms take
  `ExtraKept` here and the rest from `regForm_nzcv`).
* `UserKeptV1 r (Wr r)` for the flag-free writes to a GPR (`hWu1` of `regForm_userV1R`):
  `moveWide_hWu1`, `addrRel_hWu1`, `addSub_hWu1`, `logical_hWu1`, and `addSubImm_hWu1` /
  `logicalImm_hWu1` when `Rd ≠ 31` (`Rd = 31` without flags writes SP).
* Conditional select: `selPost_extra`, `selPost_userV1`; `btiForm_userV1` (a BTI-split form's
  cycle keeps `UserKeptV1` when `btiForm_core`'s relation does); `condSel_userV1`.
-/
open IsaWitness.Release.Export.SvebM1b (UserKeptV1 extraKept_writeX64 userKept_writeX64)
open IsaWitness.Release.Export.SvebM1b (BtiShape)
open IsaWitness.Release.Export.SvebM1b (reach_regs)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.KitL1
open IsaWitness.ModelIface.Model IsaWitness.Forms.Impl IsaWitness.Std.UserView
open IsaWitness.Release.Export.SvebM1b
set_option autoImplicit false

/-! ## Flag-free writes keep `UserKeptV1` -/

theorem userKeptV1_writeX64S (d : BitVec 5) (v : BitVec 64) (r : Regs) :
    UserKeptV1 r (Forms.AddSubShift.writeX64 d v r) :=
  ⟨userKept_writeX64 d v r, extraKept_writeX64 d v r⟩

theorem moveWide_hWu1 (op : MoveWideOp) (x : Forms.MoveWide.Fields) (r : Regs) :
    UserKeptV1 r (Forms.MoveWide.writeResult op x r) :=
  userKeptV1_writeX64S _ _ _

theorem addrRel_hWu1 (page : Bool) (o : Forms.AddressRelative.Operands) (r : Regs) :
    UserKeptV1 r (Forms.AddSubShift.writeX64 o.Rd (Forms.AddressRelative.value page o r) r) :=
  userKeptV1_writeX64S _ _ _

theorem addSub_hWu1 (op : Bool) (x : Forms.AddSubShift.Fields) (r : Regs) :
    UserKeptV1 r (Forms.AddSubShift.writeResult false op x r) :=
  userKeptV1_writeX64S _ _ _

theorem logical_hWu1 (op : LogicalOp) (inv : Bool) (x : Forms.LogicalShift.Operands)
    (r : Regs) : UserKeptV1 r (Forms.LogicalShift.writeResult op inv false x r) :=
  userKeptV1_writeX64S _ _ _

/-! ## Cycles -/

open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User
open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv IsaWitness.Std.BtiStep

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

end CertiFFI.Card.Rules.Release.Export.KitL1
