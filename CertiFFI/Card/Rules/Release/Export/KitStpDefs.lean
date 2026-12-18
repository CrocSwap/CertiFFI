/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Forms.Export.Inventory

@[expose] public noncomputable section
open IsaWitness.ModelIface.Model

namespace CertiFFI.Card.Rules.Release.Export.KitStp
open IsaWitness.Std

open IsaWitness.Forms.Impl
set_option autoImplicit false

/-- The registers after the writeback (to `a`, when `wb`) and the SPE tail, from the post-write
registers `r`. -/
def stpRegs (Rn : BitVec 5) (wb : Bool) (a : BitVec 64) (r : Regs) : Regs :=
  let r3 := if wb then (if Rn.toNat = 31 then { r with SP_EL0 := a }
    else IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rn a r) else r
  if Register.SPESampleInFlight.get r3 then IsaWitness.Forms.Impl.LdstKit.speGPR r3 else r3

/-- The pair data: `pairFull` of `X[Rt]`, `X[Rt2]` at the endianness `bigEnd r`. -/
def stpData (Rt Rt2 : BitVec 5) (r : Regs) :
    BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8) :=
  Sail.BitVec.castWidth (IsaWitness.Forms.Impl.LdstKit.pairFull 64
    (IsaWitness.Forms.Impl.LdstKit.bigEnd r)
    (IsaWitness.Forms.Impl.LdstKit.storeData 64 Rt r)
    (IsaWitness.Forms.Impl.LdstKit.storeData 64 Rt2 r))

/-- The `StpOffset` program at the fields `x` (64-bit, no overlap): `pairStoreProg` at
`base + imm`. -/
def stpOffProg (x : Forms.LoadStore.StpOffset.Fields) : Prog :=
  IsaWitness.Forms.Impl.LdstKit.pairStoreProg 64 x.Rn x.Rt x.Rt2
    (Forms.LoadStore.StpOffset.offset x) false false false false (Forms.LoadStore.StpOffset.tc x)

/-- The `StpPre` program at the fields `x` (64-bit, no overlap): `pairStoreProg` at
`base + imm`, with writeback. -/
def stpPreProg (x : Forms.LoadStore.StpPre.Fields) : Prog :=
  IsaWitness.Forms.Impl.LdstKit.pairStoreProg 64 x.Rn x.Rt x.Rt2
    (Forms.LoadStore.StpPre.offset x) false true false false (Forms.LoadStore.StpPre.tc x)

end CertiFFI.Card.Rules.Release.Export.KitStp
