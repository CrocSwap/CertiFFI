/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Forms.Export.Inventory

@[expose] public noncomputable section
open IsaWitness.ModelIface.Model

namespace CertiFFI.Card.Rules.Release.Export.KitLdpPost
open IsaWitness.Std

open IsaWitness.Forms.Impl
set_option autoImplicit false

/-- The registers after the pair writes, the base writeback to `a` and the SPE tail, from the
post-read registers `r`. -/
def postRegs (Rt Rt2 Rn : BitVec 5) (a : BitVec 64)
    (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)) (r : Regs) : Regs :=
  let h := IsaWitness.Forms.Impl.LdstKit.halves 64 (IsaWitness.Forms.Impl.LdstKit.bigEnd r)
      (Sail.BitVec.castWidth v)
  let r2 := IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rt2
      (IsaWitness.Forms.Impl.LdstKit.pval false h.2)
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rt (IsaWitness.Forms.Impl.LdstKit.pval false
        h.1) r)
  let r3 := if Rn.toNat = 31 then { r2 with SP_EL0 := a }
    else IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rn a r2
  if Register.SPESampleInFlight.get r3 then IsaWitness.Forms.Impl.LdstKit.speGPR r3 else r3

/-- The `LdpPost` program at the fields `x` (64-bit, no overlap): `pairLoadProg` post-index with
writeback. -/
def ldpPostProg (x : Forms.LoadStore.LdpPost.Fields) : Prog :=
  IsaWitness.Forms.Impl.LdstKit.pairLoadProg 64 false x.Rn x.Rt x.Rt2
    (Forms.LoadStore.LdpPost.offset x) true true false false (Forms.LoadStore.LdpPost.tc x)

end CertiFFI.Card.Rules.Release.Export.KitLdpPost
end
