/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Forms.Export.InstructionData.LoadStore.Data3

@[expose] public noncomputable section
open IsaWitness.ModelIface.Model
namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std IsaWitness.Forms.Impl
set_option autoImplicit false

/-- The registers after the pair writes and the SPE tail, from the post-read registers `r`. -/
def pairRegs (Rt Rt2 : BitVec 5) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)) (r :
    Regs) : Regs :=
  let h := IsaWitness.Forms.Impl.LdstKit.halves 64 (IsaWitness.Forms.Impl.LdstKit.bigEnd r)
      (BitVec.castWidth v)
  let r2 := IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rt2
      (IsaWitness.Forms.Impl.LdstKit.pval false h.2)
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rt (IsaWitness.Forms.Impl.LdstKit.pval false
        h.1) r)
  if Register.SPESampleInFlight.get r2 then IsaWitness.Forms.Impl.LdstKit.speGPR r2 else r2

/-- The `LdpOffset` program at the fields `x`: `pairLoadProg` for 64-bit, no write-back. -/
def ldpProg (x : Forms.LoadStore.LdpOffset.Fields) : Prog :=
  IsaWitness.Forms.Impl.LdstKit.pairLoadProg 64 false x.Rn x.Rt x.Rt2
      (Forms.LoadStore.LdpOffset.offset x) false false
    false false (Forms.LoadStore.LdpOffset.tc x)

end CertiFFI.Card.Rules.Release.Export.SvebM1b
