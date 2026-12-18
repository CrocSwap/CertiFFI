/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Forms.Export.Inventory

@[expose] public noncomputable section
open IsaWitness.ModelIface.Model

namespace CertiFFI.Card.Rules.Release.Export.KitStore
open IsaWitness.Std

open IsaWitness.Forms.Impl
set_option autoImplicit false
variable {F : Type}

/-- The registers after the SPE tail, from the post-write registers `r`. -/
def storeRegs (r : Regs) : Regs :=
  if Register.SPESampleInFlight.get r then IsaWitness.Forms.Impl.LdstKit.speGPR r else r

/-- The store's write call at registers `r` (base `X[Rn]`, access descriptor from `Dc`). -/
def storeCall (dsz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64) (Dc : AccessDescriptor)
    (r : Regs) : Call Unit :=
  Call.mem (Mem.Call.write (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn r + off)
    (IsaWitness.Forms.Impl.LdstKit.dbytes dsz)
    (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false true Dc r)
    (Sail.BitVec.castWidth (IsaWitness.Forms.Impl.LdstKit.storeData dsz Rt r)))

end CertiFFI.Card.Rules.Release.Export.KitStore
end
