/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Release.Export.KitLdpPostDefs
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.OpenIgp
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Step.Export.InstructionData.Shims

@[expose] public noncomputable section
open IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.KitLdpPost

namespace CertiFFI.Card.Rules.Release.Export.KitStore
open IsaWitness.Std

open IsaWitness.Forms.Impl

set_option autoImplicit false
variable {F : Type}

/-- `KitStore.storeCall` for ANY base: address `baseVal Rn r + off` (`SP_EL0` for `Rn = 31`),
tag-check flag `Rn ≠ 31` as the model's `storeUProg`. -/
def storeCallB (dsz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64) (Dc : AccessDescriptor)
    (r : Regs) : Call Unit :=
  Call.mem (Mem.Call.write (IsaWitness.Release.Export.KitLdpPost.baseVal Rn r + off)
    (IsaWitness.Forms.Impl.LdstKit.dbytes dsz)
    (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false (Rn.toNat != 31) Dc r)
    (Sail.BitVec.castWidth (IsaWitness.Forms.Impl.LdstKit.storeData dsz Rt r)))

/-- The store's address at registers `r`, any base. -/
abbrev storeVAB (Rn : BitVec 5) (off : BitVec 64) (r : Regs) : BitVec 64 :=
  IsaWitness.Release.Export.KitLdpPost.baseVal Rn r + off

section Mem
end Mem
end CertiFFI.Card.Rules.Release.Export.KitStore
end
