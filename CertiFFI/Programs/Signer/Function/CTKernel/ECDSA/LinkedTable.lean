/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Table
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.NextPre

/-! SHA constants are read at the address computed by the linked ADRP
and ADD. The pointer depends only on the image base. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
open CertiFFI.Card Walk.OpStep Walk.CalleeFrame Walk.Region
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open SHA
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

abbrev tablePtr := Compression.tableAddress
abbrev constants := Compression.constants

def table (base : BitVec 64) : Inner.Table := ⟨base,tablePtr base,constants⟩

structure TableAt (c : Inner.Call) (base : BitVec 64) : Prop where
  read : ∀ i, i < 64 → ReadOK c.s₀ c.init.V
    (tablePtr base + BitVec.ofNat 64 (4 * i)) 4 (constants i)
  sep : ∀ i, i < 256 → c.outside (tablePtr base + BitVec.ofNat 64 i)

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
end
