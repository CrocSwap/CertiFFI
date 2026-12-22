/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0LeafSchedule
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsHighCert
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsCanonicalCert

/-! Public instruction pointers at every boundary of a leaf or nested call schedule. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Leak IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.RegionRelLoop
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CertiFFI.Card.Walk.OpStep CT0KernelEnv
set_option autoImplicit false
set_option maxRecDepth 40000

open CtScIsZeroBlocks in
theorem CT0ScIsZero.publicPC (hidden : Nat → Bool) {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} {retW : BitVec 32}
    (code : CodeAt E base) (back : E.code retPC retW)
    (sec : Nat → Prop) (r0 : Regs) :
    PublicPC (CT0ScIsZero.scIsZeroCert hidden E good det code back sec r0).lock := by
  unfold CT0ScIsZero.scIsZeroCert CT0ScIsZero.certOfAuthority CT0ScIsZero.leafCert
    CT0Step.CT0FnCert.straightLeaf
  apply PublicPC.chain
  · exact fun _ _ => kernelPub_pc _
  · exact fun _ _ => rfl

open CtScIsCanonicalBlocks in
theorem CT0ScIsCanonical.publicPC {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} {retW : BitVec 32}
    (code : CodeAt E base) (back : E.code retPC retW)
    (sec : Nat → Prop) (r0 : Regs) :
    PublicPC (CT0ScIsCanonical.canonicalCert E good det code back sec r0).lock := by
  unfold CT0ScIsCanonical.canonicalCert CT0ScIsCanonical.certOfAuthority CT0ScIsZero.leafCert
    CT0Step.CT0FnCert.straightLeaf
  apply PublicPC.chain
  · exact fun _ _ => kernelPub_pc _
  · exact fun _ _ => rfl

open CtScIsHighBlocks in
theorem CT0ScIsHigh.publicPC {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} {retW : BitVec 32}
    (code : CodeAt E base) (back : E.code retPC retW)
    (sec : Nat → Prop) (r0 : Regs) :
    PublicPC (CT0ScIsHigh.highCert E good det code back sec r0).lock := by
  unfold CT0ScIsHigh.highCert CT0ScIsHigh.certOfAuthority CT0ScIsZero.leafCert
    CT0Step.CT0FnCert.straightLeaf
  apply PublicPC.chain
  · exact fun _ _ => kernelPub_pc _
  · exact fun _ _ => rfl

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
