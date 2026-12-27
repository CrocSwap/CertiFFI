/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunSimdSteps

/-! Loads and stores of one or two vector registers as one case of `Listing.Op`. An entry here gives a form and its encoding,
nothing more. A program step needs its own theorem. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Listing
open IsaWitness.Std IsaWitness.Forms.Impl.Forms
set_option autoImplicit false

set_option genSizeOf false in
inductive VecOp where
  | ldrU : SimdFpUnsigned.Ldr.Fields → VecOp
  | strU : SimdFpUnsigned.Str.Fields → VecOp
  | ldur : SimdFpImmediate.Ldur.Fields → VecOp
  | stur : SimdFpImmediate.Stur.Fields → VecOp
  | ldrPre : SimdFpImmediate.LdrPre.Fields → VecOp
  | strPre : SimdFpImmediate.StrPre.Fields → VecOp
  | ldrReg : SimdFpRegister.Ldr.Fields → VecOp
  | ldpPre : SimdFpPair.LdpPre.Fields → VecOp
  | stpPre : SimdFpPair.StpPre.Fields → VecOp
  | stpPost : SimdFpPair.StpPost.Fields → VecOp

def VecOp.form : VecOp → Form
  | .ldrU _ => SimdFpUnsigned.Ldr.form
  | .strU _ => SimdFpUnsigned.Str.form
  | .ldur _ => SimdFpImmediate.Ldur.form
  | .stur _ => SimdFpImmediate.Stur.form
  | .ldrPre _ => SimdFpImmediate.LdrPre.form
  | .strPre _ => SimdFpImmediate.StrPre.form
  | .ldrReg _ => SimdFpRegister.Ldr.form
  | .ldpPre _ => SimdFpPair.LdpPre.form
  | .stpPre _ => SimdFpPair.StpPre.form
  | .stpPost _ => SimdFpPair.StpPost.form

def VecOp.encode : VecOp → BitVec 32
  | .ldrU x => SimdFpUnsigned.Ldr.data.encode x
  | .strU x => SimdFpUnsigned.Str.data.encode x
  | .ldur x => SimdFpImmediate.Ldur.data.encode x
  | .stur x => SimdFpImmediate.Stur.data.encode x
  | .ldrPre x => SimdFpImmediate.LdrPre.data.encode x
  | .strPre x => SimdFpImmediate.StrPre.data.encode x
  | .ldrReg x => SimdFpRegister.Ldr.data.encode x
  | .ldpPre x => SimdFpPair.LdpPre.data.encode x
  | .stpPre x => SimdFpPair.StpPre.data.encode x
  | .stpPost x => SimdFpPair.StpPost.data.encode x

end CertiFFI.Card.Walk.Listing
end
