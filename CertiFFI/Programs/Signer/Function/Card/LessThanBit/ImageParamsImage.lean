/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.UserView.Interface.Abi
public import OSWitness.Contract.Spec

open IsaWitness.Std.UserView.Abi (Image)
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Card.Rules.Std.UserView.Abi
set_option autoImplicit false

/-- The program interface (c) of the generic card (note §3): the image and the card's offsets,
relative to the image's load base `lb`. Data only in phase 1. -/
structure CardImage where
  img : Image
  /-- The card's entry offset (`base = lb + cardOff`). -/
  cardOff : Nat
  /-- The `Sealed` marker offset (the return address of the post-seal `sign` call). -/
  sealOff : Nat
  /-- The v1_seal RETURN offset: the seal position marker (`sealRet = lb + sealRetOff`). -/
  sealRetOff : Nat
  /-- The card footprint, as a function of the load base. -/
  F : BitVec 64 → OSWitness.Machine.VA → Prop

namespace CardImage
/-- The card's entry address at load base `lb`. -/
def base (I : CardImage) (lb : BitVec 64) : BitVec 64 := lb + BitVec.ofNat 64 I.cardOff
/-- The seal position marker PC at load base `lb`. -/
def sealRet (I : CardImage) (lb : BitVec 64) : OSWitness.Machine.VA := lb + BitVec.ofNat 64 I.sealRetOff
end CardImage

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
