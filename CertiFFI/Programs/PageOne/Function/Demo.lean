import CertiFFI.Programs.PageOne.Function.Gen.Image
open CertiFFI
namespace CertiFFI.Programs.PageOne.Function
open scoped CertiFFI.Card.Entry.CallSafety.Certify
abbrev U := BitVec 64
layout Demo from image using AAPCS64

def plain (x : U) : U := x
certify Demo.plain (x : U @ x1) returns x0 frame 0 keeps abi
  models plain by rfl

end CertiFFI.Programs.PageOne.Function
