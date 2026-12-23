import CertiFFI.Programs.DemoProbe.Function.Gen.Image
open CertiFFI
namespace CertiFFI.Programs.DemoProbe.Function
open scoped CertiFFI.Card.Entry.CallSafety.Certify
abbrev U := BitVec 64
layout Demo from image using AAPCS64

def bump (x : U) := x + 1
certify Demo.bump (x : U @ x0) returns x0 frame 0 keeps abi
  models bump by rfl

def total (xs : List U) : U := xs.foldl (· + ·) 0
certify Demo.total (xs : roArray U @ x0 length x1) returns x0 frame 0 keeps abi
  loop xs.prefix p => total p
  models total by all_goals simp [total, List.foldl_append]

end CertiFFI.Programs.DemoProbe.Function
