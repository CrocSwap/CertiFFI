import CertiFFI.Programs.CallerDemo.Function.Gen.Image
open CertiFFI
namespace CertiFFI.Programs.CallerDemo.Function
open scoped CertiFFI.Card.Entry.CallSafety.Certify
abbrev U := BitVec 64
layout Demo from image using AAPCS64

def scaleM (x : U) : U := x * 3 + 5
def pickM (x y : U) : U := if x = 0 then y else scaleM x + y

certify Demo.scale (x : U @ x0) returns x0 frame 0 keeps abi
  models scaleM by all_goals (unfold Demo.scale.scalarValue scaleM; bv_omega)
certify Demo.pick (x : U @ x0) (y : U @ x1) returns x0 frame 32 keeps abi
  models pickM by all_goals
    (simp only [Demo.pick.scalarValue, Demo.pick.branchTaken, pickM, scaleM]; grind)

end CertiFFI.Programs.CallerDemo.Function
