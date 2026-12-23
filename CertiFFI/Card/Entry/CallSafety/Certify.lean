/- SPDX-License-Identifier: Apache-2.0 -/
module
public meta import Lean

/-! Value proofs for word and read-only array interfaces. The image generator
provides a specification and a reduction theorem for each supported body.
Its theorem must consume the requested placement, ABI and model. -/
@[expose] public section
namespace CertiFFI.Card.Entry.CallSafety.Certify

abbrev Word := BitVec 64

/-- An endpoint and a count in the same register are different interfaces. -/
structure BoundShape (endAt : Bool) where
  input : Nat
  boundReg : Option Nat
  result : Nat
  frame : Nat
  deriving DecidableEq, Repr

abbrev Shape := BoundShape false
abbrev EndShape := BoundShape true

end CertiFFI.Card.Entry.CallSafety.Certify
end

public meta section
namespace CertiFFI.Card.Entry.CallSafety.Certify
open Lean

private def registerNumber (reg : Ident) : MacroM (TSyntax `num) := do
  let name := reg.getId.toString
  let some i := (name.drop 1).toString.toNat?
    | Macro.throwErrorAt reg "expected a general-purpose X register"
  unless name == "x" ++ toString i && i < 31 do
    Macro.throwErrorAt reg "expected x0 through x30"
  return Syntax.mkNatLit i

private def kit (fn : Ident) : MacroM (Ident × Ident × Ident × Ident) := do
  let ns := fn.getId.getPrefix
  if ns.isAnonymous then
    Macro.throwErrorAt fn "qualify the function with its layout"
  return (mkIdentFrom fn (ns ++ `placement), mkIdentFrom fn (fn.getId ++ `Spec),
    mkIdentFrom fn (fn.getId ++ `prove), mkIdentFrom fn (fn.getId ++ `certified))

scoped macro "layout" n:ident &"from" img:ident &"using" &"AAPCS64" : command => do
  let placement := mkIdentFrom n (n.getId ++ `placement)
  `(command| noncomputable abbrev $placement := $img)

scoped macro "certify" fn:ident "(" x:ident ":" ty:ident "@" input:ident ")"
    &"returns" result:ident &"frame" frame:num &"keeps" &"abi"
    "models" model:ident "by" proof:tacticSeq : command => do
  let (img,spec,prove,out) ← kit fn
  let a ← registerNumber input
  let b ← registerNumber result
  let desc ← `(term| (⟨$a,none,$b,$frame⟩ : Shape))
  `(command| theorem $out : $spec $img $desc ($model : $ty → Word) := by
      refine $prove $img $desc $model rfl ?_
      intro $x:ident
      ($proof:tacticSeq))

scoped macro "certify" fn:ident "(" xs:ident ":" &"roArray" ty:ident "@"
    input:ident bound:ident len:ident ")" &"returns" result:ident &"frame" frame:num
    &"keeps" &"abi" &"loop" view:ident p:ident "=>" inv:term
    "models" model:ident "by" proof:tacticSeq : command => do
  unless view.getId == xs.getId ++ `prefix do
    Macro.throwErrorAt view "expected the consumed prefix of the array argument"
  let (img,spec,prove,out) ← kit fn
  let a ← registerNumber input
  let l ← registerNumber len
  let b ← registerNumber result
  if a.raw.isNatLit? == l.raw.isNatLit? then
    Macro.throwErrorAt len "the bound and array require distinct input registers"
  let desc ← match bound.getId with
    | `length => `(term| (⟨$a,some $l,$b,$frame⟩ : Shape))
    | `endAt => `(term| (⟨$a,some $l,$b,$frame⟩ : EndShape))
    | _ => Macro.throwErrorAt bound "expected length or endAt"
  `(command| theorem $out : $spec $img $desc ($model : List $ty → Word) := by
      refine $prove $img $desc $model rfl (fun $p => $inv) ?_ ?_ ?_
      all_goals intros
      ($proof:tacticSeq))

end CertiFFI.Card.Entry.CallSafety.Certify
end
