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

structure MultiShape where
  inputs : List Nat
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

scoped syntax "certify" ident ("(" ident ":" term:max (num)? "@" ident ")")+
    &"returns" ident ("@" ident)? &"frame" num &"keeps" &"abi"
    "models" ident "by" tacticSeq : command

macro_rules
  | `(command| certify $fn:ident $[($xs:ident : $tys:term $[$bits:num]? @ $regs:ident)]*
      returns $result:ident $[@ $dest:ident]? frame $frame:num keeps abi
      models $model:ident by $proof:tacticSeq) => do
    let (img,spec,prove,out) ← kit fn
    let args ← regs.mapM registerNumber
    let b ← registerNumber (dest.getD result)
    let mut domain ← match dest with
      | none => `(term| Word)
      | some _ =>
        unless result.getId == `U32 do
          Macro.throwErrorAt result "expected U32 for a narrow result"
        `(term| $result)
    for ty in tys.reverse, width in bits.reverse do
      let elem ← match width with
        | some n => `(term| $ty $n)
        | none => `(term| $ty)
      domain ← `(term| $elem → $domain)
    let desc ← if args.size == 1 then do
      let a := args[0]!
      `(term| (⟨$a,none,$b,$frame⟩ : Shape))
    else do
      let values := args.toList.map fun reg => reg.raw.isNatLit?.getD 31
      unless values.all (· < 8) && values.eraseDups.length == values.length do
        Macro.throwErrorAt fn "expected distinct scalar arguments in x0 through x7"
      `(term| (⟨[$args,*],$b,$frame⟩ : MultiShape))
    `(command| theorem $out : $spec $img $desc ($model : $domain) := by
        refine $prove $img $desc $model rfl ?_
        intro $xs:ident*
        ($proof:tacticSeq))

scoped macro "certify" fn:ident "(" xs:ident ":" &"roArray" ty:term:max bits:(num)? "@"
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
  let elem ← match bits with
    | some n => `(term| $ty $n)
    | none => `(term| $ty)
  `(command| theorem $out : $spec $img $desc ($model : List $elem → Word) := by
      refine $prove $img $desc $model rfl (fun $p => $inv) ?_ ?_ ?_
      all_goals intros
      ($proof:tacticSeq))

end CertiFFI.Card.Entry.CallSafety.Certify
end
