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

inductive Bound where
  | length (reg : Nat)
  | endAt (reg : Nat)
  | fixed (size : Nat)
  deriving DecidableEq, Repr

inductive Arg where
  | scalar (bits reg : Nat)
  | ro (bits reg : Nat) (bound : Bound)
  | wo (bits reg : Nat) (bound : Bound)
  | rw (bits reg : Nat) (bound : Bound)
  deriving DecidableEq, Repr

inductive Result where
  | ptr (index reg : Nat)
  | void
  deriving DecidableEq, Repr

inductive Relation where
  | single
  | disjoint (dest src : Nat)
  | overlap (dest src : Nat)
  deriving DecidableEq, Repr

structure WriteShape where
  args : List Arg
  result : Result
  relation : Relation
  frame : Nat
  deriving DecidableEq, Repr

/-- How each source of an element-wise write lies relative to the destination. -/
inductive Alias where
  | disjoint (dest src : Nat)
  | disjointOrSame (dest src : Nat)
  deriving DecidableEq, Repr

structure MapShape where
  args : List Arg
  result : Result
  relations : List Alias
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

private def elementType (ty : Term) (bits : Option (TSyntax `num)) : MacroM Term :=
  match bits with
  | some n => `(term| $ty $n)
  | none => `(term| $ty)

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
      let elem ← elementType ty width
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
  let elem ← elementType ty bits
  `(command| theorem $out : $spec $img $desc ($model : List $elem → Word) := by
      refine $prove $img $desc $model rfl (fun $p => $inv) ?_ ?_ ?_
      all_goals intros
      ($proof:tacticSeq))

private def arrayRegisters (target src len : Ident) (frame : TSyntax `num) :
    MacroM (TSyntax `num × TSyntax `num × TSyntax `num) := do
  let a ← registerNumber target
  let b ← registerNumber src
  let n ← registerNumber len
  let regs := [a,b,n].map fun r => r.raw.isNatLit?.getD 31
  unless regs.all (· < 8) && regs.eraseDups.length == 3 && frame.raw.isNatLit? == some 0 do
    Macro.throwErrorAt target "expected distinct x0 through x7 and frame zero"
  return (a,b,n)

syntax mapArg := "(" ident ":" (&"woArray" <|> &"rwArray" <|> &"roArray")? term:max (num)? "@"
  ident ((&"length" <|> &"endAt") ident)? ")"
syntax mapRelation := (&"disjointOrSame" <|> &"disjoint") ident ident
syntax mapResult := &"void" <|> (&"ptr" ident "@" ident)

/-- One written array, listed first, then its sources and scalar operands. -/
scoped syntax (name := mapCertify) "certify" ident mapArg+ &"returns" mapResult mapRelation*
  &"frame" num &"keeps" &"abi" "models" ident "by" tacticSeq : command

private def words (stx : Syntax) : List Syntax := Id.run do
  let mut out := #[]
  for s in stx.topDown do
    if s matches .atom .. | .ident .. then out := out.push s
  return out.toList

/-- The width of an element type, after unfolding the author's abbreviations. -/
private def elementBits (ty : Term) : Elab.Command.CommandElabM (TSyntax `num) :=
  Elab.Command.liftTermElabM do
    let e ← Meta.whnf (← Elab.Term.elabType ty)
    let some n ← (if e.isAppOfArity ``BitVec 1 then Meta.getNatValue? e.appArg! else pure none)
      | throwErrorAt ty "expected BitVec 8, 16, 32 or 64"
    unless [8,16,32,64].contains n do throwErrorAt ty "expected BitVec 8, 16, 32 or 64"
    return Syntax.mkNatLit n

open Elab Elab.Command in
@[command_elab mapCertify] def elabMap : CommandElab := fun stx => do
  let fn : Ident := ⟨stx[1]⟩
  let (img,spec,prove,out) ← liftMacroM <| kit fn
  let mut args : Array Term := #[]
  let mut types : Array Term := #[]
  let mut names : Array Name := #[]
  let mut intro : Array Ident := #[]
  let mut lists := false
  for a in stx[2].getArgs do
    let view := (words a[3]).head?.map Syntax.getAtomVal
    let bits? : Option (TSyntax `num) := if a[5].isNone then none else some ⟨a[5][0]⟩
    let ty ← liftMacroM <| elementType ⟨a[4]⟩ bits?
    let b ← elementBits ty
    let r ← liftMacroM <| registerNumber ⟨a[7]⟩
    let bound ← match words a[8] with
      | [] => pure none
      | [kind, reg] =>
        let n ← liftMacroM <| registerNumber ⟨reg⟩
        if kind.getAtomVal == "endAt" then some <$> `(term| .endAt $n) else some <$> `(term| .length $n)
      | _ => throwErrorAt a "expected length or endAt with one register"
    let (arg, dom) ← match view, bound with
      | none, none => pure (← `(term| .scalar $b $r), ty)
      | some "woArray", some n => pure (← `(term| .wo $b $r $n), ← `(term| Nat))
      | some "rwArray", some n => pure (← `(term| .rw $b $r $n), ← `(term| List $ty))
      | some "roArray", some n => pure (← `(term| .ro $b $r $n), ← `(term| List $ty))
      | _, _ => throwErrorAt a "an array needs length or endAt, a scalar has neither"
    args := args.push arg
    types := types.push dom
    names := names.push a[1].getId
    unless view == some "woArray" do intro := intro.push ⟨a[1]⟩
    if view == some "rwArray" || view == some "roArray" then lists := true
  -- Without any list the value equation starts with the element count.
  unless lists do intro := #[mkIdent `count] ++ intro
  let index (id : Syntax) : CommandElabM (TSyntax `num) := do
    let some i := names.findIdx? (· == id.getId) | throwErrorAt id "not an argument of this function"
    return Syntax.mkNatLit i
  let result ← match words stx[4] with
    | [_] => `(term| .void)
    | [_, dst, _, reg] => do `(term| .ptr $(← index dst) $(← liftMacroM <| registerNumber ⟨reg⟩))
    | _ => throwErrorAt stx[4] "expected void or ptr with a register"
  let relations ← stx[5].getArgs.mapM fun r => do
    let [kind, dst, src] := words r | throwErrorAt r "expected two array names"
    let (d, s) := (← index dst, ← index src)
    if kind.getAtomVal == "disjoint" then `(term| .disjoint $d $s) else `(term| .disjointOrSame $d $s)
  let frame : TSyntax `num := ⟨stx[7]⟩
  let model : Ident := ⟨stx[11]⟩
  let proof : TSyntax ``Parser.Tactic.tacticSeq := ⟨stx[13]⟩
  let some first := stx[2].getArgs[0]? | throwErrorAt fn "expected a written array first"
  let elem ← liftMacroM <| elementType ⟨first[4]⟩ (if first[5].isNone then none else some ⟨first[5][0]⟩)
  let mut domain ← `(term| List $elem)
  for ty in types.reverse do domain ← `(term| $ty → $domain)
  let desc ← `(term| (⟨[$args,*], $result, [$relations,*], $frame⟩ : MapShape))
  elabCommand (← `(command| theorem $out : $spec $img $desc ($model : $domain) := by
      refine $prove $img $desc $model rfl ?_
      all_goals intro $intro:ident*
      all_goals intros
      ($proof:tacticSeq)))

scoped macro "certify" fn:ident "(" dst:ident ":" &"rwArray" outTy:term:max w:(num)?
    "@" target:ident &"length" len:ident ")" "(" arg:ident ":" &"roArray" inTy:term:max b:(num)?
    "@" src:ident &"length" count:ident ")" &"returns" &"void"
    &"overlap" left:ident right:ident &"frame" frame:num
    &"keeps" &"abi" "models" model:ident "by" proof:tacticSeq : command => do
  unless dst.getId != arg.getId && left.getId == dst.getId && right.getId == arg.getId &&
      count.getId == len.getId do
    Macro.throwErrorAt left "expected shared length and overlap destination and source"
  let (img,spec,prove,out) ← kit fn
  let (a,r,n) ← arrayRegisters target src len frame
  let outTy ← elementType outTy w
  let inTy ← elementType inTy b
  let desc ← `(term| (⟨[.rw 32 $a (.length $n), .ro 32 $r (.length $n)],
    .void, .overlap 0 1, $frame⟩ : WriteShape))
  let domain ← `(term| (xs : List $outTy) → List ($inTy ⊕ Fin xs.length) → List $outTy)
  `(command| theorem $out : $spec $img $desc ($model : $domain) := by
      refine $prove $img $desc $model rfl ?_
      all_goals intros
      ($proof:tacticSeq))

scoped macro "certify" fn:ident "(" _dst:ident ":" &"rwArray" ty:term:max bits:(num)?
    "@" target:ident &"fixed" count:num ")" &"returns" &"void" &"frame" frame:num
    &"keeps" &"abi" "models" model:ident "by" proof:tacticSeq : command => do
  let (img,spec,prove,out) ← kit fn
  let a ← registerNumber target
  unless a.raw.isNatLit?.getD 31 < 8 && count.raw.isNatLit? == some 4 &&
      frame.raw.isNatLit? == some 0 do
    Macro.throwErrorAt target "expected x0 through x7, fixed 4 and frame zero"
  let elem ← elementType ty bits
  let desc ← `(term| (⟨[.rw 32 $a (.fixed $count)], .void, .single, $frame⟩ : WriteShape))
  `(command| theorem $out : $spec $img $desc ($model : List $elem → List $elem) := by
      refine $prove $img $desc $model rfl ?_
      all_goals intros
      ($proof:tacticSeq))

end CertiFFI.Card.Entry.CallSafety.Certify
end
