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

structure WordArrayShape where
  input : Nat
  length : Nat
  parameters : List Nat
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

def widthOfWord {n : Nat} (_ : BitVec n) := n

structure ValueShape where
  args : List Arg
  result : Nat
  frame : Nat
  deriving DecidableEq, Repr

structure RecordField where
  label : String
  kind : String
  offset : Nat
  deriving DecidableEq, Repr

structure RecordShape where
  input : Nat
  length : Nat
  selector : Nat
  result : Nat
  frame : Nat
  stride : Nat
  row : String
  fields : List RecordField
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
        unless [`U8, `U16, `U32].contains result.getId do
          Macro.throwErrorAt result "expected U8, U16 or U32 for a narrow result"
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

/-- An array function that calls others: a frame and no loop clause. Its loops, if any, are in the functions that
it calls, whose certificates the generated `prove` finds by name. The one goal left is the value. -/
scoped macro "certify" fn:ident "(" xs:ident ":" &"roArray" ty:term:max bits:(num)? "@"
    input:ident &"length" len:ident ")" &"returns" result:ident &"frame" frame:num
    &"keeps" &"abi" "models" model:ident "by" proof:tacticSeq : command => do
  let (img,spec,prove,out) ← kit fn
  let a ← registerNumber input
  let l ← registerNumber len
  let b ← registerNumber result
  if a.raw.isNatLit? == l.raw.isNatLit? then
    Macro.throwErrorAt len "the bound and array require distinct input registers"
  if frame.raw.isNatLit? == some 0 then
    Macro.throwErrorAt frame "an array function without a loop clause calls others and needs a frame"
  let desc ← `(term| (⟨$a,some $l,$b,$frame⟩ : Shape))
  let elem ← elementType ty bits
  let _ := xs
  `(command| theorem $out : $spec $img $desc ($model : List $elem → Word) := by
      refine $prove $img $desc $model rfl ?_
      all_goals intros
      ($proof:tacticSeq))

scoped syntax "certify" ident "(" ident ":" &"roArray" term:max (num)? "@"
  ident &"length" ident ")" ("(" ident ":" term:max (num)? "@" ident ")")+
  &"returns" ident &"frame" num &"keeps" &"abi"
  &"loop" ident ident "=>" term "models" ident "by" tacticSeq : command

macro_rules
  | `(command| certify $fn:ident ($xs:ident : roArray $ty:term $[$bits:num]? @
      $input:ident length $len:ident) $[($vs:ident : $tys:term $[$widths:num]? @ $rs:ident)]*
      returns $result:ident frame $frame:num keeps abi loop $view:ident $p:ident => $inv:term
      models $model:ident by $proof:tacticSeq) => do
    unless view.getId == xs.getId ++ `prefix do
      Macro.throwErrorAt view "expected the consumed prefix of the array argument"
    let (img,spec,prove,out) ← kit fn
    let a ← registerNumber input
    let l ← registerNumber len
    let b ← registerNumber result
    let regs ← rs.mapM registerNumber
    let ids := (#[a,l] ++ regs).toList.map fun x => x.raw.isNatLit?.getD 31
    unless ids.all (· < 8) && ids.eraseDups.length == ids.length do
      Macro.throwErrorAt fn "expected distinct pointer, length and scalar registers in x0 through x7"
    let mut tail ← `(term| Word)
    for t in tys.reverse, w in widths.reverse do
      let v ← elementType t w
      tail ← `(term| $v → $tail)
    let elem ← elementType ty bits
    let desc ← `(term| (⟨$a,$l,[$regs,*],$b,$frame⟩ : WordArrayShape))
    `(command| theorem $out : $spec $img $desc ($model : List $elem → $tail) := by
        refine $prove $img $desc $model rfl (fun $vs:ident* $p => $inv) ?_ ?_ ?_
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

/-- The declaration and the machine proof use the same ordered byte layout.
The author projections depend only on products, never on generated code. -/
scoped syntax "layout" ident &"from" ident &"using" &"AAPCS64" &"record" ident
  &"stride" num "[" (ident ":" ident "@" num),+ "]" : command

macro_rules
  | `(command| layout $n:ident from $img:ident using AAPCS64 record $row:ident
      stride $stride:num [$[$names:ident : $tys:ident @ $offs:num],*]) => do
    let placement := mkIdentFrom n (n.getId ++ `placement)
    let abi := mkIdentFrom row (row.getId ++ `recordABI)
    let mut desc : Array Term := #[]
    let mut types : Array Term := #[]
    let mut projections : Array Syntax := #[]
    let mut tail ← `(term| x)
    for name in names, ty in tys, off in offs, i in [:names.size] do
      let label := Syntax.mkStrLit name.getId.toString
      let kind := ty.getId.toString
      let signedTy := Syntax.mkStrLit kind
      unless ["U8","I8","U16","I16","U32","I32","U64","I64"].contains kind do
        Macro.throwErrorAt ty "expected a signed or unsigned field of 8, 16, 32 or 64 bits"
      let bits := Syntax.mkNatLit ((kind.drop 1).toString.toNat?.getD 0)
      desc := desc.push (← `(term| (⟨$label, $signedTy, $off⟩ : RecordField)))
      let t ← `(term| BitVec $bits)
      types := types.push t
      let proj := mkIdentFrom name (row.getId ++ name.getId)
      let val ← if i + 1 == names.size then pure tail else `(term| Prod.fst $tail)
      projections := projections.push (← `(command| abbrev $proj (x : $row) : $t := $val)).raw
      tail ← `(term| Prod.snd $tail)
    let some last := types.back? | Macro.throwErrorAt row "expected a field"
    let mut dom := last
    for t in types.pop.reverse do dom ← `(term| Prod $t $dom)
    let pos ← `(command| noncomputable abbrev $placement := $img)
    let view ← `(command| abbrev $row := $dom)
    let shape ← `(command| abbrev $abi : Nat × List RecordField := ($stride, [$desc,*]))
    return mkNullNode (#[pos.raw, view.raw, shape.raw] ++ projections)

scoped macro "certify" fn:ident "(" _rows:ident ":" &"roArray" row:ident "@"
    input:ident &"length" len:ident ")" "(" _key:ident ":" &"U32" "@" sel:ident ")"
    &"returns" result:ident &"frame" frame:num &"keeps" &"abi"
    "models" model:ident "by" proof:tacticSeq : command => do
  let (img,spec,prove,out) ← kit fn
  let (a,k,l) ← arrayRegisters input sel len frame
  let b ← registerNumber result
  unless b.raw.isNatLit? == some 0 do
    Macro.throwErrorAt result "expected x0"
  let abi := mkIdentFrom row (row.getId ++ `recordABI)
  let label := Syntax.mkStrLit row.getId.toString
  let desc ← `(term| (⟨$a,$l,$k,$b,$frame,Prod.fst $abi,$label,Prod.snd $abi⟩ : RecordShape))
  `(command| theorem $out : $spec $img $desc ($model : List $row → BitVec 32 → Word) := by
      refine $prove $img $desc $model rfl ?_
      intro xs key
      ($proof:tacticSeq))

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

/-- Input types and model are fixed by the ABI. Only the generated reduction
theorem may choose the initial values and transitions. -/
/- Fixed tables do not consume a length register. Their extents are part of
the checked ABI, and the model receives the lists in declaration order. -/
scoped syntax "certify" ident
    "(" ident ":" &"roTable" term:max (num)? "@" ident &"fixed" num ")"
    ("(" ident ":" (&"roTable")? term:max (num)? "@" ident (&"fixed" num)? ")")*
    &"returns" ident ("@" ident)? &"frame" num &"keeps" &"abi"
    "models" ident "by" tacticSeq : command

macro_rules
  | `(command| certify $fn:ident
      ($first:ident : roTable $ty:term $[$bits:num]? @ $ptr:ident fixed $count:num)
      $[($xs:ident : $[roTable%$marks]? $tys:term $[$widths:num]? @ $rs:ident $[fixed $ns:num]?)]*
      returns $result:ident $[@ $dest:ident]? frame $frame:num keeps abi
      models $model:ident by $proof:tacticSeq) => do
    let (img,spec,prove,out) ← kit fn
    let b ← registerNumber (dest.getD result)
    let mut domain ← match dest with
      | none => `(term| Word)
      | some _ =>
        unless result.getId == `U32 do
          Macro.throwErrorAt result "expected U32 for a narrow result"
        `(term| $result)
    let mut words := false
    let mut used := #[]
    let mut descs := #[]
    let mut types := #[]
    let names := #[first] ++ xs
    for x in names, t in #[ty] ++ tys, w in #[bits] ++ widths, r in #[ptr] ++ rs,
        mark in #[true] ++ marks.map Option.isSome, size in #[some count] ++ ns do
      unless mark == size.isSome do
        Macro.throwErrorAt x "use roTable and fixed together"
      let a ← registerNumber r
      let elem ← elementType t w
      used := used.push a
      if let some n := size then
        if words || n.raw.isNatLit? == some 0 then
          Macro.throwErrorAt x "expected nonempty fixed tables before scalar arguments"
        types := types.push (← `(term| List $elem))
        descs := descs.push (← `(term| Arg.ro (widthOfWord (0 : $elem)) $a (.fixed $n)))
      else
        words := true
        types := types.push elem
        descs := descs.push (← `(term| Arg.scalar (widthOfWord (0 : $elem)) $a))
    let regs := used.toList.map fun r => r.raw.isNatLit?.getD 31
    let labels := names.toList.map (·.getId)
    unless regs.all (· < 8) && regs.eraseDups == regs && labels.eraseDups == labels &&
        b.raw.isNatLit?.getD 31 < 18 && frame.raw.isNatLit? == some 0 do
      Macro.throwErrorAt fn "expected distinct x0 through x7 inputs, result below x18 and frame zero"
    for t in types.reverse do
      domain ← `(term| $t → $domain)
    let desc ← `(term| (⟨[$descs,*],$b,$frame⟩ : ValueShape))
    `(command| theorem $out : $spec $img $desc ($model : $domain) := by
        refine $prove $img $desc $model rfl ?_
        intro $names:ident*
        intros
        ($proof:tacticSeq))

private def valueProof (fn : Ident)
    (array : Option (Ident × Term × Option (TSyntax `num) × Ident × Ident))
    (args : Array Ident) (tys : Array Term) (widths : Array (Option (TSyntax `num)))
    (regs : Array Ident) (result : Ident) (frame : TSyntax `num) (vs : Array Ident)
    (inv rank : Term) (model : Ident) (proof : TSyntax `Lean.Parser.Tactic.tacticSeq) :
    MacroM Command := do
  let (img,spec,prove,out) ← kit fn
  let b ← registerNumber result
  let mut used := #[]
  let mut names := #[]
  let mut types := #[]
  let mut descs := #[]
  if let some (x, ty, bits, ptr, len) := array then
    let a ← registerNumber ptr
    let n ← registerNumber len
    let elem ← elementType ty bits
    used := #[a,n]
    names := #[x]
    types := #[← `(term| List $elem)]
    descs := #[← `(term| Arg.ro (widthOfWord (0 : $elem)) $a (.length $n))]
  for arg in args, t in tys, w in widths, reg in regs do
    let a ← registerNumber reg
    let elem ← elementType t w
    used := used.push a
    names := names.push arg
    types := types.push elem
    descs := descs.push (← `(term| Arg.scalar (widthOfWord (0 : $elem)) $a))
  let inputs := used.toList.map fun r => r.raw.isNatLit?.getD 31
  unless !inputs.isEmpty && inputs.all (· < 8) && inputs.eraseDups == inputs &&
      frame.raw.isNatLit? == some 0 do
    Macro.throwErrorAt fn "expected distinct arguments in x0 through x7 and frame zero"
  let labels := (names ++ vs).toList.map (·.getId)
  unless labels.eraseDups == labels do
    Macro.throwErrorAt fn "loop values and arguments need distinct names"
  let mut domain ← `(term| Word)
  for t in types.reverse do
    domain ← `(term| $t → $domain)
  let desc ← `(term| (⟨[$descs,*],$b,$frame⟩ : ValueShape))
  `(command| theorem $out : $spec $img $desc ($model : $domain) := by
      refine $prove $img $desc $model rfl
        (fun $[($names : $types)]* $[($vs:ident : Nat)]* => ($inv : Prop))
        (fun $[($names : $types)]* $[($vs:ident : Nat)]* => ($rank : Nat)) ?_
      all_goals intros
      ($proof:tacticSeq))

scoped syntax "certify" ident
    "(" ident ":" &"roArray" term:max (num)? "@" ident &"length" ident ")"
    ("(" ident ":" term:max (num)? "@" ident ")")*
    &"returns" ident &"frame" num &"keeps" &"abi"
    &"loop" "(" ident+ ")" &"invariant" term:max &"decreases" term:max
    "models" ident "by" tacticSeq : command

scoped syntax "certify" ident ("(" ident ":" term:max (num)? "@" ident ")")+
    &"returns" ident &"frame" num &"keeps" &"abi"
    &"loop" "(" ident+ ")" &"invariant" term:max &"decreases" term:max
    "models" ident "by" tacticSeq : command

macro_rules
  | `(command| certify $fn:ident
      ($xs:ident : roArray $ty:term $[$bits:num]? @ $ptr:ident length $len:ident)
      $[($args:ident : $tys:term $[$widths:num]? @ $regs:ident)]*
      returns $result:ident frame $frame:num keeps abi
      loop ($vs:ident*) invariant $inv:term decreases $rank:term
      models $model:ident by $proof:tacticSeq) =>
    valueProof fn (some (xs, ty, bits, ptr, len)) args tys widths regs result frame vs inv rank model proof
  | `(command| certify $fn:ident
      $[($args:ident : $tys:term $[$widths:num]? @ $regs:ident)]*
      returns $result:ident frame $frame:num keeps abi
      loop ($vs:ident*) invariant $inv:term decreases $rank:term
      models $model:ident by $proof:tacticSeq) =>
    valueProof fn none args tys widths regs result frame vs inv rank model proof

end CertiFFI.Card.Entry.CallSafety.Certify
end
