/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Certify
public meta import CertiFFI.Card.Entry.CallSafety.Certify

/-! Interface of a search over one or two read-only arrays. The remaining goal
compares two list functions. It has no registers, addresses or steps. -/
@[expose] public section
namespace CertiFFI.Card.Entry.CallSafety.Certify

inductive ExitBound where
  | length (reg : Nat)
  | endAt (reg : Nat)
  /-- As many elements as the numbered argument, without a register of its own. -/
  | sameLength (index : Nat)
  deriving DecidableEq, Repr

inductive ExitArg where
  | array (reg : Nat) (bound : ExitBound)
  | scalar (reg : Nat)
  deriving DecidableEq, Repr

inductive ExitResult where
  | value (reg : Nat)
  /-- The model gives an index into the numbered array. -/
  | pointer (index reg : Nat)
  /-- The model gives an optional index. No index means a null pointer. -/
  | pointerOrNull (index reg : Nat)
  deriving DecidableEq, Repr

/-- Element, argument and result widths are checked by the type of the model. -/
structure ExitShape where
  args : List ExitArg
  result : ExitResult
  frame : Nat
  deriving DecidableEq, Repr

end CertiFFI.Card.Entry.CallSafety.Certify
end

public meta section
namespace CertiFFI.Card.Entry.CallSafety.Certify
open Lean

private def exitRegister (reg : Ident) : MacroM (TSyntax `num) := do
  let name := reg.getId.toString
  let some i := (name.drop 1).toString.toNat?
    | Macro.throwErrorAt reg "expected a general-purpose X register"
  unless name == "x" ++ toString i && i < 18 do
    Macro.throwErrorAt reg "expected x0 through x17"
  return Syntax.mkNatLit i

private def exitType (ty : Term) (bits : Option (TSyntax `num)) : MacroM Term :=
  match bits with
  | some n => `(term| $ty $n)
  | none => `(term| $ty)

private def exitArray (first : Option (Ident × Ident × Ident)) (reg kind bound : Ident) :
    MacroM Term := do
  let r ← exitRegister reg
  match kind.getId with
  | `length =>
    if let some (_, firstKind, firstBound) := first then
      unless firstKind.getId == `length && firstBound.getId == bound.getId do
        Macro.throwErrorAt bound "two arrays need one shared length"
    let b ← exitRegister bound
    `(term| ExitArg.array $r (.length $b))
  | `endAt =>
    if first.isSome then
      Macro.throwErrorAt kind "give the second array sameLength and the name of the first"
    let b ← exitRegister bound
    `(term| ExitArg.array $r (.endAt $b))
  | `sameLength =>
    let some (name, _, _) := first
      | Macro.throwErrorAt kind "the first array needs length or endAt"
    unless name.getId == bound.getId do
      Macro.throwErrorAt bound "expected the name of the first array"
    `(term| ExitArg.array $r (.sameLength 0))
  | _ => Macro.throwErrorAt kind "expected length, endAt or sameLength"

-- A named parser instead of a syntax category, whose constant would live outside this module.
syntax exitResult := (&"ptr" ident "@" ident (&"or" &"null")?) <|> (ident ("@" ident)?)

/-- The type of the model's result and its place in the machine state. -/
private def exitResultTerms (arrays : Array Ident) (stx : TSyntax ``exitResult) :
    MacroM (Term × Term) := do
  let mut ids : Array Ident := #[]
  let mut words : Array String := #[]
  for s in stx.raw.topDown do
    match s with
    | .ident .. => ids := ids.push ⟨s⟩
    | .atom _ w => words := words.push w
    | _ => pure ()
  let first : Ident := ids.getD 0 ⟨.missing⟩
  let last : Ident := ids.getD (ids.size - 1) ⟨.missing⟩
  let reg ← exitRegister last
  if words.contains "ptr" then
    let some i := arrays.findIdx? (·.getId == first.getId)
      | Macro.throwErrorAt first "expected the name of an array argument"
    let index := Syntax.mkNatLit i
    if words.contains "null" then
      return (← `(term| Option Nat), ← `(term| ExitResult.pointerOrNull $index $reg))
    return (← `(term| Nat), ← `(term| ExitResult.pointer $index $reg))
  if ids.size == 1 then return (← `(term| Word), ← `(term| ExitResult.value $reg))
  unless first.getId == `U32 || first.getId == `I32 do
    Macro.throwErrorAt first "expected U32 or I32 for a 32-bit result"
  return (← `(term| $first), ← `(term| ExitResult.value $reg))

private def exitCommand (fn : Ident) (arrays : Array (Ident × Term × Term))
    (names : Array Ident) (tys : Array Term) (widths : Array (Option (TSyntax `num)))
    (regs : Array Ident) (range desc : Term) (frame : TSyntax `num)
    (model : Ident) (proof : TSyntax `Lean.Parser.Tactic.tacticSeq) : MacroM Command := do
  let ns := fn.getId.getPrefix
  if ns.isAnonymous then
    Macro.throwErrorAt fn "qualify the function with its layout"
  let img := mkIdentFrom fn (ns ++ `placement)
  let spec := mkIdentFrom fn (fn.getId ++ `Spec)
  let prove := mkIdentFrom fn (fn.getId ++ `prove)
  let out := mkIdentFrom fn (fn.getId ++ `certified)
  let mut domain := range
  let mut args := arrays.map fun a => a.2.2
  for ty in tys.reverse, width in widths.reverse do
    let elem ← exitType ty width
    domain ← `(term| $elem → $domain)
  for reg in regs do
    args := args.push (← `(term| ExitArg.scalar $(← exitRegister reg)))
  for a in arrays.reverse do
    domain ← `(term| List $(a.2.1) → $domain)
  let lists := arrays.map (·.1)
  let same := mkIdentFrom fn `same
  let start ← if arrays.size == 2 then `(tactic| intro $lists:ident* $same:ident $names:ident*)
    else `(tactic| intro $lists:ident* $names:ident*)
  `(command| theorem $out : $spec $img (⟨[$args,*], $desc, $frame⟩ : ExitShape)
        ($model : $domain) := by
      refine $prove $img _ $model rfl ?_
      $start:tactic
      ($proof:tacticSeq))

/-! A record fold has the same tokens as a search with one word argument. Only modules for
searches import this file, so the search reading takes precedence here. -/
scoped syntax (priority := high) "certify" ident
  "(" ident ":" &"roArray" term:max (num)? "@" ident ident ident ")"
  ("(" ident ":" term:max (num)? "@" ident ")")*
  &"returns" exitResult &"frame" num &"keeps" &"abi"
  "models" ident "by" tacticSeq : command

scoped syntax (priority := high) "certify" ident
  "(" ident ":" &"roArray" term:max (num)? "@" ident ident ident ")"
  "(" ident ":" &"roArray" term:max (num)? "@" ident ident ident ")"
  ("(" ident ":" term:max (num)? "@" ident ")")*
  &"returns" exitResult &"frame" num &"keeps" &"abi"
  "models" ident "by" tacticSeq : command

macro_rules
  | `(command| certify $fn:ident
      ($xs:ident : roArray $ty:term $[$w:num]? @ $reg:ident $kind:ident $bound:ident)
      $[($names:ident : $tys:term $[$bits:num]? @ $regs:ident)]*
      returns $result:exitResult frame $frame:num keeps abi
      models $model:ident by $proof:tacticSeq) => do
    let a ← exitArray none reg kind bound
    let (range, desc) ← exitResultTerms #[xs] result
    exitCommand fn #[(xs, ← exitType ty w, a)] names tys bits regs range desc frame model proof
  | `(command| certify $fn:ident
      ($xs:ident : roArray $ty:term $[$w:num]? @ $reg:ident $kind:ident $bound:ident)
      ($ys:ident : roArray $ty':term $[$w':num]? @ $reg':ident $kind':ident $bound':ident)
      $[($names:ident : $tys:term $[$bits:num]? @ $regs:ident)]*
      returns $result:exitResult frame $frame:num keeps abi
      models $model:ident by $proof:tacticSeq) => do
    let a ← exitArray none reg kind bound
    let b ← exitArray (some (xs, kind, bound)) reg' kind' bound'
    let (range, desc) ← exitResultTerms #[xs, ys] result
    exitCommand fn #[(xs, ← exitType ty w, a), (ys, ← exitType ty' w', b)]
      names tys bits regs range desc frame model proof

end CertiFFI.Card.Entry.CallSafety.Certify
end
