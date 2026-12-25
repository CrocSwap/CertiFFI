/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Certify
public import CertiFFI.Card.Entry.CallSafety.StructClaim
public meta import CertiFFI.Card.Entry.CallSafety.Certify

/-! Interface of a function that reads structs through pointers. The layout declares the structs in bytes. The
remaining goal compares two functions of their contents. It has no registers, addresses or steps. -/
@[expose] public section
namespace CertiFFI.Card.Entry.CallSafety.Certify

/-- `type` is the word of the header without the count, `size` the bytes of one element. -/
structure StructField where
  name : String
  type : String
  offset : Nat
  size : Nat
  count : Nat
  deriving DecidableEq, Repr

/-- `name` is the name of the struct, not of the argument. -/
structure StructArg where
  name : String
  size : Nat
  align : Nat
  fields : List StructField
  reg : Nat
  null : Bool
  deriving DecidableEq, Repr

/-- `numbers` has the register and the bits of each number argument. -/
structure StructShape where
  structs : List StructArg
  numbers : List (Nat × Nat)
  bits : Nat
  result : Nat
  frame : Nat
  deriving DecidableEq, Repr

def StructArg.block (a : StructArg) : Claim.Block :=
  ⟨a.reg, a.size, a.align, a.fields.map fun f => ⟨f.offset, f.size, f.count⟩, a.null⟩

end CertiFFI.Card.Entry.CallSafety.Certify
end

public meta section
namespace CertiFFI.Card.Entry.CallSafety.Certify
open Lean

private def structRegister (reg : Ident) (count : Nat) : MacroM (TSyntax `num) := do
  let name := reg.getId.toString
  let some i := (name.drop 1).toString.toNat?
    | Macro.throwErrorAt reg "expected a general-purpose X register"
  unless name == "x" ++ toString i && i < count do
    Macro.throwErrorAt reg s!"expected x0 through x{count - 1}"
  return Syntax.mkNatLit i

/-- Atoms and names in order. An opening bracket can hold a name without letters, for hygiene. -/
private def structWords (stx : Syntax) : Array Syntax := Id.run do
  let mut out := #[]
  for s in stx.topDown do
    match s with
    | .atom .. => out := out.push s
    | .ident _ _ v _ => unless v.isAnonymous do out := out.push s
    | _ => pure ()
  return out

private def structWord : Syntax → String
  | .atom _ v => v
  | .ident _ _ v _ => v.toString
  | _ => ""

/-- Bytes of a field type. -/
private def fieldSize : String → Option Nat
  | "U8" | "I8" => some 1
  | "U16" | "I16" => some 2
  | "U32" | "I32" => some 4
  | "U64" | "I64" => some 8
  | _ => none

/-- Bits of a number argument, from the words of its type without brackets. -/
private def numberBits : List String → Option Nat
  | ["U8"] | ["BitVec", "8"] => some 8
  | ["U16"] | ["BitVec", "16"] => some 16
  | ["U32"] | ["BitVec", "32"] => some 32
  | ["U64"] | ["U"] | ["W"] | ["BitVec", "64"] => some 64
  | _ => none

-- Named parsers instead of syntax categories, whose constants would live outside this module.
syntax structField := ident (str)? ":" ident ("[" num "]")? "@" num
syntax structLine := &"struct" ident &"size" num (&"align" num)? "[" structField,+ "]"

/-- The author's projections depend only on the contents, never on generated code. -/
scoped syntax (name := structLayout) "layout" ident &"from" ident &"using" &"AAPCS64" structLine+ : command

open Elab Elab.Command in
@[command_elab structLayout] def elabStructLayout : CommandElab := fun stx => do
  let n : Ident := ⟨stx[1]⟩
  let img : Ident := ⟨stx[3]⟩
  let placement := mkIdentFrom n (n.getId ++ `placement)
  elabCommand (← `(command| noncomputable abbrev $placement := $img))
  for s in stx[6].getArgs do
    let row : Ident := ⟨s[1]⟩
    let some size := s[3].isNatLit? | throwErrorAt s "expected the size in bytes"
    let x := mkIdent `x
    let mut rest : Term := x
    let mut largest := 1
    let mut parts : Array Term := #[]
    let mut fields : Array Term := #[]
    let mut projections : Array Command := #[]
    for f in s[6].getSepArgs do
      let name : Ident := ⟨f[0]⟩
      let type := structWord f[3]
      let some bytes := fieldSize type
        | throwErrorAt f[3] "expected a signed or unsigned field of 8, 16, 32 or 64 bits"
      let some offset := f[6].isNatLit? | throwErrorAt f "expected the offset in bytes"
      let count? := ((structWords f[4])[1]?).bind fun c => (structWord c).toNat?
      let (off, one, count) := (Syntax.mkNatLit offset, Syntax.mkNatLit bytes, Syntax.mkNatLit (count?.getD 1))
      let label := Syntax.mkStrLit name.getId.toString
      let kind := Syntax.mkStrLit type
      parts := parts.push (← `(term| (⟨$off, $one, $count⟩ : Claim.Part)))
      fields := fields.push (← `(term| (⟨$label, $kind, $off, $one, $count⟩ : StructField)))
      let bits := Syntax.mkNatLit (8 * bytes)
      let proj := mkIdentFrom name (row.getId ++ name.getId)
      let projection ← match count? with
        | none => `(command| abbrev $proj ($x:ident : $row) : BitVec $bits := $rest.1[0])
        | some _ => `(command| abbrev $proj ($x:ident : $row) : Vector (BitVec $bits) $count := $rest.1)
      projections := projections.push projection
      rest ← `(term| $rest.2)
      largest := max largest bytes
    let align := (((structWords s[4])[1]?).bind fun a => (structWord a).toNat?).getD largest
    let list := mkIdentFrom row (row.getId ++ `parts)
    let abi := mkIdentFrom row (row.getId ++ `structABI)
    let label := Syntax.mkStrLit row.getId.toString
    let (size, align) := (Syntax.mkNatLit size, Syntax.mkNatLit align)
    elabCommand (← `(command| abbrev $list : List Claim.Part := [$parts,*]))
    elabCommand (← `(command| abbrev $row := Claim.Contents $list))
    for p in projections do elabCommand p
    elabCommand (← `(command| abbrev $abi : String × Nat × Nat × List StructField :=
      ($label, $size, $align, [$fields,*])))

-- The first argument is always a struct. A later one is a struct or a number.
syntax structFirst := "(" ident ":" &"roStruct" ident "@" ident (&"or" &"null")? ")"
syntax structNext := "(" ident ":" (&"roStruct")? term:max (num)? "@" ident (&"or" &"null")? ")"

scoped syntax (name := structCertify) "certify" ident structFirst structNext*
  &"returns" ident ("@" ident)? &"frame" num &"keeps" &"abi"
  "models" ident "by" tacticSeq : command

open Elab Elab.Command in
@[command_elab structCertify] def elabStructCertify : CommandElab := fun stx => do
  let fn : Ident := ⟨stx[1]⟩
  let ns := fn.getId.getPrefix
  if ns.isAnonymous then throwErrorAt fn "qualify the function with its layout"
  let img := mkIdentFrom fn (ns ++ `placement)
  let spec := mkIdentFrom fn (fn.getId ++ `Spec)
  let prove := mkIdentFrom fn (fn.getId ++ `prove)
  let out := mkIdentFrom fn (fn.getId ++ `certified)
  let mut names : Array Term := #[]
  let mut regs : Array Nat := #[]
  let mut types : Array Term := #[]
  let mut structs : Array Term := #[]
  let mut numbers : Array Term := #[]
  for a in #[stx[2]] ++ stx[3].getArgs do
    -- The words between the colon and the last bracket: roStruct, the type, @, the register, or null.
    let words := (structWords a).filter fun w => structWord w != "(" && structWord w != ")"
    let isStruct := (words[2]?.map structWord) == some "roStruct"
    let body := words.extract (if isStruct then 3 else 2) words.size
    let some i := body.findIdx? (structWord · == "@") | throwErrorAt a "expected a register"
    let some regWord := body[i+1]? | throwErrorAt a "expected a register"
    let reg ← liftMacroM <| structRegister ⟨regWord⟩ 8
    let null := body.size > i + 2
    let type := (body.extract 0 i).toList
    let name : Ident := ⟨a[1]⟩
    regs := regs.push (reg.raw.isNatLit?.getD 31)
    if isStruct then
      unless numbers.isEmpty do throwErrorAt a "structs come first, then numbers"
      let [word] := type | throwErrorAt a "expected the name of a struct of the layout"
      let row : Ident := ⟨word⟩
      let abi := mkIdentFrom row (row.getId ++ `structABI)
      let nullTerm ← if null then `(term| true) else `(term| false)
      structs := structs.push (← `(term| (⟨Prod.fst $abi, Prod.fst (Prod.snd $abi), Prod.fst (Prod.snd (Prod.snd $abi)),
        Prod.snd (Prod.snd (Prod.snd $abi)), $reg, $nullTerm⟩ : StructArg)))
      let type ← if null then `(term| Option $row) else `(term| $row)
      types := types.push type
      -- With its type, so that an open goal shows `t : Token` and not the generator's name.
      names := names.push (← `(term| ($name : $type)))
    else
      if null then throwErrorAt a "only a struct can have `or null`"
      let some bits := numberBits (type.map structWord)
        | throwErrorAt a "expected U8, U16, U32, U64 or BitVec with 8, 16, 32 or 64"
      let bits := Syntax.mkNatLit bits
      numbers := numbers.push (← `(term| ($reg, $bits)))
      types := types.push (← `(term| BitVec $bits))
      names := names.push name
  unless regs.toList.eraseDups.length == regs.size do
    throwErrorAt fn "expected distinct arguments in x0 through x7"
  let (width, last) ← match (structWords stx[6])[1]? with
    | none => pure ((64 : Nat), stx[5])
    | some reg =>
      match structWord stx[5] with
      | "U8" => pure ((8 : Nat), reg)
      | "U16" => pure ((16 : Nat), reg)
      | "U32" => pure ((32 : Nat), reg)
      | _ => throwErrorAt stx[5] "expected U8, U16 or U32 for a narrow result"
  let result ← liftMacroM <| structRegister ⟨last⟩ 18
  let frame : TSyntax `num := ⟨stx[8]⟩
  unless frame.raw.isNatLit? == some 0 do throwErrorAt frame "expected frame 0"
  let bits := Syntax.mkNatLit width
  let mut domain ← `(term| BitVec $bits)
  for ty in types.reverse do domain ← `(term| $ty → $domain)
  let desc ← `(term| (⟨[$structs,*], [$numbers,*], $bits, $result, $frame⟩ : StructShape))
  let model : Ident := ⟨stx[12]⟩
  let proof : TSyntax ``Parser.Tactic.tacticSeq := ⟨stx[14]⟩
  elabCommand (← `(command| theorem $out : $spec $img $desc ($model : $domain) := by
      refine $prove $img $desc $model rfl ?_
      intro $names:term*
      ($proof:tacticSeq)))

end CertiFFI.Card.Entry.CallSafety.Certify
end
