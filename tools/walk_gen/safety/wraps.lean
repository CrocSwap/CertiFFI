/- SPDX-License-Identifier: Apache-2.0 -/
import Lean

/-! Look for inputs on which the arithmetic of an accepted model wraps.

`wraps.py` puts the author's definitions after this text and runs the file after acceptance. The
rules below read each largest `+ - *` expression on words twice, on words and on exact numbers.
They print sample inputs where the two differ. This accepts and refuses nothing, and finding no
such input proves nothing. -/

namespace Wraps
open Lean Elab Term Meta
universe u

/-- First and last byte of a place in the text. -/
structure Site where
  first : Nat
  last : Nat

unsafe def inputImpl : IO.Ref String := unsafeBaseIO (IO.mkRef "")
@[implemented_by inputImpl] opaque input : IO.Ref String
unsafe def foundImpl : IO.Ref (Std.HashMap (String × Nat × Nat) (Nat × String)) := unsafeBaseIO (IO.mkRef {})
@[implemented_by foundImpl] opaque found : IO.Ref (Std.HashMap (String × Nat × Nat) (Nat × String))

/-- Keep the shortest example of each place. -/
unsafe def noteImpl {α : Type} [Inhabited α] (at_ : Site) (kind : String) (facts : Unit → Array String)
    (v : α) : α :=
  match unsafeIO (do
    let shown ← input.get
    let old := (← found.get)[(kind, at_.first, at_.last)]?
    if old.all (shown.length < ·.1) then
      let line := "\t".intercalate ([kind, toString at_.first, toString at_.last, shown] ++ (facts ()).toList)
      found.modify (·.insert (kind, at_.first, at_.last) (shown.length, line))) with
  | .ok _ => v
  | .error e => panic! toString e
@[implemented_by noteImpl, noinline, never_extract]
opaque note {α : Type} [Inhabited α] (at_ : Site) (kind : String) (facts : Unit → Array String) (v : α) : α

/-- Wrong as an unsigned number and also as a signed one. -/
@[noinline] def value {w : Nat} (first last : Nat) (v : BitVec w) (unsigned signed : Int) : BitVec w :=
  if (unsigned < 0 || unsigned ≥ 2 ^ w) && (2 * signed < -(2 ^ w) || 2 * signed ≥ 2 ^ w) then
    note ⟨first, last⟩ "value" (fun _ => #[toString unsigned, toString v.toNat, toString w]) v
  else v

@[noinline] def decided (first last : Nat) (words exact : Bool) (l r : Int) : Bool :=
  if words == exact then words else
    note ⟨first, last⟩ "decide" (fun _ => #[toString words, toString exact, toString l, toString r]) words

@[noinline] def cut (first last w n : Nat) : BitVec w :=
  if n < 2 ^ w then BitVec.ofNat w n else
    note ⟨first, last⟩ "cut" (fun _ => #[toString n, toString (n % 2 ^ w), toString w]) (BitVec.ofNat w n)

syntax (name := arith) "wraps_arith% " num num term:max : term
syntax (name := order) "wraps_order% " num num term:max term:max term:max : term

/-- One tree for Lean's own elaborator, so that numerals get their type as usual. The operands of
`/ % &&& ||| ^^^` stay as written: a `+ - * ^` below them is watched as a place of its own. -/
partial def whole (s : Syntax) : MacroM Term := do
  match s with
  | `($a + $b) => `(binop% HAdd.hAdd $(← whole a) $(← whole b))
  | `($a - $b) => `(binop% HSub.hSub $(← whole a) $(← whole b))
  | `($a * $b) => `(binop% HMul.hMul $(← whole a) $(← whole b))
  | `($a / $b) => `(binop% HDiv.hDiv $a $b)
  | `($a % $b) => `(binop% HMod.hMod $a $b)
  | `($a &&& $b) => `(binop% HAnd.hAnd $a $b)
  | `($a ||| $b) => `(binop% HOr.hOr $a $b)
  | `($a ^^^ $b) => `(binop% HXor.hXor $a $b)
  | `($a ^ $b) => `(rightact% HPow.hPow $(← whole a) $b)
  | `(($a)) => `(($(← whole a)))
  | _ => return ⟨s⟩

def isWord (type : Expr) : MetaM Bool := return (← whnfR type).isAppOfArity ``BitVec 1

/-- The operator and the two sides, also if the author wrote the operation by name. A power counts
if its exponent is a small number. -/
def arith? (e : Expr) : Option (Name × Expr × Expr) :=
  match e.consumeMData.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``Add.add, #[_, _, a, b]) | (``BitVec.add, #[_, a, b]) =>
    some (``HAdd.hAdd, a, b)
  | (``HSub.hSub, #[_, _, _, _, a, b]) | (``Sub.sub, #[_, _, a, b]) | (``BitVec.sub, #[_, a, b]) =>
    some (``HSub.hSub, a, b)
  | (``HMul.hMul, #[_, _, _, _, a, b]) | (``Mul.mul, #[_, _, a, b]) | (``BitVec.mul, #[_, a, b]) =>
    some (``HMul.hMul, a, b)
  | (``HPow.hPow, #[_, _, _, _, a, n]) =>
    if (n.nat?.getD 65) ≤ 64 then some (``HPow.hPow, a, n) else none
  | _ => none

def isArith (e : Expr) : Bool := (arith? e).isSome

def isNumeral (e : Expr) : Bool := e.consumeMData.isAppOf ``OfNat.ofNat

/-- The number `c` of a written `-c`. -/
def negated? (e : Expr) : Option Expr :=
  match e.consumeMData.getAppFnArgs with
  | (``Neg.neg, #[_, _, x]) => match x.consumeMData.getAppFnArgs with
    | (``OfNat.ofNat, #[_, n, _]) => some n
    | _ => none
  | _ => none

def total {w : Nat} (signed : Bool) (xs : List (BitVec w)) : Int :=
  xs.foldl (fun s x => s + if signed then x.toInt else Int.ofNat x.toNat) 0

/-- The exact number of a `+ - * ^` tree. `signed` says how its leaves are read. -/
partial def exact (signed : Bool) (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if let some (op, a, b) := arith? e then
    -- `x + -1` means `x - 1`, also where `-1` is the word of all ones.
    if op == ``HAdd.hAdd then
      if let some c := negated? b then return ← mkAppM ``HSub.hSub #[← exact signed a, ← mkAppM ``Int.ofNat #[c]]
      if let some c := negated? a then return ← mkAppM ``HSub.hSub #[← exact signed b, ← mkAppM ``Int.ofNat #[c]]
    return ← mkAppM op #[← exact signed a, ← if op == ``HPow.hPow then pure b else exact signed b]
  match e.getAppFnArgs with
  | (``Neg.neg, #[_, _, a]) =>
    -- `-1` on its own is the usual way to write the word of all ones.
    if signed || !isNumeral a then return ← mkAppM ``Neg.neg #[← exact signed a]
  | (``OfNat.ofNat, #[_, n, _]) => return ← mkAppM ``Int.ofNat #[n]
  | (``List.sum, #[_, _, _, xs]) => return ← mkAppM ``total #[toExpr signed, xs]
  | _ => pure ()
  if signed then mkAppM ``BitVec.toInt #[e] else mkAppM ``Int.ofNat #[← mkAppM ``BitVec.toNat #[e]]

/-- Watch the largest `+ - * ^` trees, also below division and the bit operators. -/
partial def watch (first last : Expr) (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if isArith e || e.isAppOfArity ``List.sum 4 then
    unless ← isWord (← inferType e) do return e
    return ← mkAppM ``value #[first, last, e, ← exact false e, ← exact true e]
  if let (``BitVec.ofNat, #[w, n]) := e.getAppFnArgs then
    return ← mkAppM ``cut #[first, last, w, n]
  if [``HAnd.hAnd, ``HOr.hOr, ``HXor.hXor, ``HDiv.hDiv, ``HMod.hMod].any (e.isAppOfArity · 6) then
    let args := e.getAppArgs
    return mkAppN e.getAppFn (args[0...4] ++ #[← watch first last args[4]!, ← watch first last args[5]!])
  return e

/-- Marks a term that was put off. -/
def late : SyntaxNodeKind := `Wraps.late

def now (s : Syntax) : Syntax := if s.isOfKind late then s[0] else s

/-- Read a term once its types are known. Lean may find them only later, so put the term off, at most
once by this route. After that a missing type is an error, and never silence. -/
def settled (stx : Syntax) (type? : Option Expr) (term : TermElabM Expr) (go : Expr → TermElabM Expr) :
    TermElabM Expr := do
  let before ← saveState
  let e ← term
  synthesizeSyntheticMVars (postpone := .yes)
  let e ← instantiateMVars e
  unless e.hasExprMVar do return ← go e
  tryPostpone
  if stx[3].isOfKind late then
    synthesizeSyntheticMVarsNoPostponing
    return ← go (← instantiateMVars e)
  before.restore
  postponeElabTerm (stx.setArg 3 (mkNode late #[stx[3]])) type?

def spot (stx : Syntax) : Expr × Expr :=
  (mkNatLit (stx[1].isNatLit?.getD 0), mkNatLit (stx[2].isNatLit?.getD 0))

@[term_elab arith] def elabArith : TermElab := fun stx type? => do
  let (first, last) := spot stx
  let s := now stx[3]
  -- A call and a name go to Lean's own elaborator. A macro below would send them back here.
  let term := if s.isOfKind ``Parser.Term.app then elabApp s type?
    else if s.isOfKind ``Parser.Term.proj then elabProj s type?
    else if s.isIdent then elabIdent s type?
    else do elabTerm (← liftMacroM (whole s)) type?
  settled stx type? term fun e => watch first last e

/-- `a + b < a` asks for a carry and `x - 48 ≤ 9` for a range. Both rely on wrapping. -/
def isTest (side other : Expr) : Bool :=
  match arith? side with
  | some (``HAdd.hAdd, a, b) => a == other || b == other
  | some (``HSub.hSub, _, b) => isNumeral b && isNumeral other
  | _ => false

/-- A name that a `let` gave a value stands here for that value, without its own watch, also
through a chain of such names (R1). -/
partial def unlet (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if e.isAppOfArity ``value 6 then return ← unlet (e.getArg! 3)
  if let .fvar id := e then
    if let some v := (← id.getDecl).value? then return ← unlet v
  return e

/-- In a carry or range test the top operation wraps on purpose. Its operands are still watched. -/
def inside (first last side other : Expr) : MetaM Expr := do
  let side := side.consumeMData
  let some (_, x, y) := arith? side | return side
  let x' ← if x == other then pure x else watch first last x
  let y' ← if y == other || isNumeral y then pure y else watch first last y
  return side.replace fun s => if s == x then some x' else if s == y then some y' else none

/-- The author's term again, without the watches of this file, for a note that quotes a part of it (R1). -/
def authored (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun s => do
    if s.isAppOfArity ``value 6 then return .done (s.getArg! 3)
    if s.isAppOfArity ``cut 4 then return .done (mkApp2 (mkConst ``BitVec.ofNat) (s.getArg! 2) (s.getArg! 3))
    if s.isAppOfArity ``Eq 3 && (s.getArg! 1).isAppOfArity ``decided 6 then
      let w := (s.getArg! 1).getArg! 2
      if w.isAppOfArity ``Decidable.decide 2 then return .done (w.getArg! 0)
    return .continue)

/-- The written operand below brackets. -/
partial def written (s : Syntax) : Syntax :=
  if s.isOfKind ``Parser.Term.paren then written s[1]
  else s

@[term_elab order] def elabOrder : TermElab := fun stx type? => do
  let (first, last) := spot stx
  let rel : Ident := ⟨now stx[3]⟩
  let l ← liftMacroM (whole stx[4])
  let r ← liftMacroM (whole stx[5])
  settled stx type? (do elabTerm (← `(binrel% $rel $l $r)) none) fun e => do
  let #[type, inst, a, b] := e.getAppArgs | return e
  unless ← isWord type do return e
  let a ← unlet a
  let b ← unlet b
  if isTest a b || isTest b a then
    -- A range test with written numbers is skipped. Its place is named, whatever the sample inputs (NW-1).
    let s := written (if isTest a b then stx[4] else stx[5])
    let head := s!"FOUND\t-\tskip\t{stx[1].isNatLit?.getD 0}\t{stx[2].isNatLit?.getD 0}\t"
    if s.isOfKind `«term_-_» then
      let span (x : Syntax) := s!"{(x.getPos?.map (·.byteIdx)).getD 0}\t{(x.getTailPos?.map (·.byteIdx)).getD 0}"
      IO.println s!"{head}\t{span s[0]}\t{span s[2]}"
    else if let some (``HSub.hSub, x, c) := arith? (if isTest a b then a else b) then
      -- `x - c` named by a `let`: the place of the comparison, with the parts as Lean shows them.
      let shown (e : Expr) : TermElabM String := do
        return (toString (← ppExpr (← authored e))).replace "\n" " "
      IO.println s!"{head}\t-1\t{← shown x}\t-1\t{← shown c}"
    return mkAppN e.getAppFn #[type, inst, ← inside first last a b, ← inside first last b a]
  if !(isArith a || isArith b) then return e
  let x ← exact false a
  let y ← exact false b
  let words ← mkAppOptM ``Decidable.decide
    #[mkAppN e.getAppFn #[type, inst, ← watch first last a, ← watch first last b], none]
  let numbers ← mkAppOptM ``Decidable.decide #[← mkAppM e.getAppFn.constName! #[x, y], none]
  mkEq (← mkAppM ``decided #[first, last, words, numbers, x, y]) (mkConst ``Bool.true)

def ends (s : Syntax) : TSyntax `num × TSyntax `num :=
  let nat (p : Option String.Pos.Raw) := Syntax.mkNatLit ((p.map (·.byteIdx)).getD 0)
  (nat s.getPos?, nat s.getTailPos?)

/-! Sample inputs. All arrays of one call have the same length, except tables of a declared size. -/

/-- `own` holds the model's own numbers and `size` the common length. -/
structure Setting where
  own : Array Nat
  size : Nat := 0

class Sample (α : Type) where
  draw : Setting → StateM Nat α
  text : α → String

def below (n : Nat) : StateM Nat Nat := do
  let s := ((← get) * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  set s
  return s / 2 ^ 33 % n

/-- Small numbers, both ends of each reading, and the neighbours of the model's own numbers. -/
def word (w : Nat) (own : Array Nat) : StateM Nat Nat := do
  let half := 2 ^ (w - 1)
  let fixed := #[0, 1, 2, 3, 5, half - 1, half, half + 1, 2 * half - 2, 2 * half - 1]
  let i ← below 15
  if h : i < fixed.size then return fixed[i]
  if i < 12 || own.isEmpty then return (← below (2 ^ 30)) * 1152921504606847 % 2 ^ w
  return own[← below own.size]! + (← below 3) - 1

instance {w : Nat} : Sample (BitVec w) :=
  ⟨fun s => return BitVec.ofNat w (← word w s.own), fun x => toString x.toNat⟩
/-- A model takes a `Nat` only as the number of elements to write. -/
instance : Sample Nat := ⟨fun s => return s.size, toString⟩

/-- A long list repeats one element, so that the example can be written down. -/
def elements {α : Type} [Sample α] (s : Setting) (size : Nat) : StateM Nat (List α) := do
  if size > 4 || (← below 3) == 0 then return List.replicate size (← Sample.draw s)
  (List.replicate size ()).mapM fun _ => Sample.draw s

def listed {α : Type} [Sample α] (xs : List α) : String :=
  match xs with
  | x :: _ => if xs.length > 4 then s!"[{Sample.text x}, repeated {xs.length} times]"
    else s!"[{", ".intercalate (xs.map Sample.text)}]"
  | [] => "[]"

/-- Only a finished result counts. An argument without samples is an error, never silence. -/
class Final (α : Type) where
instance {w : Nat} : Final (BitVec w) := ⟨⟩
instance : Final Nat := ⟨⟩
instance : Final Bool := ⟨⟩
instance {α : Type} [Final α] : Final (List α) := ⟨⟩
instance {α : Type} [Final α] : Final (Option α) := ⟨⟩
instance {α β : Type} [Final α] [Final β] : Final (α × β) := ⟨⟩

/-- Evaluate now, so that a note shows the input that was set just before. -/
unsafe def forceImpl {α : Type u} (x : Unit → α) : IO Unit := do
  if (ptrAddrUnsafe (x ())).toNat == 1 then input.modify (· ++ " ")
@[implemented_by forceImpl, noinline] opaque force {α : Type u} (x : Unit → α) : IO Unit

/-- `sizes` has one entry for each array argument, with the size of a table. -/
class Run (α : Type) where
  run : (Unit → α) → (names : List String) → Setting → (sizes : List (Option Nat)) →
    (shown : Array String) → StateT Nat IO Unit

def step {σ : Type} (x : StateM Nat σ) : StateT Nat IO σ := do
  let (x, seed) := x.run (← get)
  set seed
  return x

instance (priority := low) {α : Type} [Final α] : Run α :=
  ⟨fun x _ _ _ shown => do input.set (", ".intercalate shown.toList); force x⟩
instance {α β : Type} [Sample α] [Run β] : Run (α → β) := ⟨fun f names s sizes shown => do
  let x ← step (Sample.draw s)
  Run.run (fun _ => f () x) names.tail s sizes (shown.push s!"{names.headD "input"} = {Sample.text x}")⟩
instance {α β : Type} [Sample α] [Run β] : Run (List α → β) := ⟨fun f names s sizes shown => do
  let xs ← step (elements s ((sizes.headD none).getD s.size))
  Run.run (fun _ => f () xs) names.tail s sizes.tail (shown.push s!"{names.headD "input"} = {listed xs}")⟩
/-- An overlapping source is a list of old values and of places in the destination. -/
instance {w : Nat} {γ : List (BitVec w) → Type} [∀ xs, Final (γ xs)] :
    Run ((xs : List (BitVec w)) → List (BitVec w ⊕ Fin xs.length) → γ xs) := ⟨fun f _ s _ _ => do
  let xs ← step (elements s s.size)
  let ys ← step (elements s s.size)
  input.set s!"first array = {listed xs}, second array = {listed ys}, no overlap"
  force (fun _ => f () xs (ys.map .inl))⟩

/-- Print every place of one model with its shortest example. -/
def report {α : Type} [Run α] (model : String) (names : List String) (own : Array Nat)
    (sizes : List (Option Nat)) (count : Nat) (f : Unit → α) : IO Unit := do
  found.set {}
  let mut seed := 12345
  for _ in [0:count] do
    let one := do
      let size := #[0, 1, 1, 2, 2, 2, 3, 3, 4, 8, 33][← step (below 11)]!
      Run.run f names { own, size } sizes #[]
    seed := (← one.run seed).2
  for (_, _, line) in (← found.get).toList do IO.println s!"FOUND\t{model}\t{line}"
  IO.println s!"DONE\t{model}\t{count}"

/-- `wraps_report f [numbers] [sizes] count` names the inputs as the model does. Size 0 is none. -/
elab "wraps_report " f:ident "[" own:num,* "]" "[" sizes:num,* "]" count:num : command => do
  let name ← Command.liftCoreM (realizeGlobalConstNoOverloadWithInfo f)
  let type := (← getConstInfo name).type
  let names ← Command.liftTermElabM <| forallTelescope type fun xs _ => xs.toList.mapM fun x => do
    let user ← x.fvarId!.getUserName
    let n := user.eraseMacroScopes
    return if user.hasMacroScopes || user.isInternal then "input" else n.toString
  Command.elabCommand (← `(command| #eval Wraps.report $(quote f.getId.toString) $(quote names)
    #[$own,*] ([$sizes,*].map fun n => if n = 0 then none else some n) $count (fun _ => $(mkCIdent name))))

@[macro «term_+_»] def add : Macro := fun s => do
  let (i, j) := ends s; `(wraps_arith% $i $j ($(⟨s⟩)))
@[macro «term_-_»] def sub : Macro := fun s => do
  let (i, j) := ends s; `(wraps_arith% $i $j ($(⟨s⟩)))
@[macro «term_*_»] def mul : Macro := fun s => do
  let (i, j) := ends s; `(wraps_arith% $i $j ($(⟨s⟩)))
@[macro «term_<_»] def lt : Macro := fun s => do
  let (i, j) := ends s; `(wraps_order% $i $j LT.lt $(⟨s[0]⟩) $(⟨s[2]⟩))
@[macro «term_≤_»] def le : Macro := fun s => do
  let (i, j) := ends s; `(wraps_order% $i $j LE.le $(⟨s[0]⟩) $(⟨s[2]⟩))
@[macro «term_>_»] def gt : Macro := fun s => do
  let (i, j) := ends s; `(wraps_order% $i $j GT.gt $(⟨s[0]⟩) $(⟨s[2]⟩))
@[macro «term_≥_»] def ge : Macro := fun s => do
  let (i, j) := ends s; `(wraps_order% $i $j GE.ge $(⟨s[0]⟩) $(⟨s[2]⟩))
@[macro «term_^_»] def pow : Macro := fun s => do
  let (i, j) := ends s; `(wraps_arith% $i $j ($(⟨s⟩)))

/-- Operations that the author wrote by name. Other functions with such a name pass unchanged. -/
def named : List String := ["add", "sub", "mul", "hAdd", "hSub", "hMul", "ofNat", "sum"]

partial def lastName (s : Syntax) : String :=
  if s.isIdent then match s.getId.eraseMacroScopes with | .str _ n => n | _ => ""
  else if s.isOfKind ``Parser.Term.proj then lastName s[2]
  else if s.isOfKind ``Parser.Term.dotIdent then lastName s[1]
  else ""

@[macro Lean.Parser.Term.app] def call : Macro := fun s => do
  unless named.contains (lastName s[0]) do Macro.throwUnsupported
  let (i, j) := ends s; `(wraps_arith% $i $j $(⟨s⟩))
@[macro Lean.Parser.Term.proj] def proj : Macro := fun s => do
  unless lastName s == "sum" do Macro.throwUnsupported
  let (i, j) := ends s; `(wraps_arith% $i $j $(⟨s⟩))
/-- `xs.sum`, and an operator that is itself an argument, as in `xs.foldl HAdd.hAdd 0`. -/
@[macro ident] def ident : Macro := fun s => do
  let n := lastName s
  unless named.contains n do Macro.throwUnsupported
  let (i, j) := ends s
  if n == "sum" then return ← `(wraps_arith% $i $j $(⟨s⟩))
  let known := [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``Add.add, ``Sub.sub, ``Mul.mul,
    ``BitVec.add, ``BitVec.sub, ``BitVec.mul]
  unless (← Macro.resolveGlobalName s.getId).any (fun (c, rest) => known.contains c && rest.isEmpty) do
    Macro.throwUnsupported
  `(fun x y => wraps_arith% $i $j ($(⟨s⟩) x y))

/-- In a pattern `n + 1` is not arithmetic. Give it to Lean as it is. -/
partial def plain (inPattern : Bool) (s : Syntax) : MacroM Syntax := do
  match s with
  | .node info kind args =>
    if kind == ``Lean.Parser.Term.matchAlt then
      return .node info kind #[args[0]!, ← plain true args[1]!, args[2]!, ← plain inPattern args[3]!]
    if inPattern && kind == `«term_+_» then
      return ← `(binop% HAdd.hAdd $(⟨← plain true args[0]!⟩) $(⟨← plain true args[2]!⟩))
    return .node info kind (← args.mapM (plain inPattern))
  | _ => return s

@[macro Lean.Parser.Command.declaration] def declaration : Macro := fun s => do
  let t ← plain false s
  if t == s then Macro.throwUnsupported
  return t

end Wraps
