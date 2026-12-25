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

/-- One run on one input: how often each place was computed, and whether a number was already cut. -/
structure Course where
  visits : Std.HashMap (Nat × Nat) Nat := {}
  cut : Bool := false
  /-- The places that got their example in this run. -/
  fresh : List (String × Nat × Nat) := []
instance : Inhabited Course := ⟨{}⟩
unsafe def courseImpl : IO.Ref Course := unsafeBaseIO (IO.mkRef {})
@[implemented_by courseImpl] opaque course : IO.Ref Course

/-- Count one computation of a place. -/
unsafe def visitImpl {α : Type} [Inhabited α] (at_ : Site) (cut : Bool) (v : α) : α :=
  match unsafeIO (course.modify fun c =>
    { c with visits := c.visits.alter (at_.first, at_.last) (some <| ·.getD 0 + 1), cut := c.cut || cut }) with
  | .ok _ => v
  | .error e => panic! toString e
@[implemented_by visitImpl, noinline, never_extract]
opaque visit {α : Type} [Inhabited α] (at_ : Site) (cut : Bool) (v : α) : α

/-- Keep the shortest example of each place. A "value" ends with "step" if its exact number need not be that of the
whole result: an operand was cut before, or the place is computed again for the same input (`steps`). -/
unsafe def noteImpl {α : Type} [Inhabited α] (at_ : Site) (kind : String) (facts : Unit → Array String)
    (v : α) : α :=
  match unsafeIO (do
    let shown ← input.get
    let old := (← found.get)[(kind, at_.first, at_.last)]?
    if old.all (shown.length < ·.1) then
      let line := "\t".intercalate ([kind, toString at_.first, toString at_.last, shown] ++ (facts ()).toList)
      let step := if kind == "value" && (← course.get).cut then "\tstep" else ""
      course.modify fun c => { c with fresh := (kind, at_.first, at_.last) :: c.fresh }
      found.modify (·.insert (kind, at_.first, at_.last) (shown.length, line ++ step))) with
  | .ok _ => v
  | .error e => panic! toString e
@[implemented_by noteImpl, noinline, never_extract]
opaque note {α : Type} [Inhabited α] (at_ : Site) (kind : String) (facts : Unit → Array String) (v : α) : α

/-- After a run: an example of a place that was computed more than once shows one step only. -/
def steps : IO Unit := do
  let c ← course.get
  for (kind, first, last) in c.fresh do
    if kind == "value" && c.visits.getD (first, last) 0 > 1 then
      found.modify (·.modify (kind, first, last) fun (n, line) =>
        (n, if line.endsWith "\tstep" then line else line ++ "\tstep"))

/-- Wrong as an unsigned number and also as a signed one. -/
@[noinline] def value {w : Nat} (first last : Nat) (v : BitVec w) (unsigned signed : Int) : BitVec w :=
  visit ⟨first, last⟩ (unsigned != v.toNat) <|
  if (unsigned < 0 || unsigned ≥ 2 ^ w) && (2 * signed < -(2 ^ w) || 2 * signed ≥ 2 ^ w) then
    note ⟨first, last⟩ "value" (fun _ => #[toString unsigned, toString v.toNat, toString w]) v
  else v

@[noinline] def decided (first last : Nat) (words exact : Bool) (l r : Int) : Bool :=
  if words == exact then words else
    note ⟨first, last⟩ "decide" (fun _ => #[toString words, toString exact, toString l, toString r]) words

@[noinline] def cut (first last w n : Nat) : BitVec w :=
  if n < 2 ^ w then BitVec.ofNat w n else visit ⟨first, last⟩ true <|
    note ⟨first, last⟩ "cut" (fun _ => #[toString n, toString (n % 2 ^ w), toString w]) (BitVec.ofNat w n)

/-- Hint A: on words `<` and `≥` read unsigned numbers, so `x < 0` is never true and `x ≥ 0` always. -/
-- Hint A stands beside the test, not in its place: `v` is the test as the rest of the rules read it, so that a
-- wrap inside it is still compared with exact numbers (RV-15, D3911).
@[noinline] def zero (first last : Nat) (answer : Bool) (word lf ll rf rl : Nat) (v : Bool) : Bool :=
  note ⟨first, last⟩ "zero" (fun _ => #[toString answer, toString word, toString lf, toString ll, toString rf,
    toString rl]) v

/-- Hint B: a subtraction on natural numbers stops at 0. A proof sees `a - b` (`floor_eq`). -/
def floorImpl (first last a b : Nat) : Nat :=
  if a < b then note ⟨first, last⟩ "floor" (fun _ => #[toString ((a : Int) - b)]) (a - b) else a - b
@[implemented_by floorImpl] def floor (first last a b : Nat) : Nat := a - b
@[simp] theorem floor_eq (first last a b : Nat) : floor first last a b = a - b := rfl

/-- How a hint shows a default element. -/
class Shown (α : Type) where
  text : α → String
instance {w : Nat} : Shown (BitVec w) := ⟨fun x => toString x.toNat⟩
instance : Shown Nat := ⟨toString⟩
instance : Shown Int := ⟨toString⟩

/-- Hint C: the model takes its own default for an element that does not exist. -/
def missedImpl {α : Type} [Shown α] (first last : Nat) (o : Option α) (d : α) : α :=
  match o with
  | some x => x
  | none => @note α ⟨d⟩ ⟨first, last⟩ "default" (fun _ => #[Shown.text d]) d
@[implemented_by missedImpl] def missed {α : Type} [Shown α] (first last : Nat) (o : Option α) (d : α) : α :=
  o.getD d

syntax (name := arith) "wraps_arith% " num num term:max : term
/-- The same in a definition that carries a proof: words only, no hint B, so that the proof sees `a - b`. -/
syntax (name := plainword) "wraps_word% " num num term:max : term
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

partial def isZero (e : Expr) : Bool :=
  match e.consumeMData.getAppFnArgs with
  | (``OfNat.ofNat, #[_, n, _]) => n.rawNatLit? == some 0 || n.nat? == some 0
  | (``BitVec.ofNat, #[_, n]) => n.rawNatLit? == some 0 || n.nat? == some 0 || isZero n
  | (``cut, #[_, _, _, n]) => n.rawNatLit? == some 0 || n.nat? == some 0 || isZero n
  | _ => false

def isNat (type : Expr) : MetaM Bool := return (← whnfR type).isConstOf ``Nat

/-- The place of a piece of the author's text. -/
def place (x : Syntax) : Expr × Expr :=
  (mkNatLit ((x.getPos?.map (·.byteIdx)).getD 0), mkNatLit ((x.getTailPos?.map (·.byteIdx)).getD 0))

/-- Every written `a - b` of a tree on natural numbers, watched where it stops at 0 (hint B), each at its own
place: the syntax `s` is read together with the tree. Where the two part, only the top is watched. -/
partial def floors (s : Syntax) (first last : Expr) (e : Expr) : MetaM Expr := do
  let s := if s.isOfKind ``Parser.Term.paren then s[1] else s
  let e := e.consumeMData
  unless (e.isAppOfArity ``HSub.hSub 6 || e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HMul.hMul 6)
      && e.getAppArgs[0]!.isConstOf ``Nat do return e
  let args := e.getAppArgs
  let same := (e.isAppOf ``HSub.hSub && s.isOfKind `«term_-_») || (e.isAppOf ``HAdd.hAdd && s.isOfKind `«term_+_»)
    || (e.isAppOf ``HMul.hMul && s.isOfKind `«term_*_»)
  let (a, b) ← if same then do
      let inner (x : Syntax) := if x.isOfKind ``Parser.Term.paren then x[1] else x
      let ((af, al), (bf, bl)) := (place (inner s[0]), place (inner s[2]))
      pure (← floors s[0] af al args[4]!, ← floors s[2] bf bl args[5]!)
    else pure (args[4]!, args[5]!)
  if e.isAppOf ``HSub.hSub then return ← mkAppM ``floor #[first, last, a, b]
  return mkAppN e.getAppFn (args[0...4] ++ #[a, b])

/-- `xs.getD i d`, `xs[i]?.getD d` and `xs[i]!` with the model's default for a missing element (hint C). -/
def defaulted? (first last : Expr) (e : Expr) : MetaM (Option Expr) := do
  try
    match e.getAppFnArgs with
    | (``Option.getD, #[_, o, d]) =>
      unless o.consumeMData.isAppOf ``GetElem?.getElem? do return none
      return some (← mkAppM ``missed #[first, last, o, d])
    | (``List.getD, #[_, xs, i, d]) | (``Array.getD, #[_, xs, i, d]) =>
      return some (← mkAppM ``missed #[first, last, ← mkAppM ``GetElem?.getElem? #[xs, i], d])
    | (``GetElem?.getElem!, args) =>
      let #[coll, idx, elem, valid, inst, _, xs, i] := args | return none
      unless idx.isConstOf ``Nat do return none
      let o ← mkAppOptM ``GetElem?.getElem? #[coll, idx, elem, valid, inst, xs, i]
      return some (← mkAppM ``missed #[first, last, o, ← mkAppOptM ``Inhabited.default #[elem, none]])
    | _ => return none
  catch _ => return none

/-- The number `c` of a written `-c`. -/
def negated? (e : Expr) : Option Expr :=
  match e.consumeMData.getAppFnArgs with
  | (``Neg.neg, #[_, _, x]) => match x.consumeMData.getAppFnArgs with
    | (``OfNat.ofNat, #[_, n, _]) => some n
    | _ => none
  | _ => none

def total {w : Nat} (signed : Bool) (xs : List (BitVec w)) : Int :=
  xs.foldl (fun s x => s + if signed then x.toInt else Int.ofNat x.toNat) 0

/-- `x ^ n` for a word `x` and an exponent that depends on the input. -/
def openPower? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let (``HPow.hPow, #[_, _, _, _, a, n]) := e.consumeMData.getAppFnArgs | return none
  if isArith e then return none
  return if (← isWord (← inferType e)) && (← isNat (← inferType n)) then some (a, n) else none

/-- The largest exponent for which a power is computed exactly. -/
def largest : Nat := 1024

def power (a : Int) (n : Nat) : Int := if n ≤ largest then a ^ n else 0

def within (ns : List Nat) : Bool := ns.all (· ≤ largest)

/-- `value` for a tree with such powers. A sample with a larger exponent is not compared. -/
def valueIf {w : Nat} (ok : Bool) (first last : Nat) (v : BitVec w) (unsigned signed : Unit → Int) : BitVec w :=
  if ok then value first last v (unsigned ()) (signed ()) else v

/-- The exponents of these powers in a `+ - * ^` tree. -/
partial def exponents (e : Expr) : MetaM (List Expr) := do
  let e := e.consumeMData
  if let some (a, n) ← openPower? e then return n :: (← exponents a)
  if let some (op, a, b) := arith? e then
    return (← exponents a) ++ (← if op == ``HPow.hPow then pure [] else exponents b)
  if let (``Neg.neg, #[_, _, a]) := e.getAppFnArgs then return ← exponents a
  return []

/-- The exact number of a `+ - * ^` tree. `signed` says how its leaves are read. With `powers` it goes into
`x ^ n` for any `n`; then the caller has to use `exponents`. -/
partial def exact (signed : Bool) (e : Expr) (powers : Bool := false) : MetaM Expr := do
  let e := e.consumeMData
  if powers then
    if let some (a, n) ← openPower? e then return ← mkAppM ``power #[← exact signed a true, n]
  if let some (op, a, b) := arith? e then
    -- `x + -1` means `x - 1`, also where `-1` is the word of all ones.
    if op == ``HAdd.hAdd then
      if let some c := negated? b then return ← mkAppM ``HSub.hSub #[← exact signed a powers, ← mkAppM ``Int.ofNat #[c]]
      if let some c := negated? a then return ← mkAppM ``HSub.hSub #[← exact signed b powers, ← mkAppM ``Int.ofNat #[c]]
    return ← mkAppM op #[← exact signed a powers, ← if op == ``HPow.hPow then pure b else exact signed b powers]
  match e.getAppFnArgs with
  | (``Neg.neg, #[_, _, a]) =>
    -- `-1` on its own is the usual way to write the word of all ones.
    if signed || !isNumeral a then return ← mkAppM ``Neg.neg #[← exact signed a powers]
  | (``OfNat.ofNat, #[_, n, _]) => return ← mkAppM ``Int.ofNat #[n]
  | (``List.sum, #[_, _, _, xs]) => return ← mkAppM ``total #[toExpr signed, xs]
  | _ => pure ()
  if signed then mkAppM ``BitVec.toInt #[e] else mkAppM ``Int.ofNat #[← mkAppM ``BitVec.toNat #[e]]

/-- Watch the largest `+ - * ^` trees, also below division and the bit operators. -/
partial def watch (first last : Expr) (e : Expr) (nat : Bool := true) (src : Syntax := .missing) : MetaM Expr := do
  let e := e.consumeMData
  if let some d ← defaulted? first last e then return d
  if isArith e || e.isAppOfArity ``List.sum 4 || (← openPower? e).isSome then
    let type ← inferType e
    if ← isNat type then return ← if nat then floors src first last e else pure e
    unless ← isWord type do return e
    let ns ← exponents e
    unless ns.isEmpty do
      let later (x : Expr) := Expr.lam `_ (mkConst ``Unit) x .default
      return ← mkAppM ``valueIf #[← mkAppM ``within #[← mkListLit (mkConst ``Nat) ns], first, last, e,
        later (← exact false e true), later (← exact true e true)]
    return ← mkAppM ``value #[first, last, e, ← exact false e, ← exact true e]
  if let (``BitVec.ofNat, #[w, n]) := e.getAppFnArgs then
    return ← mkAppM ``cut #[first, last, w, n]
  if [``HAnd.hAnd, ``HOr.hOr, ``HXor.hXor, ``HDiv.hDiv, ``HMod.hMod].any (e.isAppOfArity · 6) then
    let args := e.getAppArgs
    return mkAppN e.getAppFn (args[0...4] ++ #[← watch first last args[4]! nat, ← watch first last args[5]! nat])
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

def arithWith (nat : Bool) : TermElab := fun stx type? => do
  let (first, last) := spot stx
  let s := now stx[3]
  -- A call and a name go to Lean's own elaborator. A macro below would send them back here.
  let term := if s.isOfKind ``Parser.Term.app then elabApp s type?
    else if s.isOfKind ``Parser.Term.proj then elabProj s type?
    else if s.isIdent then elabIdent s type?
    else if s.isOfKind `«term__[_]_!» then do
      -- `xs[i]!` as Lean's own macro writes it. Its parts: xs, (no space), [, i, ], (no space), !.
      let args := s.getArgs
      let k := (args.findIdx? (·.isToken "[")).getD 2
      elabTerm (← `(getElem! $(⟨args[0]!⟩) $(⟨args[k + 1]!⟩))) type?
    else do elabTerm (← liftMacroM (whole s)) type?
  settled stx type? term fun e => watch first last e nat s

@[term_elab arith] def elabArith : TermElab := arithWith true
@[term_elab plainword] def elabWord : TermElab := arithWith false

/-- `a + b < a` asks for a carry and `x - 48 ≤ 9` for a range. Both rely on wrapping. -/
def isTest (side other : Expr) : Bool :=
  match arith? side with
  | some (``HAdd.hAdd, a, b) => a == other || b == other
  | some (``HSub.hSub, _, b) => isNumeral b && isNumeral other
  | _ => false

/-- A name that a `let` gave a value stands here for that value, without its own watch, also
through a chain of such names. -/
partial def unlet (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if e.isAppOfArity ``value 6 then return ← unlet (e.getArg! 3)
  if e.isAppOfArity ``valueIf 7 then return ← unlet (e.getArg! 4)
  if let .fvar id := e then
    if let some v := (← id.getDecl).value? then return ← unlet v
  return e

/-- The author's term again, without the watches of this file, for a note that quotes a part of it (R1). -/
def authored (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun s => do
    if s.isAppOfArity ``value 6 then return .done (s.getArg! 3)
    if s.isAppOfArity ``valueIf 7 then return .done (s.getArg! 4)
    if s.isAppOfArity ``cut 4 then return .done (mkApp2 (mkConst ``BitVec.ofNat) (s.getArg! 2) (s.getArg! 3))
    if s.isAppOfArity ``Eq 3 && (s.getArg! 1).isAppOfArity ``decided 6 then
      let w := (s.getArg! 1).getArg! 2
      if w.isAppOfArity ``Decidable.decide 2 then return .done (w.getArg! 0)
    if s.isAppOfArity ``floor 4 then return .done (← mkAppM ``HSub.hSub #[s.getArg! 2, s.getArg! 3])
    if s.isAppOfArity ``missed 6 then return .done (← mkAppM ``Option.getD #[s.getArg! 4, s.getArg! 5])
    if s.isAppOfArity ``Eq 3 && (s.getArg! 1).isAppOfArity ``zero 9 then
      let v := (s.getArg! 1).getArg! 8
      if v.isAppOfArity ``Decidable.decide 2 then return .done (v.getArg! 0)
    return .continue)

/-- The written operand below brackets and the words-only form of a definition with a proof. -/
partial def written (s : Syntax) : Syntax :=
  if s.isOfKind ``Parser.Term.paren then written s[1]
  else if s.isOfKind ``plainword then written s[3]
  else s

/-- Where a written `a + b` or `a - b` has its two operands. Otherwise both are the place of the test. -/
partial def operands (s : Syntax) (first last : Expr) : (Expr × Expr) × (Expr × Expr) :=
  let s := written s
  if s.isOfKind `«term_+_» || s.isOfKind `«term_-_» then (place s[0], place s[2])
  else ((first, last), (first, last))

/-- In a carry or range test the top operation wraps on purpose. Its operands are still watched, each
at its own place, so that a note shows the operand that its numbers belong to. -/
def inside (places : (Expr × Expr) × (Expr × Expr)) (side other : Expr) : MetaM Expr := do
  let side := side.consumeMData
  let some (_, x, y) := arith? side | return side
  let ((xf, xl), (yf, yl)) := places
  let x' ← if x == other then pure x else watch xf xl x
  let y' ← if y == other || isNumeral y then pure y else watch yf yl y
  return side.replace fun s => if s == x then some x' else if s == y then some y' else none

@[term_elab order] def elabOrder : TermElab := fun stx type? => do
  let (first, last) := spot stx
  let rel : Ident := ⟨now stx[3]⟩
  let l ← liftMacroM (whole stx[4])
  let r ← liftMacroM (whole stx[5])
  settled stx type? (do elabTerm (← `(binrel% $rel $l $r)) none) fun e => do
  let #[type, inst, a, b] := e.getAppArgs | return e
  unless ← isWord type do return e
  let rel := e.getAppFn.constName!
  -- `0#64` and a watched `0` count as 0 too.
  let za := isZero (← instantiateMVars (← unlet a))
  let zb := isZero (← instantiateMVars (← unlet b))
  let rest : TermElabM Expr := do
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
      return mkAppN e.getAppFn #[type, inst, ← inside (operands stx[4] first last) a b,
        ← inside (operands stx[5] first last) b a]
    if !(isArith a || isArith b) then return e
    let x ← exact false a
    let y ← exact false b
    let words ← mkAppOptM ``Decidable.decide
      #[mkAppN e.getAppFn #[type, inst, ← watch first last a, ← watch first last b], none]
    let numbers ← mkAppOptM ``Decidable.decide #[← mkAppM e.getAppFn.constName! #[x, y], none]
    mkEq (← mkAppM ``decided #[first, last, words, numbers, x, y]) (mkConst ``Bool.true)
  let test ← rest
  unless ((rel == ``LT.lt || rel == ``GE.ge) && zb) || ((rel == ``GT.gt || rel == ``LE.le) && za) do return test
  let ((lf, ll), (rf, rl)) := (place stx[4], place stx[5])
  let word := mkNatLit (if zb then 1 else 0)
  let v ← mkAppOptM ``Decidable.decide #[test, none]
  mkEq (← mkAppM ``zero #[first, last, toExpr (rel == ``GE.ge || rel == ``LE.le), word, lf, ll, rf, rl, v])
    (mkConst ``Bool.true)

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

/-- wraps.py sets this to true for another run when the model cannot be evaluated on large numbers, such as
`x ^ n.toNat`, which takes `n` steps. -/
def small : Bool := false

/-- Small numbers, both ends of each reading, and the neighbours of the model's own numbers. -/
def anyWord (w : Nat) (own : Array Nat) : StateM Nat Nat := do
  let half := 2 ^ (w - 1)
  let fixed := #[0, 1, 2, 3, 5, half - 1, half, half + 1, 2 * half - 2, 2 * half - 1]
  let i ← below 15
  if h : i < fixed.size then return fixed[i]
  if i < 12 || own.isEmpty then return (← below (2 ^ 30)) * 1152921504606847 % 2 ^ w
  return own[← below own.size]! + (← below 3) - 1

def word (w : Nat) (own : Array Nat) : StateM Nat Nat := do
  let x ← anyWord w own
  return if small then x % 1024 else x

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
    course.set {}
    seed := (← one.run seed).2
    steps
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
def named : List String := ["add", "sub", "mul", "hAdd", "hSub", "hMul", "ofNat", "sum", "getD"]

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

/-- In `termination_by` and `decreasing_by` nothing is watched: a proof there must see plain numbers. -/
partial def bare (s : Syntax) : MacroM Syntax := do
  match s with
  | .node info kind args =>
    let args ← args.mapM bare
    if kind == `«term_+_» then return ← `(binop% HAdd.hAdd $(⟨args[0]!⟩) $(⟨args[2]!⟩))
    if kind == `«term_-_» then return ← `(binop% HSub.hSub $(⟨args[0]!⟩) $(⟨args[2]!⟩))
    if kind == `«term_*_» then return ← `(binop% HMul.hMul $(⟨args[0]!⟩) $(⟨args[2]!⟩))
    return .node info kind args
  | _ => return s

/-- In a pattern `n + 1` is not arithmetic. Give it to Lean as it is. -/
partial def plain (inPattern : Bool) (word : Bool) (s : Syntax) : MacroM Syntax := do
  match s with
  | .node info kind args =>
    if kind == ``Lean.Parser.Termination.suffix then return ← bare s
    if kind == ``plainword then return s
    if kind == ``Lean.Parser.Term.matchAlt then
      return .node info kind #[args[0]!, ← plain true word args[1]!, args[2]!, ← plain inPattern word args[3]!]
    if inPattern && kind == `«term_+_» then
      return ← `(binop% HAdd.hAdd $(⟨← plain true word args[0]!⟩) $(⟨← plain true word args[2]!⟩))
    if word && [`«term_+_», `«term_-_», `«term_*_»].contains kind then
      let (i, j) := ends s
      -- The new node has the place of the operand, not of the whole definition (R1 1395).
      return ← withRef s `(wraps_word% $i $j ($(⟨.node info kind (← args.mapM (plain inPattern word))⟩)))
    return .node info kind (← args.mapM (plain inPattern word))
  | _ => return s

/-- A definition that carries a proof: `by`, a dependent `if h :`, `xs[i]'h`, `termination_by` or
`decreasing_by`. Hint B stays out of it, so that its proofs see plain numbers. -/
partial def proves (s : Syntax) : Bool :=
  match s with
  | .node _ kind args =>
    kind == ``Lean.Parser.Term.byTactic || kind == `termDepIfThenElse || kind == `«term__[_]'_» ||
      (kind == ``Lean.Parser.Termination.suffix && args.any (·.getNumArgs > 0)) || args.any proves
  | _ => false

/-- wraps.py sets this to false for a second run when the program does not compile with hint B. -/
def hintB : Bool := true

@[macro Lean.Parser.Command.declaration] def declaration : Macro := fun s => do
  let t ← plain false (proves s || !hintB) s
  if t == s then Macro.throwUnsupported
  return t

/-- `xs[i]!` takes a default for a missing element (hint C). Last, so that the rules above keep `a[i]!`. -/
@[macro «term__[_]_!»] def bang : Macro := fun s => do
  let (i, j) := ends s; `(wraps_arith% $i $j $(⟨s⟩))

end Wraps
