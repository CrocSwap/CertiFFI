/- SPDX-License-Identifier: Apache-2.0 -/
import Lean

/-! Look for an input on which the program and the model differ.

`differ.py` runs this after pass 1 left a goal. The author's file stands after this text, with the tactic `differ` in
place of the proof. The goal is then the statement that the proof needs: value of the program = value of the model, for
all inputs that meet its conditions. The tactic draws inputs, keeps those that meet the conditions, and lets the kernel
compute both sides. It prints an input only if the kernel also proves that the two sides are not equal. It proves nothing
for the author, changes no verdict, and finding no input proves nothing. -/

namespace Differ
open Lean Elab Tactic Meta

/-- A computed value: a number, or a constructor with its data. -/
inductive Val where
  | num (n : Nat)
  | node (name : Name) (args : List Val)
  deriving BEq, Inhabited

partial def Val.json : Val → Json
  | .num n => Json.str (toString n)
  | .node n args => Json.arr (#[Json.str ("." ++ toString n)] ++ (args.map Val.json).toArray)

def kernel (e : Expr) : MetaM Expr := do
  match Kernel.whnf (← getEnv) {} (← instantiateMVars e) with
  | .ok r => return r
  | .error _ => throwError "the kernel does not compute this"

def number (e : Expr) : MetaM Nat := do
  match ← kernel e with
  | .lit (.natVal n) => return n
  | r => if r.isConstOf ``Nat.zero then return 0 else throwError "no number: {r}"

/-- The value of a closed term, computed by the kernel. What does not end in numbers and constructors is an error. -/
partial def value (e : Expr) : MetaM Val := do
  let ty ← whnf (← inferType e)
  if ty.isAppOfArity ``BitVec 1 then return .num (← number (mkApp2 (mkConst ``BitVec.toNat) ty.appArg! e))
  if ty.isConstOf ``Nat then return .num (← number e)
  let r ← kernel e
  let .const c _ := r.getAppFn | throwError "no constructor: {r}"
  let some (.ctorInfo i) := (← getEnv).find? c | throwError "no constructor: {c}"
  let mut out := []
  for a in r.getAppArgs[i.numParams:] do
    unless ← isProof a do
      unless ← isType a do out := out ++ [← value a]
  return .node c out

/-- A proof by computing, if the kernel decides the statement and it is true. -/
def prove? (p : Expr) : MetaM (Option Expr) := do
  let d ← mkDecide p
  if (← kernel d).isConstOf ``Bool.true then
    return some (mkApp3 (mkConst ``of_decide_eq_true) p d.appArg!
      (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)))
  return none

structure Draw where
  seed : Nat
  words : Array Nat
  small : Array Nat
  sizes : Array Nat
  size : Nat := 0

abbrev M := StateT Draw MetaM

def next (n : Nat) : M Nat := do
  let s := ((← get).seed * 6364136223846793005 + 1442695040888963407) % 2^64
  modify ({ · with seed := s })
  return (s >>> 20) % (max n 1)

def pick (xs : Array Nat) : M Nat := return xs.getD (← next xs.size) 0

/-- Edges first: small and large numbers, the numbers in the goal and next to them, and what lies between two of them. -/
def word (w : Nat) : M Nat := do
  match ← next 8 with
  | 0 => return 2^w - 1 - (← next 3)
  | 1 => return 2^(w-1) + (← next 3) - 1
  | 2 => return (← next (2^20)) * (← next (2^20)) * (← next (2^24))
  | 3 => return ← next 4
  | 4 => return 2^(← next w)
  | 5 =>
    let near ← next 2
    let s ← get
    let xs := if near == 0 then s.words else s.small
    let a ← pick xs
    let b ← pick xs
    match ← next 3 with
    | 0 => return a + b
    | 1 => return 2^w + a - b % 2^w
    | _ => return a * b
  | _ => pick (← get).words

/-- A sample of a type: words, numbers, and the constructors of data types. -/
partial def sample (ty : Expr) (depth : Nat := 0) : M Expr := do
  if depth > 40 then throwError "too deep"
  let ty ← whnf ty
  if ty.isAppOfArity ``BitVec 1 then
    let w ← number ty.appArg!
    return mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit ((← word w) % 2^w))
  if ty.isConstOf ``Nat then return mkNatLit (← next 9)
  if ty.isAppOfArity ``Fin 1 then
    let n ← number ty.appArg!
    if n == 0 then throwError "an empty type"
    let v := mkNatLit (← next n)
    let some h ← prove? (← mkAppM ``LT.lt #[v, ty.appArg!]) | throwError "Fin"
    return mkApp3 (mkConst ``Fin.mk) ty.appArg! v h
  if ty.isAppOfArity ``List 1 then
    -- Mostly one length for all lists of an input, because many conditions ask for that.
    let n ← if (← next 4) == 0 then pick (← get).sizes else pure (← get).size
    -- In a long list most elements are 0, so that a reader can check it.
    let rare := n > 16 && (← next 4) != 0
    let xs ← (List.range n).mapM fun _ => do
      let x ← sample ty.appArg! (depth+1)
      if rare && (← next 16) != 0 && x.isAppOfArity ``BitVec.ofNat 2 then return mkApp x.appFn! (mkNatLit 0) else return x
    return ← mkListLit ty.appArg! xs
  if ty.isAppOfArity ``Vector 2 then
    let n ← number ty.appArg!
    if n > 512 then throwError "a long vector"
    let xs ← (List.range n).mapM fun _ => sample ty.appFn!.appArg! (depth+1)
    let arr ← mkAppM ``List.toArray #[← mkListLit ty.appFn!.appArg! xs]
    let some h ← prove? (← mkEq (← mkAppM ``Array.size #[arr]) ty.appArg!) | throwError "Vector"
    return ← mkAppM ``Vector.mk #[arr, h]
  let .const c us := ty.getAppFn | throwError "no samples for {ty}"
  let some (.inductInfo i) := (← getEnv).find? c | throwError "no samples for {ty}"
  let some k := i.ctors.toArray[← next i.ctors.length]? | throwError "an empty type"
  let mut e := mkAppN (mkConst k us) ty.getAppArgs[:i.numParams]
  let mut t ← whnf (← inferType e)
  while t.isForall do
    let d := t.bindingDomain!
    let a ← if ← isProp d then do
        let some h ← prove? d | throwError "a condition of {c}"
        pure h
      else sample d (depth+1)
    e := mkApp e a
    t ← whnf (t.bindingBody!.instantiate1 a)
  return e

partial def literals (e : Expr) : StateM (ExprSet × Std.HashSet Nat) Unit := do
  if (← get).1.contains e then return
  modify fun s => (s.1.insert e, s.2)
  match e with
  | .lit (.natVal n) => modify fun s => (s.1, s.2.insert n)
  | .app f a => literals f; literals a
  | .lam _ d b _ | .forallE _ d b _ => literals d; literals b
  | .letE _ d v b _ => literals d; literals v; literals b
  | .mdata _ b | .proj _ _ b => literals b
  | _ => return

/-- The numbers in the goal and in the definitions of the author and of the generated files that it uses. -/
def numbers (goal : Expr) : MetaM (Array Nat) := do
  let env ← getEnv
  let own (c : Name) := match env.getModuleIdxFor? c with
    | none => true
    | some i => (`CertiFFI.Programs).isPrefixOf env.header.moduleNames[i.toNat]!
  let mut todo := [goal]
  let mut seen : NameSet := {}
  let mut out : ExprSet × Std.HashSet Nat := ({}, {})
  for _ in List.range 200 do
    let x :: rest := todo | break
    todo := rest
    out := (literals x |>.run out).2
    for c in x.getUsedConstants do
      if own c && !seen.contains c then
        seen := seen.insert c
        if let some (.defnInfo d) := env.find? c then todo := d.value :: todo
  let mut ws := #[0, 1]
  for n in (out.2.toArray.qsort (· < ·)).toList.take 2000 do ws := ws ++ #[n, n + 1, n - 1]
  return ws

/-- The lengths that a condition fixes, as in `xs.length = 4`. -/
def fixedSizes (conditions : Array Expr) : MetaM (Array Nat) := do
  let mut out := #[]
  for p in conditions do
    if let some (ty, a, b) := p.eq? then
      if ty.isConstOf ``Nat then
        for x in [a, b] do
          if !x.hasFVar then if let some n ← observing? (number x) then if n ≤ 512 then out := out.push n
  return out

/-- How many low bits of a variable the model gets, if not all. -/
def lowBits (model : Expr) (x : FVarId) : MetaM (Option Nat) := do
  let some e := model.find? fun e => e.isAppOfArity ``BitVec.extractLsb' 4 && e.appArg! == .fvar x | return none
  observing? (number e.appFn!.appArg!)

/-- Both values, if the kernel computes them, they differ, and it also proves that they are not equal. -/
def differs (l r : Expr) : MetaM (Option (Val × Val)) := do
  let a ← value l
  let b ← value r
  if a == b then return none
  let some _ ← prove? (mkNot (← mkEq l r)) | throwError "not decided"
  return some (a, b)

/-- Whether the program's side can rest on the model of another function. In a caller's goal that model stands in place of
the called code. The generated files know nothing of the author's file, so a definition from it, or a function handed over
as an argument, can only come from there. A form that hands over functions of its own counts as well, which is harmless. -/
def usesModels (parts : Array Expr) : MetaM Bool := do
  let env ← getEnv
  for e in parts do
    if e.getUsedConstants.any fun c => env.contains c && (env.getModuleIdxFor? c).isNone then return true
    let todo ← IO.mkRef false
    Meta.forEachExpr e fun x => do
      if let .app _ a := x then
        if (← observing? (do return (← whnf (← inferType a)).isForall)) == some true then todo.set true
    if ← todo.get then return true
  return false

/-- Say what was found. `differ.py` reads this line. -/
def say (fields : List (String × Json)) : IO Unit := do
  IO.println s!"\nDIFFER\t{(Json.mkObj fields).compress}"
  (← IO.getStdout).flush

def look (g : MVarId) (count ms : Nat) : TacticM Unit := g.withContext do
  let owner := Json.str (toString ((← Term.getDeclName?).getD .anonymous))
  let goal ← instantiateMVars (← g.getType)
  let some (_, l, r) := goal.eq? | say [("name", owner), ("skipped", "no equation")]
  let vars := (← getLCtx).decls.toList.filterMap id |>.filter fun d =>
    !d.isImplementationDetail && !d.isAuxDecl
  let conditions ← vars.toArray.filterMapM fun d => do
    let t ← instantiateMVars d.type
    return if ← isProp t then some t else none
  if goal.hasMVar || conditions.any (·.hasMVar) then say [("name", owner), ("skipped", "an open value")]; return
  let calls := toJson (← usesModels (conditions.push l))
  let words ← numbers goal
  let fixed ← fixedSizes conditions
  let sizes := fixed ++ #[2, 0, 1, 3, 4, 8] ++ fixed
  let mut st : Draw := { seed := 7, words, small := words.filter (· < 2^16), sizes }
  let start ← IO.monoMsNow
  let mut tried := 0
  let mut dropped := 0
  let mut why := ""
  for i in List.range count do
    if (← IO.monoMsNow) - start > ms then break
    -- A seed for each round, because a round that fails leaves the state as it was.
    st := { st with size := sizes[i % sizes.size]!, seed := (i + 7) * 11400714819323198485 % 2^64 }
    try
      let mut fs : Array Expr := #[]
      let mut vs : Array Expr := #[]
      let mut fits := true
      for d in vars do
        let ty := (← instantiateMVars d.type).replaceFVars fs vs
        if ← isProp ty then
          let some h ← prove? ty | fits := false; break
          vs := vs.push h
        else
          let (v, s) ← (sample ty).run st
          st := s
          vs := vs.push v
        fs := fs.push d.toExpr
      unless fits do dropped := dropped + 1; continue
      let found ← differs (l.replaceFVars fs vs) (r.replaceFVars fs vs)
      tried := tried + 1
      let some first := found | continue
      -- Smaller numbers are easier to check by hand. Words only: another list could break a condition.
      let mut best := first
      for k in List.range vs.size do
        let v := vs[k]!
        if v.isAppOfArity ``BitVec.ofNat 2 && conditions.all (!·.containsFVar fs[k]!.fvarId!) then
          let n ← number v.appArg!
          for m in [0, 1, 2, 10, 100, n % 2^8, n % 2^16, n % 2^32] do
            if m < n then
              let smaller := vs.set! k (mkApp v.appFn! (mkNatLit m))
              if let some (some b) ← observing? (differs (l.replaceFVars fs smaller) (r.replaceFVars fs smaller)) then
                vs := smaller
                best := b
                break
      let mut inputs := #[]
      for d in vars, f in fs, v in vs do
        unless ← isProof v do
          let low := match ← lowBits r f.fvarId! with | some n => toJson n | none => .null
          inputs := inputs.push (Json.mkObj [("name", toString d.userName.eraseMacroScopes),
            ("given", toJson (!d.userName.hasMacroScopes)), ("value", (← value v).json), ("low", low)])
      say [("name", owner), ("found", true), ("calls", calls), ("tried", toJson tried), ("inputs", .arr inputs),
        ("program", best.1.json), ("model", best.2.json)]
      return
    catch e =>
      dropped := dropped + 1
      if why == "" then why := ((← e.toMessageData.toString).take 200).toString
  say [("name", owner), ("found", false), ("calls", calls), ("tried", toJson tried), ("dropped", toJson dropped), ("why", why)]

/-- Look at each open goal, then leave it without a proof. -/
elab "differ" count:num ms:num : tactic => do
  for g in ← getGoals do
    let (_, g) ← g.intros
    try look g count.getNat ms.getNat catch _ => pure ()
    g.admit

end Differ
