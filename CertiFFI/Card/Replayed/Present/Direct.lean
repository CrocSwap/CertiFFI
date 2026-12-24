/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Replayed.Present.Rules
public meta import Lean
public section
/-! Direct proof terms for `ReadsPresent`, one theorem per function of a call
order. Copied from IsaWitness `Std/MemModel/Bridge/Direct.lean` with this
property's rules. The kernel checks every term, so this code is not trusted. -/
open Lean Meta Elab Command

namespace CertiFFI.Card.Replayed.Present.Direct

meta def RL : Name := ``CertiFFI.Card.Replayed.Present.ReadsPresent

meta def leafLemmas : List (Name × Name) :=
  [(``EStateM.throw, ``CertiFFI.Card.Replayed.Present.pr_throw),
   (``Sail.ConcurrencyInterfaceV1.PreSail.readReg, ``CertiFFI.Card.Replayed.Present.pr_readReg),
   (``Sail.ConcurrencyInterfaceV1.PreSail.writeReg,
     ``CertiFFI.Card.Replayed.Present.pr_writeReg),
   (``Sail.ConcurrencyInterfaceV1.PreSail.occLabel, ``CertiFFI.Card.Replayed.Present.pr_occ),
   (``Sail.ConcurrencyInterfaceV1.PreSail.chooseAt,
     ``CertiFFI.Card.Replayed.Present.pr_chooseAt),
   (``Sail.ConcurrencyInterfaceV1.PreSail.choose, ``CertiFFI.Card.Replayed.Present.pr_choose),
   (``Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read,
     ``CertiFFI.Card.Replayed.Present.pr_memRead),
   (``Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_write,
     ``CertiFFI.Card.Replayed.Present.pr_memWrite),
   (``Sail.ConcurrencyInterfaceV1.PreSail.logEvent, ``CertiFFI.Card.Replayed.Present.pr_log),
   (``ite, ``CertiFFI.Card.Replayed.Present.iteG),
   (``dite, ``CertiFFI.Card.Replayed.Present.diteG),
   (``Functor.map, ``CertiFFI.Card.Replayed.Present.mapG),
   (``EStateM.map, ``CertiFFI.Card.Replayed.Present.mapG),
   (``ForIn.forIn, ``CertiFFI.Card.Replayed.Present.forInIntG),
   (``ForIn.forIn, ``CertiFFI.Card.Replayed.Present.forInListG),
   (``List.forM, ``CertiFFI.Card.Replayed.Present.forMG),
   (``IntRange.forIn'.loop, ``CertiFFI.Card.Replayed.Present.intLoopG),
   (``WellFounded.Nat.fix, ``CertiFFI.Card.Replayed.Present.natFixG),
   (``Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatch,
     ``CertiFFI.Card.Replayed.Present.sailTryCatchG),
   (``ArmFull.sailTryCatch, ``CertiFFI.Card.Replayed.Present.armTryCatchG),
   (``ArmFull.sailUntilFuelM, ``CertiFFI.Card.Replayed.Present.untilG),
   (``ArmFull.sailWhileFuelM, ``CertiFFI.Card.Replayed.Present.whileG),
   (``Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run, ``CertiFFI.Card.Replayed.Present.runME),
   (``ArmFull.SailME.run, ``CertiFFI.Card.Replayed.Present.runSME),
   (``Eq.ndrec_symm, ``CertiFFI.Card.Replayed.Present.ndrecG)]

/-- Where callee lemmas are looked up. -/
meta def calleePfx : List Name := [`CertiFFI.Card.Replayed.Present.Direct.F]

/-- `t` unfolded step by step to `EStateM ε σ α`. -/
meta partial def toEStateM (t : Expr) : MetaM Expr := do
  let t ← whnfCore t
  if t.isAppOfArity ``EStateM 3 then return t
  match ← unfoldDefinition? t with
  | some t' => toEStateM t'
  | none => throwError "direct: not an EStateM computation: {t}"

meta def rl (α e : Expr) : Expr := mkApp2 (mkConst RL) α e

meta def failHead (e : Expr) : MetaM α := do
  let k := match e.getAppFn with
    | .const n _ => toString n | .fvar _ => "fvar" | .lam .. => "lam" | .letE .. => "let"
    | .mdata .. => "mdata" | .proj .. => "proj" | .mvar .. => "mvar" | _ => "other"
  throwError "direct: no rule for head {k}"

/-- The closure argument of a generic lemma, assigned before unification. -/
meta def closedArg (mv : Expr) : MetaM Bool := do
  let t ← instantiateMVars (← inferType mv)
  if t.isAppOf ``CertiFFI.Card.Replayed.Present.ClosedUser then
    isDefEq mv (mkConst ``CertiFFI.Card.Replayed.Present.readsPresentClosed)
  else pure true

/-- `P` and the closure proof, as arguments of a generic lemma. -/
meta def closArgs : MetaM (Array Expr) := do
  let C := mkConst ``CertiFFI.Card.Replayed.Present.readsPresentClosed
  let t ← inferType C
  return #[t.appArg!, C]

/-- `M` computations that Sail code also uses directly at an `ExceptT` type. -/
meta def mThrows : List Name :=
  [``EStateM.throw, ``ArmFull.sailThrow, ``Sail.ConcurrencyInterfaceV1.PreSail.sailThrow]

/-- Heads that are never unfolded: a rule for them that does not apply is a coverage gap. -/
meta def noUnfold : List Name :=
  [``ite, ``dite, ``Bind.bind, ``Pure.pure, ``Functor.map, ``ForIn.forIn, ``ExceptT.run,
   ``ArmFull.SailME.run, ``EStateM.tryCatch]

/-- The first application of matcher `n` with `k` arguments in `e`. -/
meta def findMatcherApp (n : Name) (k : Nat) (e : Expr) : Option Expr :=
  e.find? fun x => x.isAppOf n && x.getAppNumArgs == k

/-- Leaf rules inside `ExceptT.run` (early return in Sail functions). -/
meta def runLemmas : List (Name × Name) :=
  [(``MonadExcept.throw, ``CertiFFI.Card.Replayed.Present.throwE),
   (``MonadExceptOf.throw, ``CertiFFI.Card.Replayed.Present.throwE),
   (``ArmFull.SailME.throw, ``CertiFFI.Card.Replayed.Present.throwSME),
   (``ExceptT.lift, ``CertiFFI.Card.Replayed.Present.liftE),
   (``MonadLiftT.monadLift, ``CertiFFI.Card.Replayed.Present.monadLiftE),
   (``MonadLift.monadLift, ``CertiFFI.Card.Replayed.Present.monadLiftE),
   (``liftM, ``CertiFFI.Card.Replayed.Present.monadLiftE),
   (``Functor.map, ``CertiFFI.Card.Replayed.Present.mapE),
   (``ite, ``CertiFFI.Card.Replayed.Present.iteE),
   (``dite, ``CertiFFI.Card.Replayed.Present.diteE),
   (``ForIn.forIn, ``CertiFFI.Card.Replayed.Present.forInIntE),
   (``ForIn.forIn, ``CertiFFI.Card.Replayed.Present.forInListE),
   (``IntRange.forIn'.loop, ``CertiFFI.Card.Replayed.Present.intLoopE),
   (``ArmFull.sailUntilFuelM, ``CertiFFI.Card.Replayed.Present.untilE),
   (``ArmFull.sailWhileFuelM, ``CertiFFI.Card.Replayed.Present.whileE)]

/-- The proofs built for the current function. -/
meta initialize buildCache : IO.Ref (Std.HashMap (Expr × Expr) Expr) ← IO.mkRef {}

mutual
/-- A proof of a rule's hypothesis `∀ xs, ReadsPresent q` (or `soloEvent e = true`). -/
meta partial def solve (T : Expr) : MetaM Expr := do
  forallTelescope T fun xs body => do
    let body ← whnfR body
    let pf ←
      if body.isAppOfArity RL 2 then build body.appArg! body.appFn!.appArg!
      else if body.isAppOf ``Eq then mkEqRefl body.appFn!.appArg!
      else throwError "direct: unexpected subgoal {body}"
    mkLambdaFVars xs pf

/-- Apply lemma `lem` to the goal `ReadsPresent α t`; solve its remaining hypotheses. -/
meta partial def applyLem (lem : Name) (t α : Expr) : MetaM (Option Expr) := do
  let c ← mkConstWithFreshMVarLevels lem
  let (mvs, _, concl) ← forallMetaTelescope (← inferType c)
  let ok ← tryCatchRuntimeEx
    (try
      let mut ok := true
      for mv in mvs do
        unless ← closedArg mv do ok := false
      pure (ok && (← isDefEq concl (rl α t)))
    catch _ => pure false)
    (fun ex => throwError m!"in {lem} at {t.getAppFn}: {ex.toMessageData}")
  unless ok do return none
  for mv in mvs do
    let mid := mv.mvarId!
    unless ← mid.isAssigned do
      mid.assign (← solve (← instantiateMVars (← mid.getType)))
  instantiateMVars (mkAppN c mvs)

/-- `fun a => proof of ReadsPresent β (k (f a))`, for `f : γ → _`. -/
meta partial def buildFun (f γ β : Expr) (k : Expr → Expr) : MetaM Expr := do
  -- a continuation that ignores its argument: build its body once, closed (no instantiate or
  -- abstract per step, which is quadratic on the long bind chains of the reset functions)
  if let .lam nm _ body bi := f then
    if !body.hasLooseBVars then
      return .lam nm γ (← build (k body) β) bi
  withLocalDeclD `a γ fun a => do mkLambdaFVars #[a] (← build (k (f.beta #[a])) β)

/-- A proof of `ReadsPresent α t`, memoized: Sail bodies share subterms (a DAG), and walking them
as trees is exponential on the reset functions. A key holds the free variables it needs, so a
hit is in scope. -/
meta partial def build (t α : Expr) : MetaM Expr := do
  if let some pf := (← buildCache.get).get? (t, α) then return pf
  let pf ← buildCore t α
  buildCache.modify (·.insert (t, α) pf)
  return pf

/-- `build` without the cache. -/
meta partial def buildCore (t α : Expr) : MetaM Expr := do
  let t := t.consumeMData
  if let .letE n ty v b _ := t then
    return ← tryCatchRuntimeEx (buildLet n ty v b α)
      (fun ex => throwError m!"[let {n}] {ex.toMessageData}")
  if let .app (.lam n ty b _) v := t then return ← buildLet n ty v b α
  let t ← whnfCore t
  if t.isAppOfArity ``ExceptT.run 4 then return ← buildRun t α
  if t.getAppFn.isFVar then
    if let some pf ← fromLocal t then return pf
  let some n := t.getAppFn.constName? | failHead t
  if n == ``Bind.bind && t.getAppNumArgs == 6 then
    let as := t.getAppArgs
    let hp ← build as[4]! as[2]!
    let hf ← buildFun as[5]! as[2]! as[3]! id
    return mkAppN (mkConst ``CertiFFI.Card.Replayed.Present.pr_bind)
      #[as[2]!, as[3]!, as[4]!, as[5]!, hp, hf]
  if (n == ``Functor.map || n == ``EStateM.map) && t.getAppNumArgs == 6 then
    let as := t.getAppArgs
    let hp ← build as[5]! as[2]!
    return mkAppN (mkConst ``CertiFFI.Card.Replayed.Present.mapG)
      ((← closArgs) ++ #[as[2]!, as[3]!, as[4]!, as[5]!, hp])
  if n == ``Pure.pure && t.getAppNumArgs == 4 then
    return mkApp2 (mkConst ``CertiFFI.Card.Replayed.Present.pr_pure) α t.appArg!
  if let some pf ← buildDirect n t α then return pf
  for p in calleePfx do
    if let some ci := (← getEnv).find? (p ++ n) then
      if t.getAppNumArgs == (← forallTelescope ci.type fun xs _ => pure xs.size) then
        return mkAppN (mkConst (p ++ n) t.getAppFn.constLevels!) t.getAppArgs
  for (h, lem) in leafLemmas do
    if h == n then
      if let some pf ← applyLem lem t α then return pf
  for p in calleePfx do
    if (← getEnv).contains (p ++ n) then
      if let some pf ← applyLem (p ++ n) t α then return pf
  buildSplitting t α id

/-- `let x := v; b` (Sail's join points are lets of functions): kept as a let, so a join point
used by several branches is proved once, as the local hypothesis `hx : ∀ ys, ReadsPresent β (x ys)`
that `fromLocal` applies; substituting it instead is exponential on the reset functions. -/
meta partial def buildLet (n : Name) (ty v b α : Expr) : MetaM Expr := do
  withLetDecl n ty v fun x => do
    let body := b.instantiate1 x
    let jp? ← forallTelescope ty fun ys r => do
      try
        let β := (← toEStateM r).appArg!
        let hty ← mkForallFVars ys (rl β (mkAppN x ys))
        let hpf ← mkLambdaFVars ys (← build (mkAppN v ys).headBeta β)
        pure (some (hty, hpf))
      catch _ => pure none
    let jp? ← pure jp?
    match jp? with
    | some (hty, hpf) =>
      withLetDecl (n.appendAfter "_rl") hty hpf fun h => do
        mkLetFVars #[x, h] (← build body α)
    | none => mkLetFVars #[x] (← build body α)

/-- A local hypothesis `ih : ∀ ys, ReadsPresent β (h ys)` for `t = h as` (the recursive call of
well-founded recursion). -/
meta partial def fromLocal (t : Expr) : MetaM (Option Expr) := do
  let h := t.getAppFn; let as := t.getAppArgs
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ok ← forallTelescope d.type fun ys body => do
      let body ← whnfR (← instantiateMVars body).headBeta
      if !body.isAppOfArity RL 2 then return false
      let u := body.appArg!
      return u.getAppFn == h && u.getAppArgs == ys && ys.size == as.size
    if ok then return some (mkAppN d.toExpr as)
  return none

/-- Rules built from the arguments of `t`, without unification. -/
meta partial def buildDirect (n : Name) (t α : Expr) : MetaM (Option Expr) := do
  let as := t.getAppArgs; let k := as.size
  let c := fun (l : Name) => mkConst (`CertiFFI.Card.Replayed.Present ++ l)
  if n == ``Sail.ConcurrencyInterfaceV1.PreSail.readReg && k == 6 then
    return some (mkApp2 (c `pr_readReg) as[2]! as[5]!)
  if n == ``ArmFull.readReg && k == 2 then
    return some (mkApp2 (c `pr_readReg) as[0]! as[1]!)
  if n == ``Sail.ConcurrencyInterfaceV1.PreSail.writeReg && k == 7 then
    return some (mkApp3 (c `pr_writeReg) as[2]! as[5]! as[6]!)
  if n == ``ArmFull.writeReg && k == 3 then
    return some (mkApp3 (c `pr_writeReg) as[0]! as[1]! as[2]!)
  if n == ``EStateM.throw && k == 4 then
    return some (mkApp2 (c `pr_throw) α as[3]!)
  if n == ``ite && k == 5 then
    let hp ← build as[3]! α; let hq ← build as[4]! α
    return some (mkAppN (c `iteG)
      ((← closArgs) ++ #[α, as[1]!, as[2]!, as[3]!, as[4]!, hp, hq]))
  if n == ``dite && k == 5 then
    let hp ← buildFun as[3]! as[1]! α id
    let hq ← buildFun as[4]! (mkNot as[1]!) α id
    return some (mkAppN (c `diteG)
      ((← closArgs) ++ #[α, as[1]!, as[2]!, as[3]!, as[4]!, hp, hq]))
  return none

/-- Matchers, recursors and unfolding, for the target `wrap t`. -/
meta partial def buildSplitting (t α : Expr) (wrap : Expr → Expr) : MetaM Expr := do
  let some n := t.getAppFn.constName? | failHead t
  if let some info ← getMatcherInfo? n then
    return ← (if info.overlaps.isEmpty then buildMatch n info t α wrap
      else buildSplit n info t α wrap)
  if let .recInfo ri ← getConstInfo n then
    return ← buildRec ri t α wrap
  if noUnfold.contains n then throwError "direct: no rule applies to {n}"
  if n.getPrefix == `ArmFull.Functions && !n.isInternal && !(n.toString.endsWith "_unary") then
    throwError "direct: callee {n} not proved"
  if let some t' ← unfoldDefinition? t then
    let t'' ← whnfCore t'
    if t''.getAppFn.isLambda || t''.getAppFn.isFVar then
      throwError "direct: unfolding {n} gives a raw state function"
    return ← tryCatchRuntimeEx (build (wrap t') α)
      (fun ex => throwError m!"{n} > {ex.toMessageData}")
  failHead t

/-- `ReadsPresent α (ExceptT.run x)`: the rules of the `ExceptT` layer, by the head of `x`. -/
meta partial def buildRun (t α : Expr) : MetaM Expr := do
  let run := t.getAppFn; let ta := t.getAppArgs
  let ε := ta[0]!; let m := ta[1]!
  let x ← whnfCore ta[3]!
  let wrap := fun (y : Expr) => mkAppN run #[ε, m, ta[2]!, y]
  let some n := x.getAppFn.constName? | failHead x
  if n == ``Bind.bind && x.getAppNumArgs == 6 then
    let as := x.getAppArgs
    let exc := fun (γ : Expr) => mkApp2 (mkConst ``Except [Level.zero, Level.zero]) ε γ
    let runOf := fun (γ y : Expr) => mkAppN run #[ε, m, γ, y]
    let hp ← build (runOf as[2]! as[4]!) (exc as[2]!)
    let hf ← buildFun as[5]! as[2]! (exc as[3]!) (runOf as[3]!)
    return mkAppN (mkConst ``CertiFFI.Card.Replayed.Present.bindE)
      ((← closArgs) ++ #[ε, as[2]!, as[3]!, as[4]!, as[5]!, hp, hf])
  if n == ``Pure.pure && x.getAppNumArgs == 4 then
    return mkAppN (mkConst ``CertiFFI.Card.Replayed.Present.pureE)
      ((← closArgs) ++ #[ε, ta[2]!, x.appArg!])
  let exc := fun (γ : Expr) => mkApp2 (mkConst ``Except [Level.zero, Level.zero]) ε γ
  let runOf := fun (y : Expr) => mkAppN run #[ε, m, ta[2]!, y]
  let xa := x.getAppArgs
  if n == ``ite && xa.size == 5 then
    let hp ← build (runOf xa[3]!) (exc ta[2]!); let hq ← build (runOf xa[4]!) (exc ta[2]!)
    return mkAppN (mkConst ``CertiFFI.Card.Replayed.Present.iteE)
      ((← closArgs) ++ #[ε, ta[2]!, xa[1]!, xa[2]!, xa[3]!, xa[4]!, hp, hq])
  if n == ``dite && xa.size == 5 then
    let hp ← buildFun xa[3]! xa[1]! (exc ta[2]!) runOf
    let hq ← buildFun xa[4]! (mkNot xa[1]!) (exc ta[2]!) runOf
    return mkAppN (mkConst ``CertiFFI.Card.Replayed.Present.diteE)
      ((← closArgs) ++ #[ε, ta[2]!, xa[1]!, xa[2]!, xa[3]!, xa[4]!, hp, hq])
  let t := wrap x
  for (h, lem) in runLemmas do
    if h == n then
      if let some pf ← applyLem lem t α then return pf
  -- an `M` computation used as an `ExceptT` one (`ExceptT ε M β` unfolds to `M (Except ε β)`)
  if mThrows.contains n then return ← build x α
  buildSplitting x α wrap

/-- Matcher without overlapping patterns: the matcher itself at motive
`fun ds => ReadsPresent α (wrap (matcher params motive ds alts))`, applied to the alternatives'
proofs. -/
meta partial def buildMatch (n : Name) (info : MatcherInfo) (e α : Expr) (wrap : Expr → Expr) :
    MetaM Expr := do
  let args := e.getAppArgs
  let np := info.numParams; let nd := info.numDiscrs; let na := info.numAlts
  unless args.size ≥ np + 1 + nd + na do failHead e
  let params := args[:np].toArray; let motive := args[np]!
  let discrs := args[np+1:np+1+nd].toArray; let alts := args[np+1+nd:np+1+nd+na].toArray
  let extra := args[np+1+nd+na:].toArray
  let wrap' := fun (y : Expr) => wrap (mkAppN y extra)
  let lvls := e.getAppFn.constLevels!
  let lvls' := match info.uElimPos? with | some i => lvls.set i Level.zero | none => lvls
  let motive' ← forallTelescope (← inferType motive) fun ds _ => do
    mkLambdaFVars ds (rl α (wrap' (mkAppN (mkConst n lvls) (params ++ #[motive] ++ ds ++ alts))))
  let mApp := mkAppN (mkConst n lvls') (params ++ #[motive'] ++ discrs)
  let altTys ← forallBoundedTelescope (← inferType mApp) na fun hs _ => hs.mapM inferType
  let mut pfs := #[]
  for i in [0:na] do
    pfs := pfs.push (← forallTelescope altTys[i]! fun fs _ => do
      mkLambdaFVars fs (← build (wrap' (mkAppN alts[i]! fs).headBeta) α))
  return mkAppN mApp pfs

/-- A recursor of a non-recursive type (`Bool.rec`, `casesOn` after unfolding), as a matcher. -/
meta partial def buildRec (ri : RecursorVal) (e α : Expr) (wrap : Expr → Expr) :
    MetaM Expr := do
  unless ri.numMotives == 1 do failHead e
  let args := e.getAppArgs
  let np := ri.numParams; let nm := ri.numMinors; let ni := ri.numIndices
  unless args.size ≥ np + 1 + nm + ni + 1 do failHead e
  let params := args[:np].toArray; let motive := args[np]!
  let minors := args[np+1:np+1+nm].toArray
  let rest := args[np+1+nm:np+nm+ni+2].toArray; let extra := args[np+nm+ni+2:].toArray
  let wrap' := fun (y : Expr) => wrap (mkAppN y extra)
  let lvls := e.getAppFn.constLevels!
  let nInd := (← getConstInfoInduct ri.getMajorInduct).levelParams.length
  let lvls' := if ri.levelParams.length > nInd then lvls.set 0 Level.zero else lvls
  let motive' ← forallTelescope (← inferType motive) fun ds _ => do
    mkLambdaFVars ds (rl α (wrap' (mkAppN e.getAppFn (params ++ #[motive] ++ minors ++ ds))))
  let rApp := mkAppN (mkConst ri.name lvls') (params ++ #[motive'])
  let minTys ← forallBoundedTelescope (← inferType rApp) nm fun hs _ => hs.mapM inferType
  let mut pfs := #[]
  for i in [0:nm] do
    pfs := pfs.push (← forallTelescope minTys[i]! fun fs _ => do
      mkLambdaFVars fs (← build (wrap' (mkAppN minors[i]! fs).headBeta) α))
  return mkAppN rApp (pfs ++ rest)

/-- Matcher with overlapping patterns (literals with a catch-all): its splitter at the same
motive; in each case the equation lemma rewrites the matcher to the alternative. -/
meta partial def buildSplit (n : Name) (info : MatcherInfo) (e α : Expr) (wrap : Expr → Expr) :
    MetaM Expr := do
  let args := e.getAppArgs
  let np := info.numParams; let nd := info.numDiscrs; let na := info.numAlts
  unless args.size ≥ np + 1 + nd + na do failHead e
  let params := args[:np].toArray; let motive := args[np]!
  let discrs := args[np+1:np+1+nd].toArray; let alts := args[np+1+nd:np+1+nd+na].toArray
  let extra := args[np+1+nd+na:].toArray
  let wrap' := fun (y : Expr) => wrap (mkAppN y extra)
  let eqns ← Match.getEquationsFor n
  let lvls := e.getAppFn.constLevels!
  let lvls' := match info.uElimPos? with | some i => lvls.set i Level.zero | none => lvls
  let mk := fun (ds : Array Expr) => mkAppN (mkConst n lvls) (params ++ #[motive] ++ ds ++ alts)
  let motive' ← forallTelescope (← inferType motive) fun ds _ => do
    mkLambdaFVars ds (rl α (wrap' (mk ds)))
  let sApp := mkAppN (mkConst eqns.splitterName lvls') (params ++ #[motive'] ++ discrs)
  let altTys ← forallBoundedTelescope (← inferType sApp) na fun hs _ => hs.mapM inferType
  let lam ← withLocalDeclD `y (← inferType e) fun y => do
    mkLambdaFVars #[y] (rl α (wrap (mkAppN y extra)))
  let mut pfs := #[]
  for i in [0:na] do
    pfs := pfs.push (← forallTelescope altTys[i]! fun fs body => do
      -- the matcher at this case's patterns, from `motive' pats`
      let tgt ← whnfCore body
      let some lhs := findMatcherApp n (np + 1 + nd + na) tgt
        | throwError "direct: no matcher in case {i} of {n}"
      let c ← mkConstWithFreshMVarLevels eqns.eqnNames[i]!
      let (mvs, _, eqTy) ← forallMetaTelescope (← inferType c)
      let some (_, l, r) := eqTy.eq? | throwError "direct: equation {eqns.eqnNames[i]!}"
      unless l.getAppNumArgs == lhs.getAppNumArgs do throwError "direct: equation arity {n}"
      for lv in l.getAppFn.constLevels!, lw in lhs.getAppFn.constLevels! do
        discard <| isLevelDefEq lv lw
      for j in [0:l.getAppNumArgs] do
        let a := l.getArg! j; let b := lhs.getArg! j
        let free ← if a.isMVar then (fun x => !x) <$> a.mvarId!.isAssigned else pure false
        if free then a.mvarId!.assign b
        else
          let ok ← tryCatchRuntimeEx (isDefEq a b)
            (fun ex => throwError m!"in equation lhs {n} arg {j}: {ex.toMessageData}")
          unless ok do throwError "direct: equation lhs {n} arg {j}"
      for mv in mvs do
        unless ← mv.mvarId!.isAssigned do
          let ty ← instantiateMVars (← inferType mv)
          let some h ← fs.findM? (fun f => do
              tryCatchRuntimeEx (isDefEq (← inferType f) ty)
                (fun ex => throwError m!"in equation hyp {n}: {ex.toMessageData}"))
            | throwError "direct: equation hypothesis {eqns.eqnNames[i]!}"
          mv.mvarId!.assign h
      let pf ← build (wrap' (← instantiateMVars r)).headBeta α
      let eq ← instantiateMVars (mkAppN c mvs)
      mkLambdaFVars fs (← mkEqMPR (← mkCongrArg lam eq) pf))
  return mkAppN sApp pfs
end

/-- `∀ xs, ReadsPresent α (f xs)` and its proof term, built for `f`. -/
meta def proveFn (f : Name) : MetaM (List Name × Expr × Expr) := do
  let ci ← getConstInfo f
  let lps := ci.levelParams.map mkLevelParam
  forallTelescope ci.type fun xs rty => do
    let α := (← toEStateM rty).appArg!
    let app := mkAppN (mkConst f lps) xs
    let some body ← withTransparency .all (unfoldDefinition? app)
      | throwError "direct: cannot unfold {f}"
    let pf ← build body α
    let lbl := fun (st : String) (x : MetaM Expr) =>
      tryCatchRuntimeEx x (fun ex => throwError m!"[{st}] {ex.toMessageData}")
    let pf ← lbl "instantiate" (instantiateMVars pf)
    let ty ← lbl "type" (mkForallFVars xs (rl α app))
    return (ci.levelParams, ty, ← lbl "abstract" (mkLambdaFVars xs pf))

/-- Heartbeat budget (in thousands) per function. -/
meta def fnHeartbeats : Nat := 400000

/-- Length of a failure reason in the report. -/
meta def msgLen : Nat := 300

/-- Prove `Direct.F.f` for each `f`, callee first; print
`name<TAB>ok|fail|kernelfail<TAB>build ms<TAB>kernel ms<TAB>reason`. -/
meta def runDirect (fs : Array Name) (pos0 : Nat := 0) : CommandElabM Unit := do
  let mut proved : Nat := 0; let mut buildMs : Nat := 0; let mut kernelMs : Nat := 0
  let mut failed : Array String := #[]
  for (f, i) in fs.zipIdx do
    if f.isAnonymous then
      failed := failed.push s!"{pos0 + i}\tskipped"
      continue
    let monadic ← liftTermElabM do
      let ci ← getConstInfo f
      forallTelescope ci.type fun _ rty => do
        try discard (toEStateM rty); pure true catch _ => pure false
    unless monadic do continue
    let t0 ← IO.monoNanosNow
    buildCache.set {}
    let r ← liftTermElabM <|
      (fun x => tryCatchRuntimeEx (Except.ok <$> x) (fun ex => pure (Except.error ex))) <|
      withTheReader Core.Context
        (fun c => { c with maxHeartbeats := fnHeartbeats * 1000, initHeartbeats := 0 }) <|
      withCurrHeartbeats (withConfig (fun c => { c with zetaDelta := false }) (proveFn f))
    let t1 ← IO.monoNanosNow
    buildMs := buildMs + (t1 - t0) / 1000000
    match r with
    | .ok (lps, ty, pf) =>
      let nm := `CertiFFI.Card.Replayed.Present.Direct.F ++ f
      let d : TheoremVal := { name := nm, levelParams := lps, type := ty, value := pf }
      let r2 ← observing (liftCoreM (addDecl (.thmDecl d)))
      let t2 ← IO.monoNanosNow
      kernelMs := kernelMs + (t2 - t1) / 1000000
      match r2 with
      | .ok _ => proved := proved + 1
      | .error ex =>
        let why := (← ex.toMessageData.toString).take msgLen |>.replace "\n" " "
        failed := failed.push s!"{f}\tkernelfail\t{why}"
    | .error ex =>
      let why := (← ex.toMessageData.toString).take msgLen |>.replace "\n" " "
      failed := failed.push s!"{f}\tfail\t{why}"
  if failed.isEmpty then
    logInfo m!"present_direct: {proved} proved ({buildMs} ms build, {kernelMs} ms kernel)"
  else
    logError m!"present_direct: {proved} proved, {failed.size} not:\n{"\n".intercalate failed.toList}"

/-- `Direct.F.f` for the functions at the given positions of the call order of `root`. -/
elab "#present_direct " root:ident " [" idx:num,* "]" : command => do
  let order := IsaWitness.Std.Kit.Closure.callOrder (← getEnv) root.getId
  runDirect (idx.getElems.filterMap fun i => order[i.getNat]?)

/-- `Direct.F.f` for the positions `a ≤ i < b` of the call order of `root`. -/
elab "#present_direct_range " root:ident a:num b:num skip:num* : command => do
  let order := IsaWitness.Std.Kit.Closure.callOrder (← getEnv) root.getId
  let sk := skip.map (·.getNat)
  let fs := (order.extract a.getNat b.getNat).zipIdx.map fun (f, i) =>
    if sk.contains (a.getNat + i) then Name.anonymous else f
  runDirect fs a.getNat

/-- `#present_direct_check root n`: every monadic function of the call order of `root` has its
`Direct.F` lemma, and there are `n` of them; an error otherwise. -/
elab "#present_direct_check " root:ident n:num : command => do
  let order := IsaWitness.Std.Kit.Closure.callOrder (← getEnv) root.getId
  let mut count : Nat := 0; let mut missing : Array Name := #[]
  for f in order do
    let monadic ← liftTermElabM do
      forallTelescope (← getConstInfo f).type fun _ rty => do
        try discard (toEStateM rty); pure true catch _ => pure false
    unless monadic do continue
    count := count + 1
    unless (← getEnv).contains (`CertiFFI.Card.Replayed.Present.Direct.F ++ f) do
      missing := missing.push f
  unless missing.isEmpty do
    throwError "present_direct_check: {missing.size} without a lemma: {missing.toList.take 10}"
  unless count == n.getNat do
    throwError "present_direct_check: {count} monadic functions, expected {n.getNat}"
  logInfo m!"present_direct_check: all {count} monadic functions of {root.getId} proved"

end CertiFFI.Card.Replayed.Present.Direct
