/- SPDX-License-Identifier: Apache-2.0 -/
module
public meta import Lean.Elab.Term
/-!
# CertiFFI.Card.WitnessType

`phasec_witness_type% claim [unexercised ids] [by-ruling ids]` (Doug D2084/D2099/D2106; sve-c): the
spec-v2 non-vacuity witness type of the claim theorem `claim`, exactly as the phasec C-claim gate
generates it. The generator below is copied verbatim from tools/semantic.lean.in (`phasecModOf`,
`phasecMkExists` .. `phasecWitnessType`), so a witness stated with it is the gate's type. The
authoring command takes guard names via an optional viaGuards list. For D3026, append
`assumingModels ["qualified.first", "qualified.second"]` in claims.tsv premise order. The gate
independently resolves accepted models from the ledger and checks the trusted guard policy. The unexercised ids are the claims.tsv column; the
by-ruling ids are the claim's gates.py WITNESS_EXEMPT_IDS entries. Any generator error (root or stale
id, missing guard) is an elaboration error. Authoring aid only: it adds no premises.
-/

public section
set_option autoImplicit false
open Lean Meta Elab Term

namespace CertiFFI.Card.WitnessType

meta def phasecModOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => `_local

meta def phasecMkExists (xs : Array Expr) (b : Expr) : MetaM Expr := do
  let mut e := b
  for x in xs.reverse do
    e ← mkAppM ``Exists #[← mkLambdaFVars #[x] e]
  return e

meta def phasecUnfoldable (env : Environment) (c : Name) : Bool :=
  let r := (phasecModOf env c).getRoot
  r == `CertiFFI || r == `OSWitness

/-- Unfold the head while it is a definition of a CertiFFI or OSWitness module. -/
meta partial def phasecClauseHead (e : Expr) (fuel : Nat) : MetaM Expr := do
  if fuel == 0 then return e
  let e ← whnfCore e
  let some c := e.getAppFn.constName? | return e
  if !phasecUnfoldable (← getEnv) c then return e
  match ← unfoldDefinition? e with
  | some e' => phasecClauseHead e' (fuel - 1)
  | none => return e

meta structure PhasecClause where
  id : String
  ex : Expr
  root : Bool
  guards : Array Name := #[]
  /-- Doug D2151: the clause's guard form, `ex` with the clause's own consequent replaced by `True`
  (the same binders, guards, antecedents, `∧`-siblings and `∃`s): the clause is not vacuous here -/
  gd : Expr := mkConst ``True
  /-- Doug D2171: the clause's own content, its block `∀ xs, body` closed over the binders above it
  (blocks and `∃`s on its path, not the `∧`-siblings); `∀ claim binders, own` is what its hash covers -/
  own : Expr := mkConst ``True

/-- The guarded clauses below `e` (path `id`), each with its exercised form at this level. -/
meta partial def phasecClauses (id : String) (e : Expr) (root : Bool) (fuel : Nat)
    (opq : IO.Ref (Array String)) : MetaM (Array PhasecClause) := do
  if fuel == 0 then
    opq.modify (·.push s!"{id} (depth)"); return #[]
  let e ← phasecClauseHead e 32
  if e.isForall then
    -- a block: the binders up to the first data binder that follows a guard (so
    -- `∀ x, E x → ∀ y, G y → B` is two clauses, the inner one exemptable)
    let k ← forallTelescope e fun xs _ => do
      let mut seenGuard := false
      let mut k := 0
      for x in xs do
        let p ← isProp (← inferType x)
        if !p && seenGuard then break
        if p then seenGuard := true
        k := k + 1
      return k
    return ← forallBoundedTelescope e (some k) fun xs body => do
      let bh ← phasecClauseHead body 32
      if bh.isConstOf ``False || bh.isAppOfArity ``Not 1 || bh.isAppOfArity ``Ne 3 then
        opq.modify (·.push s!"{id} (C1 constraint)")
        return #[]
      let mut guarded := false
      let mut gheads : Array Name := #[]
      for x in xs do
        let tx ← inferType x
        if ← isProp tx then
          guarded := true
          if let some g := tx.getAppFn.constName? then gheads := gheads.push g
      let inner ← phasecClauses (id ++ "→") body (root && !guarded) (fuel - 1) opq
      let mut res : Array PhasecClause := #[]
      if guarded then
        res := res.push ⟨id, ← phasecMkExists xs body, root, gheads, ← phasecMkExists xs (mkConst ``True),
          ← mkForallFVars xs body⟩
      for c in inner do
        res := res.push { c with ex := ← phasecMkExists xs c.ex, gd := ← phasecMkExists xs c.gd,
                                 own := ← mkForallFVars xs c.own }
      return res
  let fn := e.getAppFn.constName?.getD .anonymous
  let args := e.getAppArgs
  if fn == ``And && args.size == 2 then
    let l ← phasecClauses (id ++ ".1") args[0]! root (fuel - 1) opq
    let r ← phasecClauses (id ++ ".2") args[1]! root (fuel - 1) opq
    return (l.map fun c => { c with ex := mkAnd c.ex args[1]!, gd := mkAnd c.gd args[1]! }) ++
      (r.map fun c => { c with ex := mkAnd args[0]! c.ex, gd := mkAnd args[0]! c.gd })
  if fn == ``Exists && args.size == 2 then
    if let .lam n t bd bi := args[1]! then
      return ← withLocalDecl n bi t fun v => do
        let inner ← phasecClauses (id ++ s!"∃{n}") (bd.instantiate1 v) root (fuel - 1) opq
        inner.mapM fun c => do
          return { c with ex := ← phasecMkExists #[v] c.ex, gd := ← phasecMkExists #[v] c.gd,
                          own := ← mkForallFVars #[v] c.own }
    return #[]
  if fn == ``Or || fn == ``Iff then
    opq.modify (·.push id)
  else if fn != .anonymous && !phasecUnfoldable (← getEnv) fn then
    if let some u ← unfoldDefinition? e then
      let u ← whnfCore u
      if u.isForall || u.isAppOfArity ``And 2 || u.isAppOfArity ``Exists 2 then
        opq.modify (·.push s!"{id} (not unfolded: {fn})")
  return #[]

/-- D2493. Zip exactly two run binders and the three existential view
binders. Instantiate the generated guard and all four exercises at the SAME
locals. Keep the complete claim result, including any launch pin. The first
target is universal in x and hx. The second is an extra conjunct of the
ordinary witness at its own data, exhibiting the actual nonempty window. -/
meta def phasecOwView (n : Nat) (full gd : Expr) (parents : Array Expr) :
    MetaM (Expr × Expr) := do
  match n with
  | 0 =>
    let result := mkAnd full (mkNot gd)
    return (result, mkAnd result (parents.foldr mkAnd (mkConst ``True)))
  | n+1 =>
    let f ← phasecClauseHead full 32
    let runBinder := n ≥ 3
    unless (if runBinder then f.isForall else f.isAppOfArity ``Exists 2) do
      throwError "selected Ow: unexpected run/view shape"
    let b := if runBinder then f else f.appArg!
    withLocalDecl b.bindingName! .default b.bindingDomain! fun v => do
      let inst (e : Expr) : MetaM Expr := do
        unless e.isAppOfArity ``Exists 2 && e.appArg!.isLambda do
          throwError "selected Ow: missing exercise binder"
        unless ← isDefEq e.appArg!.bindingDomain! b.bindingDomain! do
          throwError "selected Ow: mismatched exercise binder"
        return e.appArg!.bindingBody!.instantiate1 v
      let (proof, joint) ← phasecOwView n (b.bindingBody!.instantiate1 v)
        (← inst gd) (← parents.mapM inst)
      let proof ← if runBinder then mkForallFVars #[v] proof else phasecMkExists #[v] proof
      return (proof, ← phasecMkExists #[v] joint)

/-- The semantic caller alone supplies the allowed path for the named claim.
The generic authoring aid cannot grant eligibility. No new guard whitelist. -/
meta def phasecOwTargets (id : String) (concl : Expr) (cls : Array PhasecClause) :
    MetaM (Expr × Expr) := do
  let get (i : String) : MetaM PhasecClause := do
    let some c := cls.find? (·.id == i) | throwError "selected Ow: missing {i}"
    return c
  let child ← get id
  unless child.guards == #[``Eq, ``Ne] && !child.root && id.endsWith "→→.2→" do
    throwError "selected Ow: wrong child shape"
  -- Refuse drift to a card permitting writes or stack scratch.
  forallTelescope child.own fun _ body => do
    unless body.isAppOfArity ``Or 2 && (← isDefEq body.appFn!.appArg! (mkConst ``False)) do
      throwError "selected Ow: expected empty write set"
    let scratch := body.appArg!
    unless scratch.isAppOfArity `CertiFFI.Card.StackScratch 3 &&
        (← isDefEq scratch.appFn!.appArg! (mkNatLit 0)) do
      throwError "selected Ow: expected zero scratch depth"
  let seq := "→∃k0∃ys∃ks.1.2.2.2.2.1"
  let body := if id.endsWith "ks.2.2→→.2→" then "2.2" else "2"
  let parents ← #["hTV" ++ seq, "concl" ++ seq, "hTV→∃k0∃ys∃ks." ++ body ++ "→.2.2",
    "concl→∃k0∃ys∃ks." ++ body ++ "→→.2"].mapM get
  phasecOwView 5 concl child.gd (parents.map (·.ex))


-- D3026. The outer existential fixes the same machine inputs for entry and all
-- exercises. Only the latter may depend on accepted model-premise proofs.
meta def phasecConditional (xs : Array Expr) (concl body : Expr) (heads : List Name) :
    MetaM Expr := do
  let n := heads.length
  if n == 0 || n > xs.size then throwError "invalid conditional prefix length"
  let proofs := xs.extract 0 n
  for i in [0:n] do
    let ty ← inferType proofs[i]!
    unless (← isProp ty) && ty.isAppOf heads[i]! do
      throwError "conditional premise {i} does not match the registry"
    for a in ty.getAppArgs do
      unless (proofs.extract 0 i).contains a do
        throwError "premise arguments must be earlier proofs"
  let inputs := xs.extract n xs.size
  let independent := fun (e : Expr) => !proofs.any (fun p => e.containsFVar p.fvarId!)
  for x in inputs do
    let ty ← inferType x
    if (← isProp ty) || !independent ty then
      throwError "expected independent data after the conditional proofs"
  let some card ← unfoldDefinition? concl | throwError "no card definition"
  forallTelescope card fun guards _ => do
    if guards.isEmpty then throwError "no unconditional entry hypotheses"
    let mut entry := #[]
    for g in guards do
      let ty ← inferType g
      unless (← isProp ty) && independent ty &&
          !guards.any (fun h => ty.containsFVar h.fvarId!) do
        throwError "entry hypotheses must be independent propositions"
      entry := entry.push ty
    let machine := entry.pop.foldr mkAnd entry.back!
    phasecMkExists inputs (mkAnd machine (← mkForallFVars proofs body))

/-- The generated witness type of a claim statement (D2084 v2), the exercised clause ids, the opaque
positions, and the problems with the exemption list. -/
meta def phasecWitnessType (target : Expr) (exemptRaw : List String) (exemptGuards : List Name)
    (exemptIds : List String := []) (owPath : Option String := none)
    (conditional : List Name := []) :
    MetaM (Expr × Array String × Array String × Array String × Array String ×
      Array (String × String × Expr)) :=
  forallTelescope target fun xs concl => do
    -- a column entry is `id` or `id@L` (Doug D2157: L proves the id vacuous at claim level)
    let entry (x : String) : String × String := match x.splitOn "@" with
      | [i, l] => (i, l)
      | _ => (x, "")
    let exempt : List String := exemptRaw.map fun x => (entry x).1
    let mut hyps : Array Expr := #[]
    let mut vars : Array Expr := #[]
    for i in [conditional.length:xs.size] do
      let x := xs[i]!
      let mut later := concl.containsFVar x.fvarId!
      for y in xs[i+1:] do
        if (← inferType y).containsFVar x.fvarId! then later := true
      if (← isProp (← inferType x)) && !later then hyps := hyps.push x else vars := vars.push x
    let opq ← IO.mkRef #[]
    let mut cls : Array PhasecClause := #[]
    for h in xs do   -- every Prop binder, also one kept in the ∃ part (review-ct HIGH-2)
      if ← isProp (← inferType h) then
        cls := cls ++ (← phasecClauses (toString (← h.fvarId!.getDecl).userName.eraseMacroScopes) (← inferType h) true 64 opq)
    cls := cls ++ (← phasecClauses "concl" concl true 64 opq)
    let mut errs : Array String := #[]
    -- D2493 is exclusive: never combine with an old ruling or skip an ancestor.
    let selected := exemptRaw.filter fun x => (entry x).2.startsWith "selected:"
    let mut ow : Option (String × String × Expr × Expr) := none
    if let [raw] := selected then
      let (i, tag) := entry raw
      let lemmaName := (tag.drop 9).toString
      if owPath != some i || exemptRaw != [raw] || !exemptIds.isEmpty || lemmaName.isEmpty then
        errs := errs.push "selected Ow: wrong claim/path, missing lemma or competing exemption"
      else
        let (proof, joint) ← phasecOwTargets i concl cls
        ow := some (i, lemmaName, ← mkForallFVars xs proof, joint)
    else if !selected.isEmpty then
      errs := errs.push "selected Ow: duplicate selection"
    let mut seen : Std.HashSet String := {}
    for c in cls do   -- review-ct HIGH-1: an id names one clause
      if seen.contains c.id then errs := errs.push s!"duplicate clause id {c.id} (name the hypotheses apart)"
      seen := seen.insert c.id
    for x in exempt do
      let cs := cls.filter (·.id == x)
      if cs.isEmpty then errs := errs.push s!"unexercised id {x} is not a guarded clause of the claim (stale?)"
      for c in cs do
        if c.root then errs := errs.push s!"root clause {x} may not be exempted (W1)"
        else if !c.guards.any (exemptGuards.contains ·) && !exemptIds.contains x && !(ow.any (·.1 == x)) then
          errs := errs.push s!"unexercised clause {x} has no exemptable guard (Doug D2099: only clauses guarded by {exemptGuards}; its guards: {c.guards.toList})"
    -- a descendant continues the path with a whole component (. → ∃), never inside a binder name
    let below (c x : String) : Bool :=
      c.startsWith x && c.length > x.length && ['.', '→', '∃'].contains (String.Pos.Raw.get c ⟨x.utf8ByteSize⟩)
    let covered (c : PhasecClause) : Bool := exempt.any fun x => c.id == x || below c.id x
    let kept := cls.filter (!covered ·)
    if ow.isSome && (cls.filter covered).size != 1 then
      errs := errs.push "selected Ow: may cover only one leaf"
    let dropped := (cls.filter covered).map (·.id)
    -- Doug D2157: each exempted id not listed by ruling, with its claim-level vacuity type
    -- `∀ xs', ¬ G u` (xs' = every binder of the claim) and the lemma its column entry names ("" none)
    let mut vac : Array (String × String × Expr) := #[]
    for x in exemptRaw do
      let (i, l) := entry x
      if let some (child, lemmaName, proof, _) := ow then
        if child == i then
          vac := vac.push (i, lemmaName, proof)
          continue
      if exemptIds.contains i then continue
      if let some c := cls.find? (·.id == i) then
        vac := vac.push (i, l, ← mkForallFVars xs (mkNot c.gd))
    let hts ← hyps.mapM inferType
    let hconj : Expr := if hts.isEmpty then mkConst ``True else hts.pop.foldr mkAnd hts.back!
    let exs := kept.map (·.ex)
    let exs := match ow with
      | some (_, _, _, joint) => exs.push joint
      | none => exs
    let body : Expr :=
      if exs.isEmpty then hconj else mkAnd hconj (exs.pop.foldr mkAnd exs.back!)
    let expected ← if conditional.isEmpty then phasecMkExists vars body
      else phasecConditional xs concl body conditional
    return (expected, kept.map (·.id), ← opq.get, errs, dropped, vac)

/-- The statement a witness is generated for: an OPEN stub's value; a theorem's type, through a Prop
definition it is stated as (`theorem t : Stub`); else none. Shared with phasec_witness_type%. -/
meta def phasecWitnessTarget (env : Environment) (ci : ConstantInfo) (status : String) : Option Expr :=
  match ci with
  | .defnInfo di => if status == "OPEN" && di.type.isProp then some di.value else none
  | .thmInfo ti =>
    match ti.type with
    | .const c us =>
      match env.find? c with
      | some (.defnInfo di) =>
        some (if di.type.isProp then di.value.instantiateLevelParams di.levelParams us else ti.type)
      | _ => some ti.type
    | _ => some ti.type
  | _ => none


syntax (name := phasecWitnessTypeStx) "phasec_witness_type% " ident "[" str,* "]" "[" str,* "]" (" viaGuards " "[" str,* "]")? (" assumingModels " "[" str,* "]")? : term

@[term_elab phasecWitnessTypeStx] meta def phasecWitnessTypeElab : TermElab := fun stx _ => do
  let n ← realizeGlobalConstNoOverloadWithInfo stx[1]
  let ci ← getConstInfo n
  let strs (i : Nat) : List String := (stx[i].getSepArgs.map fun s => s.isStrLit?.getD "").toList
  -- the gate's target (a stub-stated theorem is generated through the stub; a Prop def as an OPEN stub).
  -- Under the module system an imported theorem whose proof is not exposed arrives as an axiom-shaped
  -- constant; it is the same statement, so it is read as the theorem (the gate's own run sees thmInfo).
  let ci := match ci with
    | .axiomInfo ai => ConstantInfo.thmInfo { ai.toConstantVal with value := mkConst ``True, all := [ai.name] }
    | c => c
  let some target := phasecWitnessTarget (← getEnv) ci "OPEN" |
    throwError "phasec_witness_type% {n}: not a theorem or OPEN stub"
  let path := (strs 3).findSome? fun s =>
    if s.contains "@selected:" then (s.splitOn "@").head? else none
  let guards := (stx[8][2].getSepArgs.map fun s => (s.isStrLit?.getD "").toName).toList
  let models := stx[9][2].getSepArgs.toList.map fun s => (s.isStrLit?.getD "").toName
  let (ty, _, _, errs, _, _) ← phasecWitnessType target (strs 3) guards (strs 6) path models
  unless errs.isEmpty do throwError "phasec_witness_type% {n}: {errs.toList}"
  return ty

/-- Authoring aid for the generated selected-view target. The gate independently
checks eligibility and the proof against the registered theorem. -/
elab "phasec_selected_ow% " c:ident i:str : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo c
  let target := (← getConstInfo n).type
  let id := i.getString
  let (_, _, _, errs, _, vac) ← phasecWitnessType target [id ++ "@selected:proof"]
    [] [] (some id)
  unless errs.isEmpty do throwError "phasec_selected_ow% {n}: {errs.toList}"
  let some (_, _, proof) := vac[0]? | throwError "missing selected-view target"
  return proof

end CertiFFI.Card.WitnessType
