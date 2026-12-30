/- SPDX-License-Identifier: Apache-2.0 -/
import Lean.Elab.Term
/-! `nofun` FOR A LIST THAT IS EMPTY. `∀ a ∈ l, ...` holds if `l` has no member, and `nofun` proves it. But Lean first splits `a` into every combination of its parts, and looks at `l` only then. For an assumed function (`Assumption`) that took
half of the steps that Lean allows for a whole theorem, and each new part of a description doubled it. Here `nofun` looks at the list first. If no list is empty, it is Lean's own `nofun`. It works so where `CertiFFI.Card.Entry.CallSafety.Claim.Joint` is open. This changes no statement, only how fast a proof is found: the kernel checks it as ever. -/
namespace CertiFFI.Card.Entry.CallSafety.NoMember
open Lean Meta Elab Term
/-- For `∀ x ..., a ∈ l → P` with an empty `l`: the proof from `a ∈ []`. At most eight binders are looked at. -/
def short (type : Expr) : MetaM (Option Expr) := do
  let rec go (fuel : Nat) (type : Expr) (before : Array Expr) : MetaM (Option Expr) := do
    let fuel + 1 := fuel | return none
    let .forallE name dom body info ← whnf type | return none
    withLocalDecl name info dom fun x => do
      let dom ← instantiateMVars dom
      let dom ← if dom.isAppOfArity ``Membership.mem 5 then pure dom else whnfR dom
      if dom.isAppOfArity ``Membership.mem 5 then
        let l := dom.getAppArgs[3]!
        if (← whnfR (← inferType l)).isAppOfArity ``List 1 && !l.hasExprMVar then
          let l ← whnf l
          if l.isAppOfArity ``List.nil 1 then
            let falsum ← mkAppOptM ``List.not_mem_nil #[none, dom.getAppArgs[4]!]
            unless ← isDefEq (← inferType falsum) (mkNot dom) do return none -- a list can have a membership of its own
            let proof ← mkFalseElim (body.instantiate1 x) (mkApp falsum x)
            return some (← mkLambdaFVars (before.push x) proof)
      go fuel (body.instantiate1 x) (before.push x)
  go 8 type #[]
def elabNofun : TermElab := fun _ expected? => do
  let some type := expected? | throwUnsupportedSyntax
  let type ← instantiateMVars type
  if type.getAppFn.isMVar then throwUnsupportedSyntax
  let some proof ← (try short type catch _ => pure none) | throwUnsupportedSyntax
  return proof
end CertiFFI.Card.Entry.CallSafety.NoMember
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
attribute [scoped term_elab Lean.Parser.Term.nofun] CertiFFI.Card.Entry.CallSafety.NoMember.elabNofun
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
