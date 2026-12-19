/- SPDX-License-Identifier: Apache-2.0 -/
module
public meta import Lean.Elab.Term

public section
namespace CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
set_option autoImplicit false

theorem widthAppend {a b : String} {m n : Nat} (ha : a.length = m) (hb : b.length = n) :
    (a ++ b).length = m + n := by rw [String.length_append, ha, hb]

theorem widthCons {a : String} {xs : List String} {m n : Nat}
    (ha : a.length = m) (hb : (String.join xs).length = n) :
    (String.join (a :: xs)).length = m + n := by
  rw [String.join_cons, String.length_append, ha, hb]

open Lean Elab Term

/-- Produce a proof term using length_ofList for each literal and widthAppend
for each join. The kernel checks the literal against the reconstructed list. -/
private meta def widthProof (fuel : Nat) (s : Expr) : TermElabM (Nat × Expr) := do
  match fuel with
  | 0 => throwError "image chunk too deep"
  | fuel + 1 =>
    if let .lit (.strVal value) := s then
      return (value.length, mkApp (mkConst ``String.length_ofList) (toExpr value.toList))
    unless s.isAppOfArity ``HAppend.hAppend 6 do throwError "expected literal append"
    let a := s.appFn!.appArg!
    let b := s.appArg!
    let (m, ha) ← widthProof fuel a
    let (n, hb) ← widthProof fuel b
    return (m+n, mkApp6 (mkConst ``widthAppend) a b (mkNatLit m) (mkNatLit n) ha hb)

elab "seal_width% " id:ident : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo id
  let some s := (← getConstInfo name).value? | throwError "missing image chunk"
  return (← widthProof 64 s).2

/-- Explicit characters allow the small byte checker to avoid reducing the
UTF-8 decoder. The equality to the ELF literal is checked separately. -/
elab "seal_chars% " s:str : term => pure (toExpr s.getString.toList)

end CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
end
