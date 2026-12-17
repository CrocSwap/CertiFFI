"""Regenerate CertiFFI/Generic/Card/WitnessType.lean from the gate generator in tools/semantic.lean.in. Usage: python3 -I tools/mkwitnesstype.py tools/semantic.lean.in CertiFFI/Generic/Card/WitnessType.lean (run after any edit of the generator; review-ct 02:47Z).
(one source: the phasecModOf head and phasecMkExists .. phasecWitnessType)."""
import ast, os, re, sys
sem = open(sys.argv[1], encoding="utf-8").read()
# the exemptable guards are gates.py's WITNESS_EXEMPT_GUARDS (review-ct 03:37Z LOW)
_g = open(os.path.join(os.path.dirname(os.path.abspath(sys.argv[1])), "gates.py"), encoding="utf-8").read()
GUARDS = ast.literal_eval(re.search(r"(?m)^WITNESS_EXEMPT_GUARDS = (\(.*?\))", _g).group(1))
assert all(re.fullmatch(r"[A-Za-z_][\w.']*", g) for g in GUARDS)
a = sem.index("def phasecModOf"); head = sem[a:sem.index("\n\n", a) + 1]
c = sem.index("def phasecMkExists"); d = sem.index("/-- Doug D2171: a 64-bit structural hash")
gen = head + "\n" + sem[c:d]
gen = re.sub(r"(?m)^(partial def |def |structure )", r"meta \1", gen)
out = '''/- SPDX-License-Identifier: Apache-2.0 -/
module
public meta import Lean.Elab.Term
/-!
# CertiFFI.Generic.Card.WitnessType

`phasec_witness_type% claim [unexercised ids] [by-ruling ids]` (Doug D2084/D2099/D2106; sve-c): the
spec-v2 non-vacuity witness type of the claim theorem `claim`, exactly as the phasec C-claim gate
generates it. The generator below is copied verbatim from tools/semantic.lean.in (`phasecModOf`,
`phasecMkExists` .. `phasecWitnessType`), so a witness stated with it is the gate's type. The
exemptable guards are gates.py's WITNESS_EXEMPT_GUARDS (D2099). The unexercised ids are the claims.tsv column; the
by-ruling ids are the claim's gates.py WITNESS_EXEMPT_IDS entries. Any generator error (root or stale
id, missing guard) is an elaboration error. Authoring aid only: it adds no premises.
-/

public section
set_option autoImplicit false
open Lean Meta Elab Term

namespace CertiFFI.Generic.Card.WitnessType

''' + gen + '''
syntax (name := phasecWitnessTypeStx) "phasec_witness_type% " ident "[" str,* "]" "[" str,* "]" : term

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
  let (ty, _, _, errs, _, _) ← phasecWitnessType target (strs 3) [@@GUARDS@@] (strs 6)
  unless errs.isEmpty do throwError "phasec_witness_type% {n}: {errs.toList}"
  return ty

end CertiFFI.Generic.Card.WitnessType
'''
out = out.replace("@@GUARDS@@", ", ".join("`" + g for g in GUARDS))
open(sys.argv[2], "w", encoding="utf-8").write(out); print("ok")
