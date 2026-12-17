"""Regenerate CertiFFI/Generic/Card/WitnessType.lean from the gate generator in tools/semantic.lean.in. Usage: python3 -I tools/mkwitnesstype.py tools/semantic.lean.in CertiFFI/Generic/Card/WitnessType.lean (run after any edit of the generator; review-ct 02:47Z).
(one source: the phasecModOf head and phasecMkExists .. phasecWitnessType)."""
import re, sys
sem = open(sys.argv[1], encoding="utf-8").read()
a = sem.index("def phasecModOf"); head = sem[a:sem.index("\n\n", a) + 1]
c = sem.index("def phasecMkExists"); d = sem.index("@[command_elab phasecWitness]")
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
exemptable guards are D2099's (`InWindow`). The unexercised ids are the claims.tsv column; the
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
  let (ty, _, _, errs, _) ← phasecWitnessType (ci.instantiateTypeLevelParams (ci.levelParams.map mkLevelParam))
    (strs 3) [`CertiFFI.Generic.Card.LessThanBit.InWindow] (strs 6)
  unless errs.isEmpty do throwError "phasec_witness_type% {n}: {errs.toList}"
  return ty

end CertiFFI.Generic.Card.WitnessType
'''
open(sys.argv[2], "w", encoding="utf-8").write(out); print("ok")
