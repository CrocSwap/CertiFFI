# SPDX-License-Identifier: Apache-2.0
"""Collect the selected visits at both inhabited entry states."""
from generate import PROGRAM, require
from walk_gen.ct0 import _camel_name
from call_read import fixture_residue
from call_visit import leaf_mode


def emit(census, specs, schedules, rows):
    ns = PROGRAM.kernel + ".CallSafety.Gen"
    deps, fields, witnesses, helpers = [], [], [], []
    selected = sorted(census["selected"])
    require(selected and len(set(selected)) == len(selected), "missing or duplicate trial site")
    for c, w in selected:
        row = rows[c, w]
        key = f"{c}_{w}"
        require((row["caller"], row["word"], row["target"]) == (c, w, census["edges"][c, w]),
                "selector disagrees with reached call")
        spec = specs[c]
        owner = _camel_name(spec.symbol)
        target = schedules[specs[row["target"]].symbol]
        if row["count"] == 1:
            require(not spec.scalars, "scalar entry arguments required")
            site = f"(Entries.{spec.symbol}).site"
            actual = (f"({site}.context i) scope (Standalone.{owner}.fixture Shared.args.ret) "
                      f"({site}.start i)")
            deps.append(f"Visit{key}")
            fields.append(f"  site{key} : Visit{key}.Checked {actual}")
            witnesses.append(f"Visit{key}.inhabitedVisit i")
            if leaf_mode(target) == "bytes":
                deps.append(f"Read{key}")
                residue = fixture_residue(row, spec)
                fields.append(f"  reads{key} : Read{key}.Observed {actual} {residue}")
                witnesses.append(f"Read{key}.inhabitedReads i")
        else:
            require(type(row["count"]) is int and row["count"] > 1 and len(spec.scalars) == 1,
                    "expected a positive indexed call with one public selector")
            scalar, = spec.scalars
            require(scalar.bits == 64 and scalar.domain == f"{scalar.name} < 16",
                    "unregistered public selector domain")
            deps.append(f"Loop{key}")
            site = f"(Entries.{spec.symbol} x hx).site"
            helpers.append(f"""def visits{key} (i : Fin 2) (x : BitVec 64) (hx : x.toNat < 16) :=
  let d := schedule{key} ({site}.context i) scope
    (Standalone.{owner}.fixture Shared.args.ret x) ({site}.start i)
  d.Done ∧ ∀ j < {row["count"]}, d.Seen j

theorem allVisits{key} (i : Fin 2) (x : BitVec 64) (hx : x.toNat < 16) : visits{key} i x hx := by
  obtain ⟨h,initial,_⟩ := start{c} x hx i
  have proof := loop{key} (c := {site}.context i) rfl h initial
  exact ⟨proof,proof.seen⟩
""")
            fields.append(f"  site{key} : ∀ x hx, visits{key} i x hx")
            witnesses.append(f"allVisits{key} i")

    imports = "\n".join(f"public import {ns}.{m}" for m in deps)
    return f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
{imports}

@[expose] public noncomputable section
namespace {ns}.Trial
open {PROGRAM.card}
open Shared.FunctionEntry
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

{chr(10).join(helpers)}
structure Coverage (i : Fin 2) : Prop where
{chr(10).join(fields)}

theorem covered (i : Fin 2) : Coverage i :=
  ⟨{("," + chr(10) + "   ").join(witnesses)}⟩

end {ns}.Trial
end
"""
