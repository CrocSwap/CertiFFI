#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# D2493 controls. Run after lake build from phasec root.
set -euo pipefail
tmp=$(mktemp -d .lake/ow-test.XXXXXXXX)
trap 'rm -f "$tmp/policy" "$tmp/Test.lean" "$tmp/out"; rmdir "$tmp"' EXIT
python3 -I - > "$tmp/policy" <<'POLICY'
from pathlib import Path
import runpy
gates = runpy.run_path("tools/gates.py")
root = Path.cwd()
template = Path("tools/semantic.lean.in").read_text()
# D2777/79 retired both selections. No exemption transfers to an entry card.
if gates["semantic_policy"](root)[1]:
    raise SystemExit("unexpected live selected path")
gates["instantiate_semantic"](root, template)

# Exercise the historical selectors only in owner_view's temporary projection.
t = gates["owner_view"](root) / "tools"
if t.resolve() == (root / "tools").resolve():
    raise SystemExit("selected fixture requires a private projection")
claims, policy = t / "claims.tsv", t / "semantic-policy.tsv"
program, _, runtime, *_ = gates["installation"](root)
original = claims.read_text()
base = policy.read_text()
paths = {runtime + ".card_v1C'_signer": "concl→∃k0∃ys∃ks.2→→.2→",
         runtime + ".card_v1C_launched_closed": "concl→∃k0∃ys∃ks.2.2→→.2→"}
def reject():
    try:
        gates["semantic_policy"](root)
    except ValueError:
        return
    raise SystemExit("invalid selected policy accepted")
for name, path in paths.items():
    policy.write_text(base + f"selected\t{name}\t{path}\n")
    reject()  # stale
    row = f"{name}\tShape\t{program}\t-\tfixture\t{{}}\tw\t-\tjoint\n"
    claims.write_text(original + row.format("SUSPENDED"))
    reject()
    claims.write_text(original + row.format("PROVED"))
    if gates["semantic_policy"](root)[1] != {name: path}:
        raise SystemExit("lost single selected path")
    original = claims.read_text()
policy.write_text(base + "".join(f"selected\t{name}\t{path}\n" for name, path in paths.items()))
if gates["semantic_policy"](root)[1] != paths:
    raise SystemExit("historical selectors did not round-trip")
print(gates["instantiate_semantic"](root, template))
duplicate = next(iter(paths.values()))
policy.write_text(base + "".join(f"selected\t{name}\t{duplicate}\n" for name in paths))
reject()
POLICY
{
    echo 'import Lean'
    echo 'import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SelectedOw'
    echo 'import CertiFFI.Programs.Signer.Function.Runtime.Proofs.CardClosedWitness'
    echo 'open Lean Meta'
    sed -n '/^def phasecModOf /,/^$/p; /^def phasecMkExists /,/^\/-- Doug D2171: a 64-bit/{ /^\/-- Doug D2171: a 64-bit/!p; }' "$tmp/policy"
    echo
    cat "$(dirname "$0")/selected-ow-controls.lean.in"
} > "$tmp/Test.lean"
lake env lean -j2 -M11264 -EhasSorry "$tmp/Test.lean" | tee "$tmp/out"
test "$(grep -c '^D2493 PASS ' "$tmp/out")" = 2
