#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# D2493 controls. Run after lake build from phasec root.
set -euo pipefail
tmp=$(mktemp -d .lake/ow-test.XXXXXXXX)
trap 'rm -f "$tmp/Test.lean" "$tmp/out"; rmdir "$tmp"' EXIT
{
    echo 'import Lean'
    echo 'import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SelectedOw'
    echo 'import CertiFFI.Programs.Signer.Function.Runtime.Proofs.CardClosedWitness'
    echo 'open Lean Meta'
    sed -n '/^def phasecModOf /,/^$/p; /^def phasecMkExists /,/^\/-- Doug D2171: a 64-bit/{ /^\/-- Doug D2171: a 64-bit/!p; }' tools/semantic.lean.in
    echo
    cat tools/selected-ow-controls.lean.in
} > "$tmp/Test.lean"
lake env lean -j2 -M11264 -EhasSorry "$tmp/Test.lean" | tee "$tmp/out"
test "$(grep -c '^D2493 PASS ' "$tmp/out")" = 2
