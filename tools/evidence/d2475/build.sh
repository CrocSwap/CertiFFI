#!/bin/sh
# D2475 evidence rebuild. OSW=<irqw/tagclose 6b3a0b7 build lib>, CFFI=<CertiFFI oleans of this branch
# built against OSW>, ISAW=<IsaWitness v0.1 package>. Run from this directory.
set -eu
: "${OSW:?}" "${CFFI:?}" "${ISAW:?}"
export LEAN_PATH=$PWD:$CFFI:$OSW:$ISAW/.lake/build/lib/lean:$ISAW/model/.lake/build/lib/lean
for f in Bridge QPre QWalk QOffset QFrame Old Fixed TagDefs TagTest TagMap TagCoverage TagPatch Probe CardQ IrqWindow; do
  timeout 165 lean --root=. -o $f.olean $f.lean
done
lean ProbeW.lean
