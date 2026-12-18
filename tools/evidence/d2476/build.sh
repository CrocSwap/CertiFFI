#!/bin/sh
# From this directory, with the compiled dependencies listed in README.md.
set -eu
: "${OSW:?set OSW to the patched OSWitness build lib}"
: "${ISAW:?set ISAW to the IsaWitness package root}"
sha256sum -c sources.sha256
out=$(mktemp -d "${PWD}/.random.XXXXXXXX")
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH=$out:$OSW:$ISAW/.lake/build/lib/lean:$ISAW/model/.lake/build/lib/lean
export LEAN_NUM_THREADS=2
for f in RandomState RandomControl RandomWalk RandomMemory RandomOutcome RandomContrast ProbeRandom
do
  echo "$f"
  timeout 165 /usr/bin/time -f 'wall=%e cpu=%U+%S rss=%M' lean --root=. -o "$out/$f.olean" "$f.lean"
done
