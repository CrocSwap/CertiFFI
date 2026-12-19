#!/bin/bash
# G4: generate the synthetic card from golden/synth_spec.py with the CLI (no LessThanBit file as
# input) into a scratch tree, build Defs/Steps/Body/root/FrameSteps/Frame, and print the axioms of
# every generated lemma. Usage: synth_build.sh <phasec repo> <work dir> <deps LEAN_PATH file>
set -eu
R=$1; W=$2; DEPS=$(cat "$3"); C=CertiFFI/Programs/Signer/Function/Card; N=SynthCard
export PATH=$HOME/.elan/bin:$PATH
test ! -e "$W"; mkdir -p "$W/s/$C" "$W/out/$C/$N"
cd "$W"   # wsbudget watchdog: lean must run with cwd inside a declared dir
python3 -I "$R/CertiFFI/Programs/Signer/Checks/card-gen/cardgen.py" "$R/CertiFFI/Programs/Signer/Inputs/golden/synth_spec.py" "$W/s/$C" --synthetic
b() { if [ $1 = ROOT ]; then p=$C/$N; else p=$C/$N/$1; fi
      timeout 170 systemd-run --user --scope -q --slice=fleet.slice -p CPUQuota=400% -p MemoryMax=12G \
        env LEAN_NUM_THREADS=4 LEAN_PATH="$W/out:$DEPS" \
        lean -j 2 --root="$W/s" "$W/s/$p.lean" -o "$W/out/$p.olean" -i "$W/out/$p.ilean" 2>&1 \
        | grep -E "error" | head -5 | cut -c1-300 || true
      test -f "$W/out/$p.olean" || { echo "BUILD FAILED: $1"; exit 1; }; }
for f in Defs Steps Body ROOT FrameSteps Frame; do s0=$(date +%s); b $f; echo "built $f $(( $(date +%s) - s0 )) s"; done
NS=CertiFFI.Programs.Signer.Function.Card.$N
{ echo "import $NS.Frame"
  for t in $(grep -o "theorem step[0-9]* " "$W/s/$C/$N/Steps.lean" | cut -d' ' -f2); do echo "#print axioms $NS.Steps.$t"; done
  for t in $(grep -o "theorem user[0-9]* " "$W/s/$C/$N/FrameSteps.lean" | cut -d' ' -f2); do echo "#print axioms $NS.Steps.$t"; done
  for t in $(grep -o "theorem body[0-9]* " "$W/s/$C/$N/Body.lean" | cut -d' ' -f2); do echo "#print axioms $NS.$t"; done
  for t in $(grep -o "theorem frame[0-9A-Za-z]* " "$W/s/$C/$N/Frame.lean" | cut -d' ' -f2); do echo "#print axioms $NS.$t"; done
} > "$W/ax.lean"
env LEAN_PATH="$W/out:$DEPS" timeout 170 lean "$W/ax.lean" > "$W/ax.txt" 2>&1 || true
grep -o "depends on axioms: \[[^]]*\]" "$W/ax.txt" | sort | uniq -c
echo "lemmas: $(grep -c '#print' "$W/ax.lean")"
! grep -qi "sorry\|error" "$W/ax.txt"
