#!/bin/bash
# C3/RG2: build the REGENERATED LessThanBit Defs/Steps/Body in a scratch tree (never over the landed
# files), build the golden ones separately, and diff the elaborated signatures (pp.explicit) and
# #print axioms of every Steps.stepN and bodyN.
# Usage: scratch_build.sh <phasec repo> <work dir> <deps LEAN_PATH file>   (GB10; ~2 min)
set -eu
R=$1; W=$2; DEPS=$(cat "$3"); L=CertiFFI/Generic/Card/LessThanBit
export PATH=$HOME/.elan/bin:$PATH
rm -rf "$W"; mkdir -p "$W"/{s,g}/$L "$W"/{out,outg}/$L
cd "$W"   # wsbudget watchdog: lean must run with cwd inside a declared dir
for f in Defs Steps Body; do (cd "$R" && git show HEAD:$L/$f.lean) > "$W/g/$L/$f.lean"; done
python3 -I "$R/tools/card-gen/regen.py" "$R" "$W/g/$L" "$W/s/$L" "$W/sig.lean"
b() { timeout 170 systemd-run --user --scope -q -p CPUQuota=400% env LEAN_PATH="$W/$3:$DEPS" \
        lean -j 2 --root="$W/$2" "$W/$2/$L/$1.lean" -o "$W/$3/$L/$1.olean" -i "$W/$3/$L/$1.ilean" 2>&1 \
        | grep -E "error" || true
      test -f "$W/$3/$L/$1.olean" || { echo "BUILD FAILED: $2/$1"; exit 1; }; }
for f in Defs Steps Body; do s0=$(date +%s); b $f s out; echo "scratch $f $(( $(date +%s) - s0 )) s"; done
for f in Defs Steps Body; do b $f g outg; done
for o in out outg; do env LEAN_PATH="$W/$o:$DEPS" timeout 170 lean "$W/sig.lean" > "$W/sig-$o.txt" 2>&1; done
cmp "$W/sig-out.txt" "$W/sig-outg.txt" && echo "SIGNATURES+AXIOMS IDENTICAL"
grep -o "depends on axioms: \[[^]]*\]" "$W/sig-out.txt" | sort | uniq -c
! grep -qi sorry "$W/sig-out.txt"
