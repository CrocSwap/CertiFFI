#!/bin/bash
# C3/RG2: build the REGENERATED LessThanBit card files in a scratch tree (never over the landed
# files), build the landed (golden) ones separately, and diff the elaborated signatures
# (pp.explicit) and #print axioms of every generated lemma.
# Usage: scratch_build.sh <phasec repo> <work dir> <deps LEAN_PATH file> <absolute V1 ELF> <legacy git ref> <ref card directory>
#   ref with Frame.lean (e.g. lane2-frame, IsaWitness >= f8af41eed) also covers FrameSteps/Frame.
set -eu
R=$1; W=$2; DEPS=$(cat "$3"); V1=$4; REF=$5; C=$6; L=$C/LessThanBit
export PATH=$HOME/.elan/bin:$PATH
test ! -e "$W"; mkdir -p "$W"/{s,g}/$L "$W"/{out,outg}/$L
cd "$W"   # wsbudget watchdog: lean must run with cwd inside a declared dir
MODS="Defs Steps Body"
if (cd "$R" && git cat-file -e $REF:$L/Frame.lean 2>/dev/null); then MODS="$MODS Progress ROOT FrameSteps Frame"; fi
for f in $MODS; do
  if [ $f = ROOT ]; then p=$C/LessThanBit.lean; else p=$L/$f.lean; fi
  (cd "$R" && git show $REF:$p) > "$W/g/$p"; cp "$W/g/$p" "$W/s/$p"
done
python3 -I "$R/CertiFFI/Programs/Signer/Checks/card-gen/regen.py" "$R" "$W/g/$L" "$W/s/$L" "$W/sig.lean" "$V1" "$C"
b() { if [ $1 = ROOT ]; then p=$C/LessThanBit; else p=$L/$1; fi
      timeout 170 systemd-run --user --scope -q --slice=fleet.slice -p CPUQuota=400% -p MemoryMax=12G \
        env LEAN_NUM_THREADS=4 LEAN_PATH="$W/$3:$DEPS" \
        lean -j 2 --root="$W/$2" "$W/$2/$p.lean" -o "$W/$3/$p.olean" -i "$W/$3/$p.ilean" 2>&1 \
        | grep -E "error" || true
      test -f "$W/$3/$p.olean" || { echo "BUILD FAILED: $2/$1"; exit 1; }; }
for f in $MODS; do s0=$(date +%s); b $f s out; echo "scratch $f $(( $(date +%s) - s0 )) s"; done
for f in $MODS; do b $f g outg; done
for o in out outg; do env LEAN_PATH="$W/$o:$DEPS" timeout 170 lean "$W/sig.lean" > "$W/sig-$o.txt" 2>&1; done
cmp "$W/sig-out.txt" "$W/sig-outg.txt" && echo "SIGNATURES+AXIOMS IDENTICAL"
grep -o "depends on axioms: \[[^]]*\]" "$W/sig-out.txt" | sort | uniq -c
! grep -qi "sorry\|error" "$W/sig-out.txt"
