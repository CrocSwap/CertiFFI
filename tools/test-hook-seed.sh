#!/usr/bin/env bash
# Warm-seed check (Doug D2188; seed_save / seed_restore in reference-transaction.sh): a fake worktree
# and common dir under a fresh mktemp -d. "ok" must come back warm with the admitted files; every
# other case must come back cold with no .lake/build left behind (a stale, foreign or tampered seed is
# never used), and a lander's own planted .lake/build never survives.
set -u
L=$(git -C "$(dirname "$0")" rev-parse --show-toplevel) && [ -n "$L" ] && [ -f "$L/tools/reference-transaction.sh" ] || { echo "test-hook-seed: cannot find the worktree; refusing"; exit 2; }
T=$(mktemp -d /tmp/test-hook-seed.XXXXXX) && [ -n "$T" ] && [ -d "$T" ] || { echo "test-hook-seed: mktemp failed"; exit 2; }
echo $$ > "$T/.test-hook-seed-owned"
for f in wipe seed_manifest seed_restore seed_save; do source <(sed -n "/^$f()/,/^}/p" "$L/tools/reference-transaction.sh"); done
C=$T/common; W=$T/w; mkdir -p $C $W/.lake/build/lib/lean/A $W/A; echo src > $W/A/X.lean
A=1111111111111111111111111111111111111111; B=2222222222222222222222222222222222222222
echo olean > $W/.lake/build/lib/lean/A/X.olean; echo trace > $W/.lake/build/lib/lean/A/X.trace
fails=0
check() {  # $1 = case, $2 = expected verdict prefix (warm|cold), $3 = verdict
  local ok=1
  case $3 in "$2"*) ;; *) ok=0 ;; esac
  if [ "$2" = warm ]; then [ "$(cat $W/.lake/build/lib/lean/A/X.olean 2>/dev/null)" = olean ] || ok=0
  else [ -e $W/.lake/build ] && ok=0; fi
  [ -e $W/.lake/build/evil ] && ok=0
  if [ $ok = 1 ]; then echo "PASS $1: $3"; else echo "MISS $1: $3"; fails=$((fails + 1)); fi
}
plant() { mkdir -p $W/.lake/build; echo x > $W/.lake/build/evil; }
v=$(seed_restore $W $A $C); check "no seed" cold "$v"
echo "save: $(seed_save $W $A $C "$(seed_manifest $W/.lake/build)")"   # nothing to copy: refused
mkdir -p $W/.lake/build/lib/lean/A; echo olean > $W/.lake/build/lib/lean/A/X.olean; echo trace > $W/.lake/build/lib/lean/A/X.trace
m=$(seed_manifest $W/.lake/build); echo late > $W/.lake/build/lib/lean/A/X.olean   # written after the build (MED-1)
v=$(seed_save $W $A $C "$m"); case $v in "not seeded: .lake/build changed"*) echo "PASS build changed between build and save: $v" ;; *) echo "MISS late write seeded: $v"; fails=$((fails + 1)) ;; esac
echo olean > $W/.lake/build/lib/lean/A/X.olean
echo y > $W/.lake/build/lib/lean/A/Gone.olean; mkdir -p $W/.lake/build/ir/A $W/.lake/build/other; echo c > $W/.lake/build/ir/A/Gone.c; echo c > $W/.lake/build/ir/A/X.c; echo o > $W/.lake/build/other/f
echo "save: $(seed_save $W $A $C "$(seed_manifest $W/.lake/build)")"
[ -z "$(find $C/phasec-seed/$A -perm /222 -type f)" ] && echo "PASS seed is read-only" || { echo "MISS seed is writable"; fails=$((fails + 1)); }
plant; v=$(seed_restore $W $A $C); check "ok (lander's planted build dropped)" warm "$v"
[ ! -e $W/.lake/build/lib/lean/A/Gone.olean ] && [ ! -e $W/.lake/build/ir/A/Gone.c ] && [ ! -e $W/.lake/build/other/f ] && [ -e $W/.lake/build/ir/A/X.c ] \
  && echo "PASS orphan outputs pruned (deleted module, non-lib file), live module kept (MED-2)" || { echo "MISS orphan prune"; fails=$((fails + 1)); }
[ -w $W/.lake/build/lib/lean/A/X.olean ] && echo "PASS restored copy is writable for lake" || { echo "MISS restored copy read-only"; fails=$((fails + 1)); }
plant; v=$(seed_restore $W $B $C); check "stale seed (master moved without the hook)" cold "$v"
S=$C/phasec-seed/$A/build
chmod u+w $S/lib/lean/A/X.olean; echo evil >> $S/lib/lean/A/X.olean; chmod a-w $S/lib/lean/A/X.olean
plant; v=$(seed_restore $W $A $C); check "seed olean edited in place" cold "$v"
chmod u+w $S/lib/lean/A/X.olean; echo olean > $S/lib/lean/A/X.olean; chmod a-w $S/lib/lean/A/X.olean
v=$(seed_restore $W $A $C); check "restored seed" warm "$v"
chmod u+w $S/lib/lean/A; echo y > $S/lib/lean/A/Y2.olean; chmod a-w $S/lib/lean/A
plant; v=$(seed_restore $W $A $C); check "file added to the seed" cold "$v"
chmod u+w $S/lib/lean/A; rm $S/lib/lean/A/Y2.olean; ln -s /etc/passwd $S/lib/lean/A/L; chmod a-w $S/lib/lean/A
plant; v=$(seed_restore $W $A $C); check "symlink in the seed" cold "$v"
chmod u+w $S/lib/lean/A; rm $S/lib/lean/A/L; chmod a-w $S/lib/lean/A
read -r s h < $C/phasec-seed.pin; echo "$s 0000$h" > $C/phasec-seed.pin
plant; v=$(seed_restore $W $A $C); check "pin manifest hash changed" cold "$v"
echo "$s $h" > $C/phasec-seed.pin
mkdir -p $T/foreign; cp -a $S $T/foreign/build; chmod -R u+w $T/foreign; echo other > $T/foreign/build/lib/lean/A/X.olean
chmod -R u+w $C/phasec-seed/$A; rm -rf $C/phasec-seed/$A/build; cp -a $T/foreign/build $C/phasec-seed/$A/build
plant; v=$(seed_restore $W $A $C); check "foreign build swapped into the seed dir" cold "$v"
v=$(seed_restore $W $A $C); [ -e $W/.lake/build ] && rm -rf $W/.lake/build
mkdir -p $W/.lake/build/lib/lean/A; echo olean > $W/.lake/build/lib/lean/A/X.olean; echo trace > $W/.lake/build/lib/lean/A/X.trace
echo "save: $(seed_save $W $B $C "$(seed_manifest $W/.lake/build)")"
[ ! -e $C/phasec-seed/$A ] && [ -d $C/phasec-seed/$B/build ] && echo "PASS older seed removed on save" || { echo "MISS older seed kept"; fails=$((fails + 1)); }
v=$(seed_restore $W $B $C); check "new seed" warm "$v"
[ "$(cat $T/.test-hook-seed-owned 2>/dev/null)" = $$ ] && { chmod -R u+w $T; rm -rf -- "$T"; }
echo "test-hook-seed: $([ $fails = 0 ] && echo OK || echo "$fails failures")"
exit $((fails > 0))
