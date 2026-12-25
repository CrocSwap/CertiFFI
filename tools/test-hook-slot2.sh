#!/usr/bin/env bash
# Second early-build slot (Doug D3847): the hook's own functions on a toy Lake project and on empty repositories. Needs lake, git, systemd-run.
set -u
H=$(realpath -- "$(dirname "$0")/reference-transaction.sh"); T=$(mktemp -d /tmp/test-hook-slot2.XXXXXX) || exit 2; trap 'chmod -R u+w "${T:?}"; rm -rf -- "${T:?}"' EXIT
fails=0; is() { if [[ $2 == $3 ]]; then echo "PASS $1"; else echo "MISS $1: got '$2', want '$3'"; fails=$((fails+1)); fi; }
source <(sed -n '/^[a-z_]*() {/,/^}/p' "$H" | sed -n '/^\(seed_manifest\|seed_restore\|seed_save\|unlanded\|slot_busy\|base_of\|mem_bad\|own_drop\|own_keep\|start_from\|merge_own\|prep_path\|wipe\)() {/,/^}/p')
source <(grep -E '^(extra_hash|pin_of|avail_mib)\(\)' "$H")
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
W=$T/w; C=$T/common; E=$T/x; mkdir -p "$W/Toy" "$W/tools" "$C" "$E"; cd "$W" || exit 2; echo k > "$E/key"; echo 1 > "$E/wall"; echo b > "$E/build.log"
git init -q .; printf 'name = "Toy"\ndefaultTargets = ["Toy"]\n[[lean_lib]]\nname = "Toy"\n' > lakefile.toml; echo leanprover/lean4:v4.35.0 > lean-toolchain; printf '.lake/\nToy/Gen.lean\n/lake-manifest.json\n' > .gitignore
mod() { printf '%s\n' "${@:2}" > "Toy/$1.lean"; }          # Side: only the base changes it; Own: only the own build does
mod Leaf 'def leaf := 0'; mod Side 'import Toy.Leaf' 'def side := leaf + 1'; mod Own 'import Toy.Leaf' 'def own := leaf + 1'
mod Both 'import Toy.Side' 'import Toy.Own' 'def both := side + own'          # imports a module of each side
mod OwnUp 'import Toy.Own' 'theorem ownUp : own = own := rfl'; mod SideUp 'import Toy.Side' 'theorem sideUp : side = side := rfl'
mod Mixed 'import Toy.Own' 'def mixed := own + 1'                              # its file changes on the base side, its import on the own side
echo 10 > tools/data.txt; echo 1 > table.csv; mod Reads 'import Toy.Own' 'def reads := include_str "../tools/data.txt"'   # the data file changes on the base side; Lake does not see it
mod Gen 'def gen := 0'; mod GenUp 'import Toy.Gen' 'def genUp := gen'          # Gen is generated: git does not know it
printf 'import Toy.%s\n' Leaf Side Own Both OwnUp SideUp Mixed Reads GenUp > Toy.lean
git add -A; git commit -qm m0; m0=$(git rev-parse HEAD); git branch -f master 2>/dev/null; git checkout -q --detach
lk() { LAKE_ARTIFACT_CACHE=false LEAN_NUM_THREADS=1 lake build Toy 2>&1 | grep -oE 'Built Toy[.A-Za-z]*' | sed 's/Built //' | sort | tr '\n' ' '; find .lake/build -name '*.setup.json' -delete; }
outs() { (cd "$1" && find . -type f ! -name '*.trace' -print0 | LC_ALL=C sort -z | xargs -0 sha256sum); }
lk > /dev/null; is "toy seed" "$(seed_save "$W" "$m0" "$C" "$(seed_manifest .lake/build)")" "seeded*"
own_side() { mod Own 'import Toy.Leaf' 'def own := leaf + 100'; mod Gen 'def gen := 7'; }
base_side() { mod Side 'import Toy.Leaf' 'def side := leaf + 50'; mod Mixed 'import Toy.Own' 'def mixed := own + 2'; echo 20 > tools/data.txt; }
own_side; git commit -qam own; o=$(git rev-parse HEAD); is "own build" "$(lk)" "Toy Toy.Both Toy.Gen Toy.GenUp Toy.Mixed Toy.Own Toy.OwnUp Toy.Reads "
seed_save "$W" "$o" "$C" "$(seed_manifest .lake/build)" phasec-ready2 "$E" > /dev/null; is "own build stored" "$(pin_of "$C" 2)" "$o"
git checkout -q "$m0"; mod Gen 'def gen := 0'; base_side; git commit -qam base; m1=$(git rev-parse HEAD); git branch -f master "$m1"; rm -rf .lake/build; seed_restore "$W" "$m0" "$C" > /dev/null; lk > /dev/null
seed_save "$W" "$m1" "$C" "$(seed_manifest .lake/build)" > /dev/null; is "new master is the seed" "$(cut -d' ' -f1 "$C/phasec-seed.pin")" "$m1"
own_side; git commit -qam own-rebased; n=$(git rev-parse HEAD); rm -rf .lake/build; lk > /dev/null; outs .lake/build > "$T/cold"
rm -rf .lake/build; seed_restore "$W" "$m1" "$C" > /dev/null; is "without --reuse, built again" "$(lk)" "Toy Toy.Both Toy.Gen Toy.GenUp Toy.Mixed Toy.Own Toy.OwnUp Toy.Reads "
reuse=1; own_keep "$C" 2; is "own_keep: no longer ready" "$(pin_of "$C" 2)" ""; is "  but still unlanded" "$(unlanded "$C" 2)" "$o"
v=$(start_from "$W" "$m1" "$C" 2 "" "$n"); echo "     $v"; is "--reuse starts from both" "$v" "warm ${m1:0:12}*own ${o:0:12}: 5 modules taken over*"
is "only what both sides touched is built again; so is the reader of a file" "$(lk)" "Toy Toy.Both Toy.Mixed Toy.Reads "
outs .lake/build > "$T/reused"; is "same files as a build from nothing" "$(diff "$T/cold" "$T/reused" | grep -c '^[<>]')" 0
# only a proof differs from the own build: the modules above it are not built again (24 Dec: 1576 of them were)
( W=$T/p; C=$T/pc; mkdir -p "$W/Toy" "$C"; cp lean-toolchain lakefile.toml "$W/" 2>/dev/null; cp lake-manifest.json "$W/" 2>/dev/null; cd "$W"; git init -q .; echo .lake > .gitignore
  prf() { printf 'module\n@[expose] public def base := %s\npublic theorem small : 1 + 1 = 2 := by %s\n' "$1" "$2" > Toy/Prf.lean; }
  prf 1 rfl; printf 'module\npublic import Toy.Prf\npublic def up := base + 1\n' > Toy/Up.lean; printf 'module\npublic import Toy.Up\npublic def top := up + 1\n' > Toy/Top.lean; printf 'module\npublic import Toy.Top\n' > Toy.lean
  git add -A; git commit -qm p0; b=$(git rev-parse HEAD); lk > /dev/null; seed_save "$W" "$b" "$C" "$(seed_manifest .lake/build)" > /dev/null
  prf 2 rfl; git commit -qam p1; o=$(git rev-parse HEAD); is "proof case: own build" "$(lk)" "Toy Toy.Prf Toy.Top Toy.Up "; seed_save "$W" "$o" "$C" "$(seed_manifest .lake/build)" phasec-ready2 "$E" > /dev/null
  prf 2 decide; git commit -qam p2; n=$(git rev-parse HEAD); rm -rf .lake/build; lk > /dev/null; outs .lake/build > "$T/pcold"; rm -rf .lake/build
  reuse=1; own_keep "$C" 2; start_from "$W" "$b" "$C" 2 "" "$n"; is "proof case: only the changed module is built" "$(lk)" "Toy.Prf "
  outs .lake/build > "$T/preused"; is "proof case: same files as a build from nothing" "$(diff "$T/pcold" "$T/preused" | grep -c '^[<>]')" 0; echo "$fails" > "$T/pfails" )
fails=$(cat "$T/pfails")
is "nothing left beside the build" "$([ -e .lake/build-own ] && echo left)" ""
# stores that must not be used
v=$(start_from "$W" "$m0" "$C" 2 "" "$n"); is "base has no store: own build alone" "$v" "warm ${o:0:12}*own build only"
f=$C/phasec-own2/$o/build/lib/lean/Toy/Own.olean; chmod u+w "$f"; cp "$f" "$T/f"; echo x >> "$f"; v=$(start_from "$W" "$m1" "$C" 2 "" "$n"); is "changed file in the own build: base only" "$v" "warm ${m1:0:12}*own build not used (cold: the seed copy does not hash*"; cp "$T/f" "$f"; chmod a-w "$f"
echo y >> "$C/phasec-own2/$o/key"; v=$(start_from "$W" "$m1" "$C" 2 "" "$n"); is "changed key: base only" "$v" "warm ${m1:0:12}*own build not used (cold: key or build log*"; echo k > "$C/phasec-own2/$o/key"
printf '\n# x\n' >> lakefile.toml; git commit -qam lakefile; n2=$(git rev-parse HEAD); v=$(start_from "$W" "$m1" "$C" 2 "" "$n2"); is "changed lakefile: nothing is taken over" "$v" "*: 0 modules taken over*"; git checkout -q "$n"
echo 2 > table.csv; git commit -qam table; n3=$(git rev-parse HEAD); v=$(start_from "$W" "$m1" "$C" 2 "" "$n3"); is "changed file that a macro might read: nothing is taken over" "$v" "*: 0 modules taken over*"; git checkout -q "$n"
# killed between the steps of own_keep, and a build killed before it was stored
own_drop "$C" 2; is "own_drop" "$(ls "$C" | grep -c own)" 0
save2() { own_drop "$C" 2; rm -rf .lake/build; seed_restore "$W" "$m1" "$C" > /dev/null; seed_save "$W" "$o" "$C" "$(seed_manifest .lake/build)" phasec-ready2 "$E" > /dev/null; }
for k in 1 2; do save2; ( i=0; mv() { command mv "$@"; i=$((i+1)); [ $i != $k ] || kill -9 $BASHPID; }; own_keep "$C" 2 ) > /dev/null 2>&1; own_keep "$C" 2
  is "own_keep killed after step $k: the next call finishes it" "$(pin_of "$C" 2)|$(cut -d' ' -f1 "$C/phasec-own2.pin")|$(ls "$C/phasec-own2")" "|$o|$o"; done
save2; ( cp() { command cp "$@"; kill -9 $BASHPID; }; seed_save "$W" "$n" "$C" "$(seed_manifest .lake/build)" phasec-ready2 "$E" ) > /dev/null 2>&1; is "build killed while it is stored: pin still names the old one" "$(pin_of "$C" 2)" "$o"
# a half-made copy of a read-only store (the store goes away, or the call is killed) must not stay or block the next build
cp() { command cp "$@"; chmod a-w "$W/.lake/build/lib/lean/Toy"; return 1; }; v=$(seed_restore "$W" "$m1" "$C"); unset -f cp; is "copy failed half way: cold, nothing left" "$v $([ -e .lake/build ] && echo left)" "cold: copying the seed failed "
( cp() { command cp "$@"; kill -9 $BASHPID; }; seed_restore "$W" "$m1" "$C" ) > /dev/null 2>&1; is "copy killed: read-only folders are left" "$(find .lake/build -type d ! -perm -200 | wc -l | sed 's/^0$/none/')" "[1-9]*"; v=$(seed_restore "$W" "$m1" "$C"); is "  the next copy works" "$v" "warm*"
mkdir -p "$T/far"; echo k > "$T/far/f"; chmod a-w "$T/far/f"; wipe .lake/build; ln -s "$T/far" .lake/build; wipe .lake/build; is "wipe: a link goes, its target stays as it was" "$([ -e .lake/build ] || echo gone) $(stat -c %a "$T/far/f")" "gone 4*"
# base, memory, paths
own_drop "$C" 2; rm -f "$C/phasec-ready2.pin"; echo "$o h x" > "$C/phasec-ready.pin"; is "base: other slot's commit does not sit on master" "$(base_of "$C" "" "$n")" "$m1"
echo "$n h x" > "$C/phasec-ready.pin"; is "base: stacked on the other slot's ready commit" "$(base_of "$C" "" "$n2")" "$n"; is "base: not on it" "$(base_of "$C" "" "$o")" "$m1"
avail_mib() { echo $((100*1024)); }; scope_anon_mib() { echo $((10*1024)); }
is "memory: slot 2 alone, 60 stay free" "$(mem_bad 40 "" 2)" ""; is "memory: slot 2, only 39 stay free" "$(avail_mib() { echo $((71*1024)); }; mem_bad 32 "" 2)" "only 39 GiB*need 40"
is "memory: other may still take 30, 38 stay free" "$(mem_bad 32 "c 40 u" 2)" ""; is "memory: both at their limits leave 15" "$(avail_mib() { echo $((77*1024)); }; mem_bad 32 "c 40 u" 2)" "only 15 GiB*both reach their limits, need 16"
is "memory: slot 1 is asked only for the worst case" "$(avail_mib() { echo $((60*1024)); }; mem_bad 40 "c 14 u" "")" ""; is "memory: a land in the other slot does not count" "$(mem_bad 32 "c 0 -" 2)" ""
scope_anon_mib() { [ "$1" = right ] && echo $((39*1024)) || echo 0; }; is "memory: asks the scope of the lock file" "$(avail_mib() { echo $((75*1024)); }; mem_bad 32 "c 40 right" 2)" ""
( exec 8>>"$C/phasec-prep.lock"; flock 8; echo "$n 40 u" > "$C/phasec-prep.lock"; sleep 3 ) & sleep 1; is "busy slot is named" "$(slot_busy "$C" "")" "$n 40 u"; wait; is "free slot is not" "$(slot_busy "$C" "")" ""
# the command itself, in an empty repository
G=$T/g; git init -q "$G"; cd "$G" || exit 2; git commit -q --allow-empty -m a; git branch -f master 2>/dev/null; m=$(git rev-parse HEAD); git checkout -q --detach; git commit -q --allow-empty -m b; b=$(git rev-parse HEAD); git checkout -q --orphan z; git commit -q --allow-empty -m c; c=$(git rev-parse HEAD); git checkout -q --detach
cp "$H" .git/hooks/reference-transaction; chmod +x .git/hooks/reference-transaction; K=$G/.git/hooks/reference-transaction; git update-ref refs/heads/master "$m" 2>/dev/null
for a in "--slot 3 $b" "--slot 2" "--slot 2 --cpus 0-3 $b" "--slot 2 --cpus 1 $b" "--slot 2 --cpus x $b" "--slot 2 --cpus" "--slot 2 --mem 41 $b" "--slot 2 --mem 7 $b" "--slot 2 --mem 08 $b" "--replace --reuse $b" "--x $b" "$b $b"; do bash "$K" prebuild $a > /dev/null 2>&1 < /dev/null; is "bad call '${a//$b/B}'" $? 2; done
is "slot 2 without a tree" "$(bash "$K" prebuild --slot 2 "$b" 2>&1 < /dev/null | grep -c 'no usable tree\|GiB')" 1
is "slot 2, not on master" "$(bash "$K" prebuild --slot 2 "$c" 2>&1 < /dev/null | grep -c 'does not sit on master')" 1
echo "$b h x" > .git/phasec-ready.pin; bash "$K" prebuild --slot 2 "$b" > "$T/out" 2>&1 < /dev/null; is "commit that slot 1 holds" "$? $(grep -c 'the other slot has it' "$T/out")" "2 1"; is "  slot 1's pin untouched" "$(cat .git/phasec-ready.pin)" "$b h x"
rm .git/phasec-ready.pin; echo "$b h x" > .git/phasec-ready2.pin; bash "$K" prebuild "$b" > "$T/out" 2>&1 < /dev/null; is "commit that slot 2 holds" "$? $(grep -c 'the other slot has it' "$T/out")" "2 1"
own2() { mkdir -p ".git/phasec-ready$1/$b"; echo "$2 l p t" > ".git/phasec-ready$1/$b/key"; echo "$b h x" > ".git/phasec-ready$1.pin"; }
own2 2 "$m"; bash "$K" prebuild --slot 2 "$b" > "$T/out" 2>&1 < /dev/null; is "stored on the present base: there already" "$? $(grep -c 'is there already' "$T/out")" "2 1"
own2 2 "$c"; bash "$K" prebuild --slot 2 "$b" > "$T/out" 2>&1 < /dev/null; is "stored on an old base: not 'there already'" "$(grep -c 'is there already' "$T/out")" 0; is "  it is what the next build starts from" "$(cut -d' ' -f1 .git/phasec-own2.pin) $([ -e .git/phasec-ready2.pin ] && echo ready)" "$b "; rm -rf .git/phasec-own2 .git/phasec-own2.pin
own2 "" "$m"; is "nightly: a usable result stops it" "$(bash "$K" rebuild 2>&1 < /dev/null | grep -c 'waits for its land')" 1; own2 "" "$c"; is "nightly: a result on an old base does not, and stays" "$(bash "$K" rebuild 2>&1 < /dev/null | grep -c 'waits for its land') $(pin_of .git "")" "0 $b"; rm -rf .git/phasec-ready .git/phasec-ready.pin
echo /tmp > .git/phasec-prep.path; echo /tmp > .git/phasec-prep2.path; is "one tree for both slots is refused" "$(cd "$G" && prep_path .git 2)" ""
[ $fails = 0 ] && echo "ALL PASS" || { echo "$fails MISSED"; exit 1; }
