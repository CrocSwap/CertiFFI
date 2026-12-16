#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# phasec land hook (lane 4, sve-c; Doug D1700/D1715; the OSWitness hook-v2 pattern). Installed by the
# integrator as .git/hooks/reference-transaction of ~/fleet/repos/phasec.
#
# Any update of refs/heads/master must pass on the EXACT new commit:
#  1. a registered git worktree whose HEAD is the new commit, clean (no modified or untracked files),
#     with every git package (lake-manifest.json) its own checkout at the pinned rev, clean;
#  2. `lake build <every lean_lib>` run HERE, by the hook, in that worktree: fleet.slice, nice 19, 12 GB, 4 threads,
#     175 s cap. A build that fails or exceeds 175 s refuses the land (the lander splits it; sve-v
#     2026-12-16). The hook's own log and wall time feed C-time;
#  3. the new commit's tools/gates.py (taken from the commit, not the worktree) with --root that
#     worktree, --build-log, --build-wall. Any check failing refuses the land.
#  0. tools/lock.tsv of the new commit has the sha256 pinned in $GIT_COMMON_DIR/phasec-lock.sha256
#     (outside the repo, integrator-owned; burn-3 F1), so a commit cannot change a check and relock it.
#     The lock pins gates.py, semantic.lean.in and this hook's source, so the gates.py taken from the
#     new commit is byte-identical to the pinned one unless the pin itself was changed (boss).
#     The lander's .lake/build is deleted before the build (its traces are not trusted).
# Deleting master is refused. Fail-closed: anything unexpected refuses. Every decision is appended to
# $GIT_COMMON_DIR/phasec-land.log (the hook log). It guards against mistakes, not a security boundary
# (core.hooksPath or a direct ref edit skips it).
[ "$1" = prepared ] || exit 0
z=0000000000000000000000000000000000000000
lake=$(command -v lake || echo "$HOME/.elan/bin/lake")
common=$(git rev-parse --git-common-dir)
logf="${PHASEC_LAND_LOG:-$common/phasec-land.log}"   # override only for tests
say() { echo "phasec: $*" >&2; echo "$(date -u +%FT%TZ) $*" >> "$logf"; }
pkgs_ok() {  # $1 = worktree: every git package at its manifest rev, its own checkout, clean
  python3 -I -c '
import json, os, subprocess, sys
w = sys.argv[1]
for p in json.load(open(os.path.join(w, "lake-manifest.json")))["packages"]:
    if p.get("type") != "git": continue
    d = os.path.join(w, ".lake", "packages", p["name"])
    g = lambda *a: subprocess.run(["git", "-C", d, *a], capture_output=True, text=True).stdout.strip()
    if not os.path.isdir(d) or os.path.realpath(g("rev-parse", "--show-toplevel")) != os.path.realpath(d) \
       or g("rev-parse", "HEAD") != p["rev"] or g("status", "--porcelain"): sys.exit(1)
' "$1"
}
rc=0
while read -r old new ref; do
  [ "$ref" = refs/heads/master ] || continue
  [ "$new" = "$z" ] && { say "deleting master is refused"; rc=1; continue; }
  w=""
  while read -r key val; do
    case $key in
      worktree) cand=$val ;;
      HEAD) if [ "$val" = "$new" ] && [ -z "$(git -C "$cand" status --porcelain 2>/dev/null)" ] && pkgs_ok "$cand"; then
              w=$cand; break; fi ;;
    esac
  done < <(git worktree list --porcelain)
  if [ -z "$w" ]; then
    say "master -> $new REFUSED: no clean registered worktree at $new with pinned packages"; rc=1; continue
  fi
  # burn-3 F1: the check code is the NEW commit's, so its lock must equal the integrator's pin, which
  # lives outside the repo (written only by the integrator on boss approval).
  pin="$common/phasec-lock.sha256"
  have=$(git show "$new:tools/lock.tsv" 2>/dev/null | sha256sum | cut -d" " -f1)
  if [ ! -s "$pin" ]; then
    say "master -> $new REFUSED: no lock pin $pin (integrator: write sha256 of the approved tools/lock.tsv)"; rc=1; continue
  fi
  if [ "$have" != "$(cut -d" " -f1 "$pin")" ]; then
    # name the locked files whose rows differ from the current master's lock (sve-v r1)
    changed=$(diff <(git show "$old:tools/lock.tsv" 2>/dev/null | sort) <(git show "$new:tools/lock.tsv" 2>/dev/null | sort) \
      | grep -E "^[<>]" | cut -f2 | sort -u | tr "\n" " ")
    say "master -> $new REFUSED: tools/lock.tsv ($have) differs from the integrator's pin; changed locked rows: ${changed:-unknown} (a relock needs boss approval and a new pin)"; rc=1; continue
  fi
  t=$(mktemp -d /tmp/phasec-gate.XXXXXX)
  if ! git archive "$new" tools/gates.py | tar -x -C "$t" 2>/dev/null || [ ! -f "$t/tools/gates.py" ]; then
    say "master -> $new REFUSED: the commit has no tools/gates.py"; rm -rf "$t"; rc=1; continue
  fi
  blog="$t/build.log"
  # every lean_lib of the commit's lakefile (defaultTargets may omit one; its modules must be built
  # for the semantic checks)
  libs=$(python3 -I - "$w/lakefile.toml" 2>/dev/null <<'PY'
import sys, tomllib
print(" ".join(l["name"] for l in tomllib.load(open(sys.argv[1], "rb")).get("lean_lib", [])))
PY
)
  if [ -z "$libs" ]; then
    say "master -> $new REFUSED: cannot read the lean_lib list of $w/lakefile.toml"; rm -rf "$t"; rc=1; continue
  fi
  # burn-3 r1: never trust the lander's CertiFFI build outputs (a cold CertiFFI build is seconds);
  # the package oleans stay trusted (their checkouts are at the pinned rev and clean, pkgs_ok)
  rm -rf "$w/.lake/build"
  s0=$(date +%s.%N)
  (cd "$w" && systemd-run --user --scope --quiet --slice=fleet.slice -p MemoryMax=12G \
      nice -n 19 env LEAN_NUM_THREADS=4 timeout 175 "$lake" build $libs) > "$blog" 2>&1
  brc=$?
  wall=$(python3 -c "import sys; print(f'{float(sys.argv[2]) - float(sys.argv[1]):.1f}')" "$s0" "$(date +%s.%N)")
  { echo "---- build $new in $w: rc=$brc wall=${wall}s"; grep -E "Built |error|Build completed" "$blog"; } >> "$logf"
  if [ $brc -ne 0 ]; then
    if [ $brc -eq 124 ]; then
      say "master -> $new REFUSED: hook build exceeded 175 s (split the land)"
    else
      say "master -> $new REFUSED: hook build failed (rc=$brc)"; tail -20 "$blog" >&2
    fi
    rm -rf "$t"; rc=1; continue
  fi
  if ! out=$(python3 -I "$t/tools/gates.py" --root "$w" --build-log "$blog" --build-wall "$wall" 2>&1); then
    say "master -> $new REFUSED: gates failed (root $w)"; echo "$out" >&2; echo "$out" >> "$logf"; rc=1
  else
    say "master -> $new admitted (build ${wall}s)"; echo "$out" >> "$logf"
  fi
  rm -rf "$t"
done
exit $rc
