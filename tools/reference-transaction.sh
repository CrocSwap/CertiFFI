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
#  -. No symlink under .lake/packages/<p> resolves outside <p>, and no file under a .lake/build of <p>
#     is hard-linked (sve-v r4/r5, rule 6): the package oleans must be the package's own plain files,
#     not links into a worktree that moves or an inode shared with another tree. Every git package
#     must be linked to its registered sealed store (below; burn-3 post-land): a package with its own
#     .lake is refused, whatever stamp it carries.
#     Shared store (Doug D1748): <p>/.lake and <p>/model/.lake may instead be symlinks into the sealed
#     store P of the registry row (<p>, rev); the registry path and sha256 come from the integrator pin
#     $GIT_COMMON_DIR/phasec-pkgreg.sha256. WHAT IS HASHED PER LAND (burn-3 S2): the trace files
#     (P.traces.sha256, each verified) and the two manifest files themselves. Olean/ilean/ir content
#     is NOT hashed per land (14 GB): it is protected by the seal, i.e. no write bits (rule 5) and
#     no ctime after the seal epoch (rule 7), which a same-uid process cannot rewind. P.all.sha256 is
#     verified file by file only at registration and on audit.
#  4. After the build and gates, the worktree state, packages, lock rows and package/store checks
#     are re-run (burn-3 S1); a change during the land refuses it.
#  0. tools/lock.tsv of the new commit has the sha256 pinned in $GIT_COMMON_DIR/phasec-lock.sha256
#     (outside the repo, integrator-owned; burn-3 F1), so a commit cannot change a check and relock it.
#     The hook itself (burn-3 F1b; not gates.py, whose G-lock could be disabled) then checks every row
#     of that lock against the new commit's objects: each `file` row's hash, and every file under a
#     `frozen` prefix has a row. So the gates.py, semantic.lean.in and registries it runs are the
#     pinned ones unless the pin itself was changed (boss).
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
pkg_links() {  # $1 = worktree, $2 = git common dir: package files that are not the package's own
  # (sve-v r4/r5, rule 6; shared store: sve-v + sve-c, Doug D-?). Prints the violations; empty = ok.
  python3 -I -c '
import hashlib, json, os, subprocess, sys
w, common = sys.argv[1], sys.argv[2]
base = os.path.join(w, ".lake", "packages")
# the integrator pin (boss approval) names the registry and its sha256: "<sha256> <path>";
# registry rows: name, rev, store path P, sha256(P.traces.sha256), sha256(P.all.sha256), seal epoch
REGPIN = os.path.join(common, "phasec-pkgreg.sha256")
SHARED = (".lake", "model/.lake")                             # the only links allowed to leave <p>
out = []
def sha(f):
    h = hashlib.sha256()
    with open(f, "rb") as fh:
        for blk in iter(lambda: fh.read(1 << 20), b""): h.update(blk)
    return h.hexdigest()
rows = None
def registry():
    global rows
    if rows is None:
        rows = {}
        try:
            pin, REG = open(REGPIN).read().split()[:2]
            if sha(REG) != pin:
                out.append(f"store registry {REG} differs from the pin {REGPIN}"); return rows
            for l in open(REG).read().splitlines()[1:]:
                r = l.split("\t")
                if len(r) != 6: out.append(f"store registry: bad row {r}"); continue
                rows[(r[0], r[1])] = r
        except OSError as e:
            out.append(f"store registry or its pin unreadable ({e})")
    return rows
manifest = {q["name"]: q for q in json.load(open(os.path.join(w, "lake-manifest.json")))["packages"]}
sym, hard, used, linked = [], [], {}, set()
def walk(d, top, inbuild, pname):
    for e in os.scandir(d):
        if e.is_symlink():
            r = os.path.realpath(e.path)
            if r == top or r.startswith(top + os.sep): continue
            rel = os.path.relpath(e.path, top)
            q = manifest.get(pname, {})
            row = registry().get((pname, q.get("rev"))) if rel in SHARED else None
            if row is not None and r == os.path.join(os.path.realpath(row[2]), rel):
                used[(pname, q["rev"])] = row; linked.add((pname, rel)); continue
            sym.append(f"{os.path.relpath(e.path, w)} -> {r}")
        elif e.is_dir(follow_symlinks=False):
            walk(e.path, top, inbuild or (e.name == "build" and os.path.basename(d) == ".lake"), pname)
        elif inbuild and e.stat(follow_symlinks=False).st_nlink > 1:
            hard.append(os.path.relpath(e.path, w))
for n in sorted(os.listdir(base)) if os.path.isdir(base) else []:
    p = os.path.join(base, n)
    if os.path.isdir(p) and not os.path.islink(p):
        walk(p, os.path.realpath(p), False, n)
    elif os.path.islink(p):
        sym.append(f"{os.path.relpath(p, w)} -> {os.path.realpath(p)}")
# a shared store P: rules 3-7
for (name, rev), (_, _, P, tsha, asha, seal) in sorted(used.items()):
    P = os.path.realpath(P); bad = []
    head = subprocess.run(["git", "-C", P, "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    if head != rev: bad.append(f"HEAD {head or None}")
    try: stamp = open(os.path.join(P, ".lake", "build", "built-rev")).read().strip()
    except OSError: stamp = None
    if stamp != rev: bad.append(f"built-rev {stamp}")
    try:
        if sha(P + ".all.sha256") != asha: bad.append("all-files manifest hash")
        tm = P + ".traces.sha256"
        if sha(tm) != tsha: bad.append("traces manifest hash")
        else:
            for l in open(tm).read().splitlines():
                h, f = l.split("  ", 1)
                if sha(os.path.join(P, f)) != h: bad.append(f"trace {f}"); break
    except (OSError, ValueError) as e: bad.append(f"manifest unreadable ({e})")
    wr = late = hl = esc = 0
    for sub in SHARED:
        top = os.path.join(P, sub)
        if not os.path.isdir(top):
            if sub == ".lake": bad.append("no .lake")   # model/.lake only where the package has a model
            continue
        for dp, dns, fns in os.walk(top):
            for x in dns + fns + [""] * (dp == top):
                f = os.path.join(dp, x) if x else dp
                st = os.lstat(f)
                if st.st_mode & 0o222 and not os.path.islink(f): wr += 1   # the mode of a symlink is always 777
                if st.st_ctime > float(seal): late += 1
                if os.path.islink(f):
                    r = os.path.realpath(f)
                    if not r.startswith(os.path.realpath(top) + os.sep): esc += 1
                elif x in fns and st.st_nlink > 1: hl += 1
    bad += [f"{k} {v}" for k, v in (("writable", wr), ("changed-after-seal", late), ("hard-linked", hl), ("escaping-links", esc)) if v]
    if bad: out.append(f"shared store {P} ({name} {rev[:12]}): " + ", ".join(bad))
# burn-3 post-land (REQUIRED): every git package of the manifest is linked to its registered sealed
# store; a package with its own .lake (built locally or copied, even with a hand-written built-rev)
# is self-attested and refused. The store row also carries the stamp check (rule 4).
# burn-3 R2: the link is required per sub-path. <p>/.lake itself must be the store link (a real, self-built
# .lake beside a linked model/.lake is refused), and <p>/model/.lake too wherever the checkout has a model/
# (where lake would build the model; an OSWitness checkout has none).
unlinked = []
for n, q in manifest.items():
    if q.get("type") != "git": continue
    need = [".lake"] + (["model/.lake"] if os.path.isdir(os.path.join(base, n, "model")) else [])
    miss = [r for r in need if (n, r) not in linked]
    if miss: unlinked.append(n + " (" + " and ".join(miss) + ")")
if unlinked: out.append("package not linked to a registered sealed store: " + ", ".join(sorted(unlinked)))
if sym: out.append(f"{len(sym)} package symlinks resolve outside their package (not a registered shared store), e.g. {sym[0]}")
if hard: out.append(f"{len(hard)} hard-linked files under a package .lake/build, e.g. {hard[0]}")
print("; ".join(out))
' "$1" "$2" || echo "package check crashed (refusing)"
}
lock_rows_ok() {  # $1 = commit: print what differs from the rows of $1:tools/lock.tsv (burn-3 F1b)
  python3 -I -c '
import hashlib, subprocess, sys
c = sys.argv[1]
git = lambda *a: subprocess.run(["git", *a], capture_output=True, check=True).stdout
rows = [l.split("\t") for l in git("show", c + ":tools/lock.tsv").decode().splitlines()[1:] if l.strip()]
tree = set(git("ls-tree", "-r", "--name-only", c).decode().splitlines())
files, bad = {}, []
for r in rows:
    if len(r) != 3 or r[0] not in ("file", "frozen"):
        bad.append(f"bad row {r}")
    elif r[0] == "file":
        files[r[1]] = r[2]
for path, h in files.items():
    if path not in tree:
        bad.append(f"{path} missing")
    elif hashlib.sha256(git("show", c + ":" + path)).hexdigest() != h:
        bad.append(f"{path} hash")
for r in rows:
    if len(r) == 3 and r[0] == "frozen":
        bad += [f"{x} unlocked under frozen {r[1]}" for x in sorted(tree)
                if x.startswith(r[1].rstrip("/") + "/") and x not in files]
print(", ".join(bad))
' "$1" || echo "lock check crashed (refusing)"
}
rc=0
while read -r old new ref; do
  [ "$ref" = refs/heads/master ] || continue
  # git pack-refs (run by gc) moves nothing but reports master twice (sve-c 19:56Z, gc was refused):
  # (1) new = master's current value: a no-move update; (2) after packed-refs is written, the loose
  # ref's prune as a deletion. (2) is let through only when the hook's parent is `git pack-refs` AND
  # packed-refs already holds master at the same value, so master's value survives; any other
  # deletion of master is refused.
  if [ "$new" = "$z" ]; then
    pc=$(tr '\0' ' ' < "/proc/$PPID/cmdline" 2>/dev/null)
    case " $pc" in
      *" pack-refs "*|*" pack-refs") grep -qx "$old refs/heads/master" "$(git rev-parse --git-common-dir)/packed-refs" 2>/dev/null && continue ;;
    esac
    say "deleting master is refused"; rc=1; continue
  fi
  [ "$new" = "$(git rev-parse -q --verify refs/heads/master 2>/dev/null)" ] && continue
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
  # burn-3 F1b: the hook itself (not gates.py) checks every row of the pinned lock against the new
  # commit's objects, so the gates.py it runs is the pinned one. Fails closed on a crash.
  lockbad=$(lock_rows_ok "$new")
  if [ -n "$lockbad" ]; then
    say "master -> $new REFUSED: locked files differ from the pinned lock: $lockbad"; rc=1; continue
  fi
  # sve-v r4: package build outputs must be the package's own files; a symlink into another
  # checkout (e.g. a land worktree that moves with every land) breaks the pinned provenance
  links=$(pkg_links "$w" "$common")
  if [ -n "$links" ]; then
    say "master -> $new REFUSED: $links"; rc=1; continue
  fi
  t=$(mktemp -d /tmp/phasec-gate.XXXXXX)
  if ! git archive "$new" tools/gates.py | tar -x -C "$t" 2>/dev/null || [ ! -f "$t/tools/gates.py" ]; then
    say "master -> $new REFUSED: the commit has no tools/gates.py"; case $t in /tmp/phasec-gate.*) rm -rf -- "$t" ;; esac; rc=1; continue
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
    say "master -> $new REFUSED: cannot read the lean_lib list of $w/lakefile.toml"; case $t in /tmp/phasec-gate.*) rm -rf -- "$t" ;; esac; rc=1; continue
  fi
  # burn-3 r1: never trust the lander's CertiFFI build outputs (a cold CertiFFI build is seconds);
  # the package oleans stay trusted (their checkouts are at the pinned rev and clean, pkgs_ok)
  case $w in /*) [ -f "$w/lakefile.toml" ] && [ -f "$w/tools/gates.py" ] && rm -rf -- "$w/.lake/build" ;;
    *) say "master -> $new REFUSED: worktree path '$w' is not absolute"; case $t in /tmp/phasec-gate.*) rm -rf -- "$t" ;; esac; rc=1; continue ;; esac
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
    case $t in /tmp/phasec-gate.*) rm -rf -- "$t" ;; esac; rc=1; continue
  fi
  if ! out=$(python3 -I "$t/tools/gates.py" --root "$w" --build-log "$blog" --build-wall "$wall" 2>&1); then
    say "master -> $new REFUSED: gates failed (root $w)"; echo "$out" >&2; echo "$out" >> "$logf"; rc=1
  else
    # burn-3 S1: the checks above ran before the build; re-run them after the build and gates, so a
    # package or tree changed meanwhile (any change bumps a ctime or the git state) refuses this land
    post=""
    [ -z "$(git -C "$w" status --porcelain 2>/dev/null)" ] && [ "$(git -C "$w" rev-parse HEAD)" = "$new" ] || post="worktree changed"
    pkgs_ok "$w" || post="$post${post:+; }packages not at their pinned revs or not clean"
    l2=$(lock_rows_ok "$new"); [ -n "$l2" ] && post="$post${post:+; }lock: $l2"
    k2=$(pkg_links "$w" "$common"); [ -n "$k2" ] && post="$post${post:+; }$k2"
    if [ -n "$post" ]; then
      say "master -> $new REFUSED: changed during the land (post-build re-check): $post"; echo "$out" >> "$logf"; rc=1
    else
      say "master -> $new admitted (build ${wall}s)"; echo "$out" >> "$logf"
    fi
  fi
  case $t in /tmp/phasec-gate.*) rm -rf -- "$t" ;; esac
done
exit $rc
