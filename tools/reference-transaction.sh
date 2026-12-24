#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# phasec land hook (lane 4, sve-c; Doug D1700/D1715; the OSWitness hook-v2 pattern). Installed by the
# integrator as .git/hooks/reference-transaction of ~/fleet/repos/phasec.
#
# Any update of refs/heads/master must pass on the EXACT new commit:
#  0b. a PASS stamp of the new commit's own tools/landcheck for that commit (Doug D2452; below the lock checks).
#  1. a registered git worktree whose HEAD is the new commit, clean (no modified or untracked files),
#     with every git package (lake-manifest.json) its own checkout at the pinned rev, clean;
#  2. `lake build <every lean_lib>` run HERE, by the hook, in that worktree: fleet-land.slice, 48 GiB, 8 threads,
#     normal priority on the reserved land cores (D994), 7200 s runaway cap. A build that fails or
#     exceeds it refuses the land. The hook's own log and wall time feed C-time.
#     WARM SEED (Doug D2188): the build starts from the hook's OWN output for the current master, i.e.
#     the .lake/build of the last land this hook admitted, saved at admission under
#     $GIT_COMMON_DIR/phasec-seed/<sha>/build with the sha256 of its file manifest in
#     $GIT_COMMON_DIR/phasec-seed.pin ("<sha> <manifest sha256>"). It is used only if the pin names
#     the CURRENT master (old value of this update) and the copy placed in the worktree hashes to the
#     pinned manifest, with regular files and directories only. Otherwise (no pin, stale, foreign or
#     tampered seed) the seed is not used and the build is cold, as before; the hook log says why.
#     The restored copy is then pruned of every output whose module has no .lean source in the new
#     commit (burn-3 MED-2: a deleted module's olean must not satisfy an import), and lake rebuilds
#     every module whose inputs changed (sources, package traces), plus dependents. The manifest of
#     the build is taken right after the build, before the gates; at admission the seed is saved only
#     if the copy still hashes to it (burn-3 MED-1: nothing written to the worktree meanwhile).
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
#     The lander's .lake/build is deleted before the build (its traces are not trusted); only the
#     verified seed (above) is put in its place.
# Deleting master is refused. Fail-closed: anything unexpected refuses. Every decision is appended to
# $GIT_COMMON_DIR/phasec-land.log (the hook log). It guards against mistakes, not a security boundary
# (core.hooksPath or a direct ref edit skips it).
# EARLY BUILD (Doug D3669, option A; draft): `/abs/path/reference-transaction prebuild <commit>` runs the checks before the
# build and the build itself for exactly that commit, in the hook's own tree, and moves nothing.
#   Tree: the path in $GIT_COMMON_DIR/phasec-prep.path, a registered worktree with the marker .lake/phasec-prep-owned; the
#   hook alone checks it out, links its packages to the sealed stores and runs prebuild.py. phasec-prep.lock guards it.
#   A result that is not landed yet is never thrown away silently: another commit needs `prebuild --replace <commit>`.
#   Result: $GIT_COMMON_DIR/phasec-ready/<commit>/{build,key,wall,build.log}, hashes in phasec-ready.pin (written last);
#   key = old master, lock, package store rows, toolchain. The land of exactly that commit with exactly that key starts from a copy that must hash to the
#   pin; lake still checks every module against the sources and every gate runs on it. Anything else: the normal build.
#   Trust: like the warm seed. The files belong to the user of every agent, so only rules keep others from writing them.
# SECOND SLOT (Doug D3847): `prebuild --slot 2 [--cpus LIST] [--mem GIB] <commit>` is a second early build with its own tree
#   (phasec-prep2.path), lock, store and pin (phasec-ready2). The land of its commit runs in that tree; one slot never reads,
#   changes or waits for the other's tree. Base = master, or the other slot's ready commit if the new one sits on it; it is the
#   first field of the key, so the build counts only for a land on exactly that base. If master moves during the build, the
#   result is stored with its old base: no land can use it, only `prebuild --reuse <rebased commit>` can start from it.
#   --reuse: the slot's last result becomes phasec-own<slot>; per module the output of the base or of the own build is taken,
#   the one whose sources and imports are those of the new commit. Both copies hash to their pins; lake checks every module.
#   Lake does not see files that a module reads while it is compiled: modules that read files, and what imports them, are never
#   taken over; nothing is, if a file outside tools/ and docs/ changed that is neither .lean nor .md. Not covered: a module that
#   reads a file in tools/ or docs/ through a macro of a package.
# NIGHTLY REBUILD: `... rebuild` builds current master in the same tree from nothing into phasec-night; tools/night-compare.py
# compares it with the seed. Refused while an early build waits for its land; a land stops it (scope phasec-night-<hash of the repo path>).
pre=""; replace=""; stored=""; reuse=""; sl=""; cpus=""; memg=""; base=""; args=("$@")   # sl: "" = slot 1, 2 = slot 2
usage() { echo "usage: reference-transaction prebuild [--slot 1|2] [--cpus LIST] [--mem GIB] [--replace|--reuse] <full commit id> | rebuild" >&2; exit 2; }
night_unit() { echo "phasec-night-$(realpath -- "$(git rev-parse --git-common-dir)" | sha256sum | cut -c1-8)"; }   # one name per repo
case ${1:-} in
  prebuild|rebuild)
    unset $(git rev-parse --local-env-vars)   # R1 F1: a caller's GIT_DIR would turn every `git -C <tree>` below to another tree
    [[ $0 == /* ]] && cd "$(dirname -- "$0")/.." && [ "$(git rev-parse --path-format=absolute --git-common-dir 2>/dev/null)" = "$(pwd -P)" ] ||
      { echo "call this hook by its absolute path <repo>/.git/hooks/reference-transaction" >&2; exit 2; }   # the repo is the hook's, not the caller's
    pre=$1; shift
    while [[ $pre == prebuild && ${1:-} == --* ]]; do
      case $1 in
        --replace) replace=1 ;;
        --reuse) reuse=1 ;;
        --slot) case ${2:-} in 1) sl="" ;; 2) sl=2 ;; *) usage ;; esac; shift ;;
        --cpus) cpus=${2:-}; [ -n "$cpus" ] || usage; shift ;;
        --mem) memg=${2:-}; [[ $memg =~ ^[1-9][0-9]?$ ]] && [ "$memg" -ge 8 ] && [ "$memg" -le 40 ] || usage; shift ;;
        *) usage ;;
      esac
      shift
    done
    [ -z "$replace" ] || [ -z "$reuse" ] || usage
    if [ "$pre" = prebuild ]; then set -- prebuild "$@"; pre=1; else set -- rebuild "$(git rev-parse -q --verify refs/heads/master)"; pre=night; fi
    [ $# = 2 ] && [[ $2 =~ ^[0-9a-f]{40}$ ]] || usage
    # early and nightly builds leave the land cores 0,1 free; one lean thread per core, at most 8
    [ -n "$cpus" ] || { cpus=5-9,17-19; [ -z "$sl" ] || cpus=10-14; }
    [ -n "$memg" ] || { memg=40; [ -z "$sl" ] || memg=32; }
    threads=$([[ $cpus =~ ^[0-9]+([,-][0-9]+)*$ ]] && taskset -c "$cpus" python3 -I -c 'import os; a = os.sched_getaffinity(0); print(0 if a & {0, 1} else min(len(a), 8))' 2>/dev/null)
    [ "${threads:-0}" -ge 1 ] || { echo "--cpus $cpus: not a list of cores without 0 and 1" >&2; exit 2; }
    [ "$pre" = night ] || [ "$2" != "$(git rev-parse -q --verify refs/heads/master)" ] || { echo "$2 is master already, nothing to build ahead" >&2; exit 2; }
    exec <<< "$(git rev-parse --verify refs/heads/master) $2 refs/heads/master" || exit 1 ;;
  prepared) ;;
  *) exit 0 ;;
esac
# D2718: keep the whole land (including semantic checks) under the fleet cap.
cg=$(</proc/self/cgroup); nu=$(night_unit); unit=(); [ "$pre" != night ] || unit=(--unit=$nu)   # so that a land can stop all of it
if [[ $cg != */fleet.slice/fleet-land.slice/* || ( $pre == night && $cg != */$nu.scope* ) ]]; then
  # Only protected refs need a land scope. Replay the complete transaction.
  records=$(cat) || exit 1
  if [[ $records == *" refs/heads/master"* ]]; then
    hook=$(realpath -- "$0") || exit 1
    exec systemd-run --user --scope --quiet "${unit[@]}" --slice=fleet-land.slice /bin/bash "$hook" "${args[@]}" <<< "$records" || exit 1
  fi
  exec <<< "$records" || exit 1
fi
z=0000000000000000000000000000000000000000
lake=$(command -v lake || echo "$HOME/.elan/bin/lake")
common=$(git rev-parse --git-common-dir)
logf="${PHASEC_LAND_LOG:-$common/phasec-land.log}"   # override only for tests
say() { local m="${pre:+[early build, no land] }$*"; echo "phasec: $m" >&2; echo "$(date -u +%FT%TZ) $m" >> "$logf"; }
landcheck_ok() {  # $1 = new commit, $2 = git common dir: Doug D2452, the new commit's own tools/landcheck --verify
  # (an untrusted prefilter; the build and every gate still run). Prints the reason; rc 0 iff a valid PASS stamp.
  local lc; lc=$(mktemp) || { echo "landcheck: mktemp failed"; return 1; }
  if ! git show "$1:tools/landcheck" > "$lc" 2>/dev/null || [ ! -s "$lc" ]; then
    rm -f "$lc"; echo "no tools/landcheck in $1 (Doug D2452)"; return 1
  fi
  python3 -I "$lc" --verify "$1" --repo "$2" ${PHASEC_LANDCHECK_DIR:+--stamp-dir "$PHASEC_LANDCHECK_DIR"} 2>&1
  local r=$?; rm -f "$lc"; return $r
}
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
  # Lake reads this file unasked and lets it point a package to any folder; git does not show it (R2, Doug D3669)
  if [ -e "$1/.lake/package-overrides.json" ] || [ -L "$1/.lake/package-overrides.json" ]; then echo "$1/.lake/package-overrides.json exists: it replaces packages of the manifest"; return 0; fi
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
for required in ("tools/gates.py", "tools/regen.py", "tools/owner_records.py"):
    if required not in files:
        bad.append(f"{required} missing lock row")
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
lake_cache_off() {  # $1 = worktree (Doug D3608): print why its Lake config could switch the artifact cache on; empty = ok
  # The package's own setting beats LAKE_ARTIFACT_CACHE. Lake accepts the key with and without "?", and prefers a
  # lakefile.lean (also an ignored one) to lakefile.toml. restoreAllArtifacts alone does nothing.
  python3 -I -c '
import os, sys, tomllib
w = sys.argv[1]
if os.path.lexists(os.path.join(w, "lakefile.lean")): print("lakefile.lean present (Lake would use it instead of lakefile.toml)"); sys.exit()
try: d = tomllib.load(open(os.path.join(w, "lakefile.toml"), "rb"))
except (OSError, ValueError) as e: print(f"lakefile.toml unreadable ({type(e).__name__})"); sys.exit()
print(", ".join(f"{k} = {d[k]!r}, only false is allowed" for k in ("enableArtifactCache", "enableArtifactCache?") if k in d and d[k] is not False))
' "$1" 2>/dev/null || echo "lakefile check crashed (refusing)"
}
wipe() {  # $1 = a build directory: gone afterwards, also if it is a half-made copy of a read-only store; rc 1 if not
  [ -e "${1:?}" ] || [ -L "$1" ] || return 0
  [ -L "$1" ] || chmod -R u+w -- "$1"
  rm -rf -- "${1:?}"; [ ! -e "$1" ]
}
seed_manifest() {  # $1 = a build dir: sha256 of its file manifest; empty if it holds anything but files/dirs
  [ -d "$1" ] && [ ! -L "$1" ] || return 0
  [ -z "$(find "$1" ! -type f ! -type d -print -quit)" ] || return 0
  (cd "$1" && find . -type f -print0 | LC_ALL=C sort -z | xargs -0 -r sha256sum) | sha256sum | cut -d" " -f1
}
extra_hash() { cat -- "$1/key" "$1/wall" "$1/build.log" 2>/dev/null | sha256sum | cut -d" " -f1; }
seed_restore() {  # $1 = worktree, $2 = current master, $3 = git common dir, $4 = store (default phasec-seed); prints "warm <sha>" or "cold: <why>"
  local store=${4:-phasec-seed} pin s h x d got; pin="$3/$store.pin"
  wipe "$1/.lake/build" || { echo "cold: the old build cannot be cleared"; return 0; }
  [ -s "$pin" ] || { echo "cold: no seed pin"; return 0; }
  read -r s h x < "$pin"
  [ "$s" = "$2" ] || { echo "cold: the seed is for ${s:0:12}, master is ${2:0:12} (stale)"; return 0; }
  d="$3/$store/$s/build"
  [ -d "$d" ] || { echo "cold: no seed directory for ${s:0:12}"; return 0; }
  [[ $store != phasec-ready* && $store != phasec-own* ]] || [ -n "$x" ] || { echo "cold: the pin of the early build has no hash of its key and log (foreign)"; return 0; }
  [ -z "$x" ] || [ "$x" = "$(extra_hash "$3/$store/$s")" ] || { echo "cold: key or build log of ${s:0:12} do not hash to the pin"; return 0; }
  mkdir -p "$1/.lake" && cp -a -- "$d" "$1/.lake/build" && chmod -R u+w "$1/.lake/build" \
    || { wipe "$1/.lake/build"; echo "cold: copying the seed failed"; return 0; }
  got=$(seed_manifest "$1/.lake/build")    # the copy that lake will use, not the seed, is verified
  if [ -z "$got" ] || [ "$got" != "$h" ]; then
    wipe "$1/.lake/build"; echo "cold: the seed copy does not hash to the pinned manifest (tampered or foreign)"; return 0
  fi
  # burn-3 MED-2: drop outputs of modules the new commit has no source for (deleted or renamed)
  local f rel b d n=0
  while IFS= read -r -d "" f; do
    rel=${f#"$1/.lake/build/"}
    case $rel in
      lib/lean/*) rel=${rel#lib/lean/} ;;
      ir/*) rel=${rel#ir/} ;;
      *) rm -f -- "$f"; n=$((n + 1)); continue ;;
    esac
    b=${rel##*/}; d=${rel%"$b"}
    [ -f "$1/$d${b%%.*}.lean" ] || { rm -f -- "$f"; n=$((n + 1)); }
  done < <(find "$1/.lake/build" -type f -print0)
  echo "warm ${s:0:12} (pruned $n orphan files)"
}
seed_save() {  # $1 = worktree, $2 = admitted commit, $3 = git common dir, $4 = manifest taken right after the build
  local store=${5:-phasec-seed} root tmp h prev x e=""; root="$3/$store"
  [ -n "${4:-}" ] || { echo "not seeded: no post-build manifest"; return 0; }
  mkdir -p "$root" || { echo "not seeded: cannot create $root"; return 0; }
  tmp=$(mktemp -d "$root/.tmp.XXXXXX") || { echo "not seeded: mktemp failed"; return 0; }
  if ! cp -a -- "$1/.lake/build" "$tmp/build"; then chmod -R u+w "$tmp"; rm -rf -- "$tmp"; echo "not seeded: copy failed"; return 0; fi
  h=$(seed_manifest "$tmp/build")
  if [ -z "$h" ]; then chmod -R u+w "$tmp"; rm -rf -- "$tmp"; echo "not seeded: the build holds links or special files"; return 0; fi
  if [ "$h" != "$4" ]; then chmod -R u+w "$tmp"; rm -rf -- "$tmp"; echo "not seeded: .lake/build changed after the build (burn-3 MED-1)"; return 0; fi
  if [ -n "${6:-}" ]; then   # $6 = directory with key, wall and build.log of an early build
    cp -- "$6/key" "$6/wall" "$6/build.log" "$tmp/" || { chmod -R u+w "$tmp"; rm -rf -- "$tmp"; echo "not seeded: key or log missing"; return 0; }
    e=" $(extra_hash "$tmp")"
  fi
  chmod -R a-w "$tmp/build"
  [ -e "$root/$2" ] && { chmod -R u+w "$root/$2"; rm -rf -- "$root/$2"; }
  mv -- "$tmp" "$root/$2" && echo "$2 $h$e" > "$3/$store.pin.tmp" && mv -- "$3/$store.pin.tmp" "$3/$store.pin" \
    || { echo "not seeded: install failed"; return 0; }
  for x in "$root"/*; do   # keep only this seed (sha-named dirs and stale .tmp dirs of this root)
    [ "$x" = "$root/$2" ] && continue
    case $(basename "$x") in [0-9a-f]*|.tmp.*) chmod -R u+w "$x"; rm -rf -- "$x" ;; esac
  done
  for x in "$root"/.tmp.*; do [ -e "$x" ] && { chmod -R u+w "$x"; rm -rf -- "$x"; }; done
  echo "seeded ${2:0:12}"
}
prep_path() {  # $1 = git common dir, $2 = slot ("" or 2): the hook's own tree for early builds; empty = none, or not one this hook may use
  local p q; read -r p 2>/dev/null < "$1/phasec-prep${2:-}.path" || return 0
  [ -z "${2:-}" ] || { read -r q 2>/dev/null < "$1/phasec-prep.path"; [ "$p" != "$q" ] || return 0; }   # never one tree for both slots
  [[ $p == /* ]] && [ "$(realpath -e -- "$p" 2>/dev/null)" = "$p" ] && [ -f "$p/.lake/phasec-prep-owned" ] && [ ! -L "$p/.lake" ] || return 0
  [ "$(git -C "$p" rev-parse --path-format=absolute --git-common-dir 2>/dev/null)" = "$(realpath -- "$1")" ] &&
    [ "$(git -C "$p" rev-parse --show-toplevel)" = "$p" ] &&
    [ "$(git -C "$p" rev-parse --path-format=absolute --git-dir)" != "$(realpath -- "$1")" ] &&   # never the main checkout
    ! git -C "$p" symbolic-ref -q HEAD > /dev/null && echo "$p"                                    # never a branch
}
ready_key() {  # $1 = old master, $2 = worktree, $3 = git common dir: what an early build depends on besides its commit
  python3 -I -c '
import hashlib, json, sys
old, w, c = sys.argv[1:]
h = lambda b: hashlib.sha256(b).hexdigest()
pk = [(p["name"], p["rev"]) for p in json.load(open(w + "/lake-manifest.json"))["packages"] if p.get("type") == "git"]
rows = [l for l in open(open(c + "/phasec-pkgreg.sha256").read().split()[1]).read().splitlines()[1:] if tuple(l.split("\t")[:2]) in pk]
assert len(rows) == len(pk)
print(old, h(open(w + "/tools/lock.tsv", "rb").read()), h("\n".join(sorted(rows)).encode()), h(open(w + "/lean-toolchain", "rb").read()))
' "$1" "$2" "$3" 2>/dev/null
}
prep_checkout() {  # $1 = the hook's tree, $2 = commit, $3 = git common dir: make it a clean tree of that commit; prints why not
  [ -n "$1" ] || { echo "no usable tree in phasec-prep$sl.path"; return 0; }
  python3 -I -c '
import json, os, shutil, subprocess, sys
w, new, common = sys.argv[1:]
def git(d, *a): return subprocess.run(["git", "-C", d, *a], check=True, capture_output=True, text=True).stdout.strip()
git(w, "reset", "-q", "--hard"); git(w, "checkout", "-q", "--detach", new); git(w, "clean", "-ffdxq", "-e", "/.lake")
reg = open(open(common + "/phasec-pkgreg.sha256").read().split()[1]).read().splitlines()[1:]
rows = {(r[0], r[1]): r[2] for r in (l.split("\t") for l in reg)}
for x in os.scandir(w + "/.lake"):                       # nothing old stays, only the marker of this tree
    if x.name != "phasec-prep-owned": shutil.rmtree(x.path) if x.is_dir(follow_symlinks=False) else os.unlink(x.path)
base = w + "/.lake/packages"; os.makedirs(base)
for p in json.load(open(w + "/lake-manifest.json"))["packages"]:
    if p.get("type") != "git": continue
    st = rows.get((p["name"], p["rev"])); d = base + "/" + p["name"]
    if st is None: sys.exit(print("package %s %s has no registered sealed store" % (p["name"], p["rev"][:12])))
    subprocess.run(["git", "clone", "-q", "--shared", "--no-checkout", st, d], check=True, capture_output=True)
    with open(d + "/.git/info/exclude", "a") as f: f.write("/.lake\n/model/.lake\n")
    git(d, "checkout", "-q", "--detach", p["rev"]); git(d, "remote", "set-url", "origin", p["url"])
    for x in [".lake"] + (["model/.lake"] if os.path.isdir(d + "/model") else []): os.symlink(st + "/" + x, d + "/" + x)
r = subprocess.run([sys.executable, "-I", "-B", w + "/tools/prebuild.py"], cwd=w, capture_output=True, text=True, timeout=900)
if r.returncode: print("prebuild.py rc %d: %s" % (r.returncode, (r.stdout + r.stderr).strip()[-300:]))
elif git(w, "status", "--porcelain"): print("the tree is not clean after prebuild.py")
' "$1" "$2" "$3" 2>&1 | tail -3
}
unlanded() {  # $1 = git common dir, $2 = slot: the commit of an early build that master does not contain; empty = none
  local s k
  for k in ready own; do
    read -r s _ 2>/dev/null < "$1/phasec-$k${2:-}.pin" || continue
    git merge-base --is-ancestor "$s" refs/heads/master 2>/dev/null || { echo "$s"; return 0; }
  done
}
pin_of() { cut -d" " -f1 "$1/phasec-ready$2.pin" 2>/dev/null; }   # $1 = git common dir, $2 = slot: the commit that is ready there
slot_busy() {  # $1 = git common dir, $2 = slot: "<commit> <limit in GiB> <scope>" of the early build running there; empty = none
  ( exec 7>>"$1/phasec-prep$2.lock"; flock -n 7 ) || cat "$1/phasec-prep$2.lock"
}
base_of() {  # $1 = git common dir, $2 = other slot, $3 = commit: the commit it will land on: the other slot's ready one, or master
  local m a; m=$(git rev-parse --verify refs/heads/master); a=$(pin_of "$1" "$2")
  if [ -n "$a" ] && [ "$a" != "$3" ] && [ "$a" != "$m" ] && git merge-base --is-ancestor "$m" "$a" 2>/dev/null && git merge-base --is-ancestor "$a" "$3" 2>/dev/null; then echo "$a"; else echo "$m"; fi
}
avail_mib() { awk '/^MemAvailable:/{print int($2/1024)}' /proc/meminfo; }
scope_anon_mib() {  # $1 = scope: memory it really holds (no file cache)
  local g; g=$(systemctl --user show -p ControlGroup --value "$1" 2>/dev/null); [ -n "$g" ] || { echo 0; return; }
  awk '$1=="anon"{print int($2/1048576); f=1} END{if(!f) print 0}' "/sys/fs/cgroup$g/memory.stat" 2>/dev/null || echo 0
}
mem_bad() {  # $1 = limit in GiB, $2 = "<commit> <limit> <scope>" of the other early build or empty, $3 = slot: why it does not fit; empty = ok
  local rest=0 u free; read -r _ rest u <<< "$2"; rest=$(( ${rest:-0} * 1024 ))
  [ "$rest" = 0 ] || { rest=$(( rest - $(scope_anon_mib "$u") )); [ "$rest" -gt 0 ] || rest=0; }   # what the other may still take
  free=$(( ($(avail_mib) - $1 * 1024) / 1024 ))
  if [ -n "$3" ] && [ "$free" -lt 40 ]; then echo "only $free GiB of memory would stay free with this limit of $1 GiB, need 40"; return 0; fi
  free=$(( free - rest / 1024 ))
  [ "$free" -ge 16 ] || echo "only $free GiB of memory would stay free if this build ($1 GiB) and the other early build both reach their limits, need 16"
}
own_drop() {  # $1 = git common dir, $2 = slot
  rm -f -- "${1:?}/phasec-own$2.pin"
  [ ! -d "${1:?}/phasec-own$2" ] || { chmod -R u+w "${1:?}/phasec-own$2"; rm -rf -- "${1:?}/phasec-own$2"; }
}
own_keep() {  # $1 = git common dir, $2 = slot: the stored build becomes the starting point of the next one; no land reads it there
  local s; s=$(pin_of "$1" "$2"); [ -n "$s" ] || return 0
  if [ ! -d "$1/phasec-own$2/$s" ]; then   # else a killed call has moved the directory already
    own_drop "$1" "$2"; mv -- "$1/phasec-ready$2" "$1/phasec-own$2" || return 0
  fi
  mv -- "$1/phasec-ready$2.pin" "$1/phasec-own$2.pin"
}
start_from() {  # $1 = tree, $2 = base, $3 = git common dir, $4 = this slot, $5 = other slot, $6 = commit: fill .lake/build; prints as seed_restore
  local v="cold: none" i st own="" osha
  if [ -n "$reuse" ]; then
    read -r osha _ 2>/dev/null < "$3/phasec-own$4.pin" && own=$(seed_restore "$1" "$osha" "$3" "phasec-own$4")
    if [[ $own == warm* ]]; then wipe "$1/.lake/build-own"; mv -- "$1/.lake/build" "$1/.lake/build-own"; fi
  fi
  for i in 1 2 3; do   # a land may replace the stores while they are copied: then look again
    for st in phasec-seed "phasec-ready$5"; do
      [ "$(cut -d" " -f1 "$3/$st.pin" 2>/dev/null)" = "$2" ] || continue
      v=$(seed_restore "$1" "$2" "$3" "$st"); [[ $v != warm* ]] || break 2
    done
    sleep 1
  done
  if [[ $own != warm* ]]; then [ -z "$reuse" ] || v="$v; own build not used (${own:-none stored})"; echo "$v"; return 0; fi
  if [[ $v != warm* ]]; then wipe "$1/.lake/build"; mv -- "$1/.lake/build-own" "$1/.lake/build"; echo "$own; own build only"; return 0; fi
  i=$(merge_own "$1" "$6" "$2" "$osha") || i="merge failed, lake builds what is missing"
  wipe "$1/.lake/build-own"; echo "$v; own ${osha:0:12}: $i"
}
merge_own() {  # $1 = tree, $2 = commit, $3 = base, $4 = commit of .lake/build-own: take over the modules that only fit there
  python3 -I -c '
import collections, json, os, re, struct, subprocess, sys
w, new, base, own = sys.argv[1:]
A, B = w + "/.lake/build-own", w + "/.lake/build"
W, K = (1 << 64) - 1, 0xc6a4a7935bd1e995
def lake_hash(b):                                        # Hash.ofText of Lake: the source hash its traces record
    b = b.replace(b"\r\n", b"\n"); n = len(b); h = 11 ^ (n * K & W)
    for (k,) in struct.iter_unpack("<Q", b[:n & ~7]):
        k = k * K & W; k ^= k >> 47; h = ((h ^ (k * K & W)) * K) & W
    if n & 7: h = ((h ^ int.from_bytes(b[n & ~7:], "little")) * K) & W
    h ^= h >> 47; h = h * K & W; h ^= h >> 47
    k = h * K & W; k ^= k >> 47; k ^= K
    return "%016x" % ((1723 ^ k) * K & W)
src, sha, reads = {}, {}, set()                          # module path (A/B/C) -> imported module paths, source hash; readers of files
for dp, dns, fns in os.walk(w):
    dns[:] = [d for d in dns if d not in (".lake", ".git")]
    for f in fns:
        if f.endswith(".lean"):
            b = open(os.path.join(dp, f), "rb").read(); t = b.decode("utf-8", "replace"); m = os.path.relpath(os.path.join(dp, f), w)[:-5]
            src[m] = [x.replace(".", "/") for x in re.findall(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(\S+)", t, re.M)]
            sha[m] = lake_hash(b)
            if re.search(r"include_str|include_bytes|IO\.FS|readFile|readBinFile|IO\.Process", t): reads.add(m)   # lake does not see what they read
up = collections.defaultdict(list)
for m, im in src.items():
    for i in im: up[i].append(m)
def fits(top, m):                                        # the trace of this build names the source of the new commit
    try: return [n[1] for n in json.load(open(os.path.join(top, "lib/lean", m + ".trace")))["inputs"] if isinstance(n[1], str) and n[0].endswith("/" + m + ".lean")] == [sha[m]]
    except (OSError, ValueError, KeyError): return False
def touched(old, top, more=None):                          # modules whose sources or imports differ between that build and the new commit
    d = subprocess.run(["git", "-C", w, "diff", "--no-renames", "--name-only", "-z", old, new], capture_output=True, text=True, check=True).stdout.split("\0")
    if {"lakefile.toml", "lake-manifest.json", "lean-toolchain"} & set(d): return set(src)
    if more is not None and any(f and not f.endswith((".lean", ".md")) and not f.startswith(("tools/", "docs/")) for f in d): return set(src)   # perhaps read by a module
    todo = [m for m in src if m in (more or ()) or not fits(top, m)] + [f[:-5] for f in d if f.endswith(".lean")]; seen = set(todo)
    if more is not None: todo = [m for m in todo if m in more]   # own build: importers of a changed module stay candidates, lake compares their input hashes; not so for readers of files
    while todo:
        for m in up[todo.pop()]:
            if m not in seen: seen.add(m); todo.append(m)
    return seen
tb, to = touched(base, B), touched(own, A, reads); take = (tb - to) & set(src); have = set()
def files(top):
    for sub in ("lib/lean", "ir"):
        r = os.path.join(top, sub)
        for dp, _, fns in os.walk(r):
            d = os.path.relpath(dp, r)
            for f in fns: yield os.path.normpath(os.path.join(d, f.split(".")[0])), os.path.join(dp, f)
for m, f in list(files(A)):
    if m in take: have.add(m)
for m, f in list(files(B)):
    if m in have: os.unlink(f)
for m, f in list(files(A)):
    if m in have: g = os.path.join(B, os.path.relpath(f, A)); os.makedirs(os.path.dirname(g), exist_ok=True); os.rename(f, g)
print("%d modules taken over, %d touched on both sides, %d of the tree fit the base" % (len(have), len(tb & to & set(src)), len(set(src) - tb)))
' "$1" "$2" "$3" "$4" 2>/dev/null
}
disk_bad() {  # $1 = git common dir, $2 = copies still to come: print why the disk is too full; empty = ok
  local size free min=${PHASEC_FREE_MIN_GIB:-$([ -z "$sl" ] && echo 240 || echo 250)}; [[ $min =~ ^[0-9]+$ ]] && [ "$min" -ge 200 ] || min=200   # never below the fleet rule
  size=$(du -sk --apparent-size "$1/phasec-seed" 2>/dev/null | cut -f1); free=$(df -k --output=avail "$1" | tail -1)
  free=$(( (free - $2 * ${size:-0}) / 1048576 )); [ "$free" -ge "$min" ] || echo "only $free GiB would be free after all copies, need $min"
}
post_bad() {  # what changed in $w, its packages or the lock since the checks before the build; empty = nothing
  local post="" l2 k2
  [ -z "$(git -C "$w" status --porcelain 2>/dev/null)" ] && [ "$(git -C "$w" rev-parse HEAD)" = "$new" ] || post="worktree changed"
  pkgs_ok "$w" || post="$post${post:+; }packages not at their pinned revs or not clean"
  l2=$(lock_rows_ok "$new"); [ -n "$l2" ] && post="$post${post:+; }lock: $l2"
  k2=$(pkg_links "$w" "$common"); [ -n "$k2" ] && post="$post${post:+; }$k2"
  echo "$post"
}
early_unit() { echo "$(night_unit | sed s/night/early/)-${1:-1}"; }   # $1 = slot
if [ -n "$pre" ]; then
  exec 8>>"$common/phasec-prep$sl.lock"; flock -w 2 8 || { say "early build of $2 not started: the early build tree is in use"; exit 1; }
  scope=$(early_unit "$sl").scope; [ "$pre" != night ] || scope=$nu-lake.scope
  echo "$2 $memg $scope" > "$common/phasec-prep$sl.lock"   # for the other slot; counts only while the lock is held
  ot=2; [ -z "$sl" ] || ot=""
  prep=$(prep_path "$common" "$sl"); have=$(unlanded "$common" "$sl"); why=""; busy=$(slot_busy "$common" "$ot")
  r=$(pin_of "$common" "$sl"); kb=""; [ -z "$r" ] || read -r kb _ 2>/dev/null < "$common/phasec-ready$sl/$r/key"   # the base of the stored result
  if [ "$pre" = night ]; then [ -n "$r" ] && [ "$kb" = "$2" ] || have=""   # a result that no land can use does not stop it, and stays
  else
    if [ "$(pin_of "$common" "$ot")" = "$2" ] || [ "${busy%% *}" = "$2" ]; then say "early build of $2 not started: the other slot has it"; exit 2; fi
    base=$(base_of "$common" "$ot" "$2")
    if [ "$r" = "$2" ] && [ "$have" = "$2" ] && [ -z "$replace" ]; then
      # a stamp or a reader may be using it; but one with another base is only good to start from
      if [ "$kb" = "$base" ]; then say "early build of $2 is there already (prebuild --replace $2 builds it again)"; exit 2; fi
      reuse=1
    fi
    if [ -n "$sl$reuse" ] && ! git merge-base --is-ancestor "$base" "$2" 2>/dev/null; then why="it does not sit on master ${base:0:12} (rebase first)"; fi
  fi
  if [ -z "$why" ] && [ -n "$have" ] && { [ "$pre" = night ] || [ -z "$replace$reuse" ]; }; then
    why="the early build of $have waits for its land (prebuild --reuse <rebased commit> starts from it, --replace <commit> throws it away)"; fi
  [ -n "$why" ] || [ -z "$sl$busy" ] || why=$(mem_bad "$memg" "$busy" "$sl")
  if [ -z "$why" ]; then   # an old result goes before the build, so its copies never add up
    [ -z "$reuse" ] || own_keep "$common" "$sl"
    store=phasec-ready$sl; [ "$pre" != night ] || store=phasec-night
    rm -f -- "${common:?}/${store:?}.pin"; [ ! -d "$common/$store" ] || { chmod -R u+w "$common/$store"; rm -rf -- "${common:?}/${store:?}"; }
    [ -n "$reuse" ] || [ "$pre" = night ] || own_drop "$common" "$sl"
    [ -z "$prep" ] || { wipe "$prep/.lake/build" && wipe "$prep/.lake/build-own"; } || why="the old build in $prep cannot be cleared"
    [ -n "$why" ] || why=$(disk_bad "$common" $((3 + ${reuse:-0})))   # still to come: this build, its stored copy, the next seed (and a copy of the own build)
  fi
  if [ -z "$why" ]; then
    why=$(prep_checkout "$prep" "$2" "$common" </dev/null)
  fi
  [ -z "$why" ] || { say "early build of $2 not started: $why"; exit 1; }
  say "START slot=${sl:-1} commit=$2 base=${base:-none} cores=$cpus threads=$threads limit=${memg}G"
fi
rc=0
while read -r old new ref; do
  [ "$ref" = refs/heads/master ] || continue
  main=$old; [ -z "$base" ] || old=$base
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
  [ "$pre" != night ] && [ "$new" = "$(git rev-parse -q --verify refs/heads/master 2>/dev/null)" ] && continue
  [ -n "$pre" ] || systemctl --user stop $nu-lake.scope $nu.scope 2>/dev/null   # a land goes before the nightly rebuild
  w=""; prep=$(prep_path "$common"); prep2=$(prep_path "$common" 2); mine=""
  tree_ok() { [ -n "$1" ] && [ "$(git -C "$1" rev-parse HEAD 2>/dev/null)" = "$new" ] && [ -z "$(git -C "$1" status --porcelain 2>/dev/null)" ] && pkgs_ok "$1"; }
  # the hook's own trees first; the lock is held until this land ends, so no early build can change the tree meanwhile
  if [ -n "$pre" ]; then w=$prep; [ -z "$sl" ] || w=$prep2; tree_ok "$w" || w=""
  else
    sl=""
    if [ -n "$prep2" ] && [ "$(pin_of "$common" 2)" = "$new" ]; then   # slot 2 only if its ready build is this commit
      if exec 8>>"$common/phasec-prep2.lock" && flock -w 60 8 && echo "$new 0 -" > "$common/phasec-prep2.lock" && [ "$(pin_of "$common" 2)" = "$new" ] && tree_ok "$prep2"; then w=$prep2; sl=2; else exec 8>&-; fi
    fi
    if [ -z "$w" ] && [ -n "$prep" ] && exec 8>>"$common/phasec-prep.lock" && flock -w 60 8 && echo "$new 0 -" > "$common/phasec-prep.lock" && tree_ok "$prep"; then w=$prep; fi   # "0 -": a land, no early build
  fi
  mine=$w; [ -n "$w$pre" ] || exec 8>&-
  only=""; [ -n "$pre" ] || only=${PHASEC_REQUIRE_PREBUILT:-}   # the lander's wish: this land from the early build or not at all
  if [ -n "$only" ] && [ -z "$w" ]; then   # before any other tree is chosen or changed
    say "master -> $new REFUSED: PHASEC_REQUIRE_PREBUILT is set, but the hook's own tree is busy, missing, not clean or not at this commit"; rc=1; continue
  fi
  while read -r key val; do
    case $key in
      worktree) cand=$val ;;
      HEAD) [ -z "$w$pre" ] && [ "$cand" != "$prep" ] && [ "$cand" != "$prep2" ] || continue
            if [ "$val" = "$new" ] && [ -z "$(git -C "$cand" status --porcelain 2>/dev/null)" ] && pkgs_ok "$cand"; then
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
  if [ -n "$pre" ] && [ "$have" != "$(cut -d" " -f1 "$pin")" ]; then
    say "$new: its tools/lock.tsv is not the pinned one yet; the land will require the pin"
  elif [ "$have" != "$(cut -d" " -f1 "$pin")" ]; then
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
  # Doug D2452: the lander ran tools/landcheck on this exact commit and it passed (the cheap checks, before the
  # build). Its code is the new commit's, pinned by the lock rows checked just above.
  if [ -n "$pre" ]; then lcwhy="early build, no land: the stamp is checked at the land"
  elif ! lcwhy=$(landcheck_ok "$new" "$common"); then
    say "master -> $new REFUSED: $lcwhy (run tools/landcheck <branch> first)"; rc=1; continue
  fi
  say "master -> $new $lcwhy"
  # sve-v r4: package build outputs must be the package's own files; a symlink into another
  # checkout (e.g. a land worktree that moves with every land) breaks the pinned provenance
  links=$(pkg_links "$w" "$common")
  if [ -n "$links" ]; then
    say "master -> $new REFUSED: $links"; rc=1; continue
  fi
  # D2557. The isolated gate loads its own adjacent regeneration helper.
  if [[ ${CF_REGEN_INPUTS:-} != /* || ! -f $CF_REGEN_INPUTS || -L $CF_REGEN_INPUTS ]]; then
    say "master -> $new REFUSED: CF_REGEN_INPUTS must name an absolute regular non-symlink file"; rc=1; continue
  fi
  t=$(mktemp -d /tmp/phasec-gate.XXXXXX) || { say "master -> $new REFUSED: gate scratch unavailable"; rc=1; continue; }
  if ! git archive "$new" tools/gates.py tools/regen.py tools/owner_records.py | tar -x -C "$t" 2>/dev/null ||
      ! cmp -s "$t/tools/gates.py" <(git show "$new:tools/gates.py") ||
      ! cmp -s "$t/tools/owner_records.py" <(git show "$new:tools/owner_records.py") ||
      ! cmp -s "$t/tools/regen.py" <(git show "$new:tools/regen.py"); then
    say "master -> $new REFUSED: cannot extract exact gates.py, owner_records.py and regen.py"; case $t in /tmp/phasec-gate.*) rm -rf -- "$t" ;; esac; rc=1; continue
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
  cacheon=$(lake_cache_off "$w")
  if [ -n "$cacheon" ]; then
    say "master -> $new REFUSED: Lake artifact cache: $cacheon"; case $t in /tmp/phasec-gate.*) rm -rf -- "$t" ;; esac; rc=1; continue
  fi
  # burn-3 r1: never trust the lander's CertiFFI build outputs (a cold CertiFFI build is seconds);
  # the package oleans stay trusted (their checkouts are at the pinned rev and clean, pkgs_ok)
  case $w in /*) [ -f "$w/lakefile.toml" ] && [ -f "$w/tools/gates.py" ] && wipe "$w/.lake/build" ;;
    *) say "master -> $new REFUSED: worktree path '$w' is not absolute"; case $t in /tmp/phasec-gate.*) rm -rf -- "$t" ;; esac; rc=1; continue ;; esac
  # Doug D2188 (b): start from the verified seed of the current master's admitted build, if any
  key=$(ready_key "$old" "$w" "$common"); seed="cold: this is the early build"
  if [ -z "$pre" ]; then
    # key, wall and log are used from a copy that hashes to the pin; the stored ones may be replaced meanwhile
    x="$common/phasec-ready$sl/$new"; mkdir "$t/ready"; cp -- "$x/key" "$x/wall" "$x/build.log" "$t/ready/" 2>/dev/null
    read -r _ rh rx 2>/dev/null < "$common/phasec-ready$sl.pin" || rx=""
    if [ -n "$key" ] && [ -n "$rx" ] && [ "$rx" = "$(extra_hash "$t/ready")" ] && [ "$key" = "$(cat "$t/ready/key")" ]; then seed=$(seed_restore "$w" "$new" "$common" "phasec-ready$sl")
    else seed="cold: none stored, or master, lock, packages or toolchain changed since"; fi
  fi
  case $seed in
    warm*) seed="prebuilt${seed#warm}"; echo "---- early build of $new used: manifest $rh" >> "$logf" ;;
    *) [ -n "$pre" ] || echo "---- no early build for $new: $seed" >> "$logf"
       if [ "$pre" = night ]; then wipe "$w/.lake/build"; seed="cold: nightly full rebuild"; elif [ -n "$only" ]; then :; elif [ -n "$pre" ]; then seed=$(start_from "$w" "$old" "$common" "$sl" "$ot" "$new"); else seed=$(seed_restore "$w" "$old" "$common"); fi ;;
  esac
  echo "---- seed for $new: $seed" >> "$logf"
  bad=""; if [[ $seed == cold* ]]; then
    [ ! -e "$w/.lake/build" ] || bad="$w/.lake/build cannot be cleared"   # never build on leftovers
    [ "$pre" != 1 ] || [ "$(git rev-parse -q --verify refs/heads/master)" = "$main" ] || bad="master moved before its build was copied; start again"
  fi
  if [ -n "$bad" ]; then
    say "master -> $new REFUSED: $bad"; case $t in /tmp/phasec-gate.*) rm -rf -- "$t" ;; esac; rc=1; continue
  fi
  case $seed in prebuilt*) from=prebuilt ;; warm*) from=seed ;; *) from=cold ;; esac
  say "$new: build starts from $from, tree $w"
  if [ -n "$only" ] && [ $from != prebuilt ]; then
    say "master -> $new REFUSED: PHASEC_REQUIRE_PREBUILT is set and there is no usable early build (${seed})"; case $t in /tmp/phasec-gate.*) rm -rf -- "$t" ;; esac; rc=1; continue
  fi
  s0=$(date +%s.%N)
  mask=0-9,15-19; mem=48G; how=(); nt=8
  [ -z "$pre" ] || { mask=$cpus; mem=${memg}G; nt=$threads; how=(--collect --unit="$(early_unit "$sl")"); }
  [ "$pre" != night ] || how=(--unit=$nu-lake --nice=19)
  (cd "$w" && systemd-run --user --scope --quiet "${how[@]}" --slice=fleet-land.slice -p MemoryMax=$mem \
      taskset -c $mask env LAKE_ARTIFACT_CACHE=false LEAN_NUM_THREADS=$nt timeout 7200 "$lake" build $libs) > "$blog" 2>&1
  brc=$?
  [ $brc -ne 0 ] || find "$w/.lake/build" -type f -name "*.setup.json" -delete   # Lake only writes these (Doug D3605)
  bman=$( [ $brc -eq 0 ] && seed_manifest "$w/.lake/build")   # burn-3 MED-1: before the gates run
  wall=$(python3 -c "import sys; print(f'{float(sys.argv[2]) - float(sys.argv[1]):.1f}')" "$s0" "$(date +%s.%N)")
  { echo "---- build $new in $w: rc=$brc wall=${wall}s (${seed%% *})"; grep -E "Built |error|Build completed" "$blog"; } >> "$logf"
  [ -z "$pre" ] || say "END slot=${sl:-1} commit=$new base=$old rc=$brc modules=$(grep -c "Built " "$blog") manifest=${bman:-none}"
  if [ $brc -ne 0 ]; then
    if [ $brc -eq 124 ]; then
      say "master -> $new REFUSED: hook build exceeded 7200 s (runaway backstop, RULES 6)"
    else
      say "master -> $new REFUSED: hook build failed (rc=$brc)"; tail -20 "$blog" >&2
    fi
    case $t in /tmp/phasec-gate.*) rm -rf -- "$t" ;; esac; rc=1; continue
  fi
  ctlog=$blog; ctwall=$wall
  if [ $from = prebuilt ]; then   # C-time (report only) gets the early build's log and time too
    ctlog="$t/ctime.log"; cat "$t/ready/build.log" "$blog" > "$ctlog"
    ctwall=$(python3 -c "import sys; print(f'{float(sys.argv[1]) + float(sys.argv[2]):.1f}')" "$(cat "$t/ready/wall")" "$wall")
  fi
  if [ -n "$pre" ]; then
    post=$(post_bad); now=$(git rev-parse -q --verify refs/heads/master); late=""
    if [ "$now" != "$main" ] && [ "$now" != "$old" ]; then   # an early build keeps its result, with the old base in its key
      if [ "$pre" = night ]; then post="$post${post:+; }master moved"; else late=1; fi
    elif [ "$old" != "$main" ] && [ "$now" != "$old" ] && [ "$(pin_of "$common" "$ot")" != "$old" ]; then late=1   # the other slot's commit it sits on is gone
    fi
    [ -n "$key" ] && [ "$key" = "$(ready_key "$old" "$w" "$common")" ] || post="$post${post:+; }no key, or lock, packages or toolchain changed"
    if [ -n "$post" ]; then say "early build of $new NOT stored: $post"; rc=1
    else
      store=phasec-ready$sl; [ "$pre" != night ] || store=phasec-night
      echo "$key" > "$t/key" && echo "$wall" > "$t/wall" && [ -s "$t/key" ] && [ -s "$t/wall" ] && [ -s "$blog" ] || rm -f -- "$t/key"   # then not stored
      ready=$(seed_save "$w" "$new" "$common" "$bman" "$store" "$t")
      say "early build of $new (build ${wall}s, ${seed%% *}): $ready, manifest $bman"; case $ready in seeded*) stored=1; [ "$pre" = night ] || own_drop "$common" "$sl" ;; *) rc=1 ;; esac
      if [ -n "$late" ] && [ -n "$stored" ]; then
        say "early build of $new sits on ${old:0:12}, but master is ${now:0:12}: no land can use it; prebuild --reuse <commit on the new master> starts from it"; rc=3
      fi
    fi
    case $t in /tmp/phasec-gate.*) rm -rf -- "$t" ;; esac; continue
  fi
  if ! out=$(CF_REGEN_INPUTS="$CF_REGEN_INPUTS" python3 -I "$t/tools/gates.py" --root "$w" --base "$old" --build-log "$ctlog" --build-wall "$ctwall" 2>&1); then
    say "master -> $new REFUSED: gates failed (root $w)"; echo "$out" >&2; echo "$out" >> "$logf"; rc=1
  else
    # burn-3 S1: the checks above ran before the build; re-run them after the build and gates, so a
    # package or tree changed meanwhile (any change bumps a ctime or the git state) refuses this land
    post=$(post_bad)
    if [ -n "$post" ]; then
      say "master -> $new REFUSED: changed during the land (post-build re-check): $post"; echo "$out" >> "$logf"; rc=1
    else
      saved=$(seed_save "$w" "$new" "$common" "$bman")
      say "master -> $new admitted (build ${wall}s, ${seed%% *}); $saved"; echo "$out" >> "$logf"
      # the early build is the seed now: drop it, but only under the tree's lock; otherwise the next early build does
      x="$common/phasec-ready$sl/$new"
      if [ -n "$mine" ] && [[ $saved == seeded* ]] && [ -d "$x" ] && [ "$(pin_of "$common" "$sl")" = "$new" ]; then
        rm -f -- "${common:?}/phasec-ready$sl.pin"; chmod -R u+w "$x"; rm -rf -- "$x"
      fi
    fi
  fi
  case $t in /tmp/phasec-gate.*) rm -rf -- "$t" ;; esac
done
[ -z "$pre" ] || [ -n "$stored" ] || rc=1   # rc 0 of an early or nightly build means: stored
exit $rc
