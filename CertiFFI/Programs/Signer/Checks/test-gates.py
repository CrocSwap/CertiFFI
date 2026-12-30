#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Negative and positive tests of tools/gates.py (lane 4, P6). Each scenario copies the worktree's
sources into a scratch directory under <root>/.lake/probe/tests (the packages are symlinked, never
copied or hard-linked), seeds violations, builds when the check is semantic, and asserts that the
named check FAILS with each expected message (and that the unseeded tree passes).
Usage: python3 tools/test-gates.py [--root DIR] [--only NAME]. Exit 0 iff every assertion holds.
Deletion safety (boss 15:01Z): each scenario process makes its own scratch dir with tempfile.mkdtemp
under <root>/.lake/probe, writes a marker in it, and removes only that dir and paths inside it while
the marker is present; --root must be a CertiFFI worktree (tools/gates.py and lakefile.toml present).
Speed (boss rule 8, 12:24Z; nothing a gate enforces or a plant asserts changes): a scenario copy is
seeded with the worktree's own CertiFFI build (a plain copy of .lake/build; hard links only where the
scenario builds nothing), so Lake rebuilds only planted modules; gates.py runs once per distinct scenario tree state (all gates,
one semantic pass) and each assertion reads its own check's section of that run; without --only the
scenarios run as child processes, PAR at a time."""
import argparse, hashlib, importlib.util, json, os, re, shutil, subprocess, sys, tempfile, time

import builtins as _b, hashlib as _h
_OWN = "CertiFFI/Programs/Signer/"
def _recs(d):
    try: return {r.split("\t")[1]: r.split("\t")[0] for r in _b.open(os.path.join(d, _OWN, "Evidence/records.tsv")).read().splitlines()[1:]}
    except OSError: return {}
def owned(p):
    p = os.fspath(p) if not isinstance(p, int) else p
    if isinstance(p, int) or "/tools/" not in p or os.path.exists(p): return p
    d, rel = p.split("/tools/", 1)
    k = _recs(d).get(rel)
    if k in ("data", "check"): return os.path.join(d, _OWN, "Evidence" if k == "data" else "Checks", rel)
    if rel.startswith("facts/") and os.path.exists(os.path.join(d, _OWN, "Inputs", rel)): return os.path.join(d, _OWN, "Inputs", rel)
    return p
def open(p, *a, **k): return _b.open(owned(p), *a, **k)
def register(d, add=()):
    """records.tsv, the owner index and the lock row of the index follow the edited owner files; no other lock row does.
    add: (kind, path) of new records."""
    ev = os.path.join(d, _OWN, "Evidence/records.tsv")
    if not os.path.exists(ev): return
    sha = lambda b: _h.sha256(b).hexdigest(); old = _b.open(ev, "rb").read(); out = []
    for l in old.decode().splitlines():
        k, r, h = l.split("\t"); f = os.path.join(d, _OWN, "Evidence" if k == "data" else "Checks", r)
        out.append(f"{k}\t{r}\t{sha(_b.open(f, 'rb').read())}" if k in ("data", "check") and os.path.exists(f) else l)
    for k, r in add:
        out.append(f"{k}\t{r}\t{sha(_b.open(os.path.join(d, _OWN, 'Evidence' if k == 'data' else 'Checks', r), 'rb').read())}")
    new = ("\n".join(out) + "\n").encode()
    if new == old: return
    ix = os.path.join(d, "tools/owner-index.tsv"); i0 = _b.open(ix, "rb").read()
    i1 = i0.replace(sha(b"Signer\0" + old).encode(), sha(b"Signer\0" + new).encode()); assert i1 != i0, "index row"
    lk = os.path.join(d, "tools/lock.tsv"); l0 = _b.open(lk).read(); _b.open(ev, "wb").write(new); _b.open(ix, "wb").write(i1)
    _b.open(lk, "w").write(l0.replace("file\ttools/owner-index.tsv\t" + sha(i0), "file\ttools/owner-index.tsv\t" + sha(i1)))

ap = argparse.ArgumentParser()
ap.add_argument("--root", default=".")
ap.add_argument("--only")
A = ap.parse_args()
ROOT = os.path.realpath(A.root)
# Doug D2171: the content hashes of the ruled plant clauses (witRuled's h→, vacRuled's h→), as C-claim prints them
H_RULED = "253b3f2f3f5b7568"
H_VAC = "88ba417ecc991344"
# burn-5 Q3 review plants: the rulings' hashes as issued (q3LitBase's clause; q3ShiftBase's h.2→;
# q3DefBody's clause while Q3Leaf's body was `True`, before it became `y = y`)
H_LIT = "4b9e3f2a3e7ebbd4"
H_SHIFT = "e220713e1beb595a"
H_DEF = "9cfaebfefb533477"
# reviewer-2 LOW / boss 08:16Z: re-issue evidence (q3RiBase's literal clause; q3Ri / q3RiBad, swept)
H_RI = "ab98e1c3537694d2"
H_RI2 = "c8ae2b034a116290"
H_RI3 = "1f245b63b9ee21dc"
if not (os.path.isfile(os.path.join(ROOT, "tools", "gates.py")) and os.path.isfile(os.path.join(ROOT, "lakefile.toml"))):
    sys.exit(f"test-gates: {ROOT} is not a CertiFFI worktree (no tools/gates.py + lakefile.toml); refusing")
BASE = MARK = None
if A.only:   # a scenario process: its own fresh scratch dir; the parent creates and removes nothing
    os.makedirs(os.path.join(ROOT, ".lake", "probe"), exist_ok=True)
    BASE = os.path.realpath(tempfile.mkdtemp(prefix=f"tests-{A.only}-", dir=os.path.join(ROOT, ".lake", "probe")))
    MARK = os.path.join(BASE, ".test-gates-owned")
    open(MARK, "w").write(f"{os.getpid()}\n")


def own_rmtree(path):
    """Remove path only if it is BASE or inside it and BASE still carries this process's marker."""
    real = os.path.realpath(path)
    if BASE is None or not (real == BASE or real.startswith(BASE + os.sep)):
        sys.exit(f"test-gates: refusing to remove {path}: not inside this run's scratch dir {BASE}")
    if not os.path.isfile(MARK):
        sys.exit(f"test-gates: refusing to remove {path}: marker {MARK} missing")
    if os.path.lexists(real):
        shutil.rmtree(real)
LAKE = shutil.which("lake") or os.path.expanduser("~/.elan/bin/lake")
FAILS = []


def package_link(d):
    dest = os.path.join(d, ".lake", "packages")
    os.makedirs(dest, exist_ok=True)
    os.symlink(os.path.join(ROOT, ".lake", "packages", "OSWitness"), os.path.join(dest,"OSWitness"))
    for f in ("lakefile.toml","lake-manifest.json"):
        shutil.copy(os.path.join(ROOT, f), d)


def relock_test(d):
    register(d)
    subprocess.run([sys.executable, "-I", os.path.join(d,"tools/relock.py"), "--root", d], check=True)


def tracked_copy(d):
    """Every file that git tracks in ROOT, as it is in the worktree: a scenario of the lock needs all of them."""
    r = subprocess.run(["git", "-C", ROOT, "ls-files", "-z"], capture_output=True, check=True)
    for f in r.stdout.decode().split("\0"):
        if f:
            os.makedirs(os.path.dirname(os.path.join(d, f)), exist_ok=True)
            shutil.copy(os.path.join(ROOT, f), os.path.join(d, f), follow_symlinks=False)


def projection(d):
    """The flat tree in which the gates read the records of all programs, as C-evidence makes it."""
    import runpy
    api = runpy.run_path(os.path.join(d, "tools", "owner_records.py"))
    return str(api["replay"](d, api["view"](d)))


def flat(d):
    """A projection of d as a folder of its own in the scratch dir. The evidence plants go into it: the records of a
    program are either captures (named by their hash, not in the tree) or files under the program, and the checks
    read all of them at their logical names tools/... in exactly this tree."""
    out = d + "-flat"
    own_rmtree(out)
    shutil.copytree(projection(d), out, symlinks=True)
    return out


def recorded(p):
    """Where a file named in external.txt or images.tsv lies: @inputs/ is the input cache, a relative path the tree."""
    if p.startswith("@inputs/"):
        return os.path.join(os.environ.get("CF_INPUTS_DIR", os.path.expanduser("~/.cache/certiffi-inputs")), p[len("@inputs/"):])
    return os.path.join(ROOT, os.path.expanduser(p))


def ev_run(d, what, want_ok, needles, *args, cache=None):
    """run.py of a flat tree as C-evidence starts it (no cache in the environment unless one is given): rc and needles."""
    relock_projection(d)
    env = {k: v for k, v in os.environ.items() if k != "PHASEC_EVIDENCE_CACHE"}
    if cache: env["PHASEC_EVIDENCE_CACHE"] = cache
    r = subprocess.run([sys.executable, "-I", os.path.join(d, "tools", "evidence", "check", "run.py"), d, *args],
                       cwd=d, capture_output=True, text=True, env=env)
    out = r.stdout + r.stderr
    ok = (r.returncode == 0) == want_ok and all(n in out for n in needles)
    print(f"{'PASS' if ok else 'MISS'} evidence: {what}")
    if not ok:
        FAILS.append(f"evidence/{what}: expected rc {'0' if want_ok else '!=0'} with {needles}; got rc {r.returncode}:\n{out}")


def relock_projection(d):
    """The lock rows of a projection after a plant, so that the rule behind the lock is what refuses it."""
    p = os.path.join(d, "tools", "lock.tsv"); out = []
    for l in open(p, encoding="utf-8").read().splitlines():
        c = l.split("\t")
        if c[0] == "file" and os.path.isfile(os.path.join(d, c[1])):
            with open(os.path.join(d, c[1]), "rb") as f:
                c[2] = hashlib.sha256(f.read()).hexdigest()
        out.append("\t".join(c) + "\n")
    with open(p, "w", encoding="utf-8") as f:
        f.write("".join(out))


def as_repository(d):
    """d as a git repository of its own; its master is the land base that C-claim and C-evidence compare with."""
    env = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@x", GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@x")
    for args in (("init", "-q", "-b", "master"), ("add", "-A"), ("commit", "-q", "-m", "base")):
        subprocess.run(["git", "-C", d, *args], check=True, env=env)


def plantable_tables(lk):
    """Two locked tables that take a comment line: tables of tools/, because the generators check the records of a program
    by their hash; no lock.tsv, and no table of the generator registry (relock refuses a foreign line there)."""
    return [r[1] for r in lk if r[0] == "file" and re.fullmatch(r"tools/[^/]+\.tsv", r[1])
            and r[1] not in ("tools/lock.tsv", "tools/regen.tsv")][:2]


def copy(name, lib="copy"):
    """A scenario tree. lib: "copy" a plain copy of the library (a scenario that builds writes into it), "link" hard links to
    it (one that only reads it: a semantic gate without a build), None no library (gates that read no .olean)."""
    d = os.path.join(BASE, name)
    own_rmtree(d)
    os.makedirs(os.path.join(d, ".lake"))
    for x in ("CertiFFI", "tools", "docs"):        # docs: A6-PINMAP registers literals there
        shutil.copytree(os.path.join(ROOT, x), os.path.join(d, x))
    tracked_copy(d)                                # the rest: .gitignore, inputs, lake files; the folders above bring the generated files
    os.symlink(os.path.join(ROOT, ".lake", "packages"), os.path.join(d, ".lake", "packages"))
    if lib and os.path.isdir(os.path.join(ROOT, ".lake", "build")):   # seed: Lake's traces are content hashes
        shutil.copytree(os.path.join(ROOT, ".lake", "build"), os.path.join(d, ".lake", "build"),
                        copy_function=os.link if lib == "link" else shutil.copy2)
    return d


def claims9(text):
    """D2466 K1: tools/claims.tsv has a 9th column, wkind. A plant table written with the 8 earlier columns gets
    `wkind` in its header and `recorded` on each row that names a witness (`-` on one that does not), so the
    plants keep testing what they test; the ladder scenario plants wkind itself."""
    out = []
    for i, l in enumerate(text.split("\n")):
        c = l.split("\t")
        if len(c) == 8:
            l += "\twkind" if i == 0 else ("\t-" if c[6] == "-" else "\trecorded")
        out.append(l)
    return "\n".join(out)


def write(d, rel, text):
    if rel.replace(os.sep, "/") == "tools/claims.tsv":
        text = claims9(text)
    p = owned(os.path.join(d, rel))
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, "w", encoding="utf-8") as f:
        f.write(text)


def append(d, rel, text):
    with open(os.path.join(d, rel), "a", encoding="utf-8") as f:
        f.write(text)


def with_programs_lib(d):
    p = os.path.join(d, "lakefile.toml")
    t = open(p, encoding="utf-8").read()
    if 'name = "CertiFFI.Programs"' not in t:
        t += '\n[[lean_lib]]\nname = "CertiFFI.Programs"\nroots = []\nglobs = ["CertiFFI.Programs.+"]\n'
    open(p, "w", encoding="utf-8").write(t)


def build(d):
    """Build every lean_lib of the scenario's lakefile, as the land hook does."""
    import tomllib
    with open(os.path.join(d, "lakefile.toml"), "rb") as f:
        libs = [l["name"] for l in tomllib.load(f).get("lean_lib", [])]
    r = subprocess.run(["systemd-run", "--user", "--scope", "--quiet", "--slice=fleet.slice", "-p", "MemoryMax=12G",
                        "nice", "-n", "19", "env", "LEAN_NUM_THREADS=4", "timeout", "175", LAKE, "build", *libs],
                       cwd=d, capture_output=True, text=True)
    if r.returncode != 0:
        FAILS.append(f"{os.path.basename(d)}: scenario build failed: {(r.stdout + r.stderr)[-400:]}")
    return r.returncode == 0


_RUNS = {}
# the gates that read the semantic run (gates.py sem_bad/semantic); they share one gates.py process per tree state
RELEASE = {"C-imgbind", "C-wkind", "C-fidelity", "C-cover", "C-bridge"}   # Doug D2589: gates.py --release
SEMANTIC = {"C-card", "C-below", "C-generic", "C-thin", "C-split", "C-claim", "C-fixture", "G-exec", "G-ledger"}
HDR = re.compile(r"^([A-Za-z][\w-]*): (OK|NOT RUN|LEFT OUT|FAILED, \d+ findings?,) [\d.]+ s(?:, but it ran only in part)?$")


def tree_key(d, extra):
    """Content hash of the scenario tree outside .lake (sources, registries, logs) plus the extra args."""
    h = hashlib.sha256(repr(extra).encode())
    for dp, dns, fns in os.walk(d):
        dns[:] = sorted(x for x in dns if not (dp == d and x == ".lake"))
        for fn in sorted(fns):
            f = os.path.join(dp, fn)
            h.update(os.path.relpath(f, d).encode() + b"\0")
            with open(f, "rb") as fh:
                h.update(hashlib.sha256(fh.read()).digest())
    return h.hexdigest()


def gates(d, only, *extra):
    register(d)
    return _gates(d, only, *extra)


def _gates(d, only, *extra):
    """rc and output of gates.py --only ONLY on d. A semantic gate is read from one all-gates run per
    tree state (one semantic pass shared by its assertions): the parse line, ONLY's section, its status."""
    if only in RELEASE:        # Doug D2589: release checks run only under --release, each in its own process
        r = subprocess.run([sys.executable, "-I", os.path.join(d, "tools", "gates.py"), "--root", d, "--release",
                            "--only", only, *extra], capture_output=True, text=True)
        return r.returncode, r.stdout + r.stderr
    if only not in SEMANTIC:   # cheap check: its own process, as before
        r = subprocess.run([sys.executable, "-I", os.path.join(d, "tools", "gates.py"), "--root", d, "--only", only, *extra],
                           capture_output=True, text=True)
        return r.returncode, r.stdout + r.stderr
    k = (d, tree_key(d, extra))
    if k not in _RUNS:
        r = subprocess.run([sys.executable, "-I", os.path.join(d, "tools", "gates.py"), "--root", d, *extra],
                           capture_output=True, text=True)
        secs, cur, head = {}, None, []
        for line in (r.stdout + r.stderr).splitlines():
            m = HDR.match(line)
            if m:
                cur = m[1]; secs[cur] = [line]
            elif cur and line.startswith("  "):
                secs[cur].append(line)
            else:
                cur = None
                if not secs: head.append(line)
        _RUNS[k] = (head, secs, r.stdout + r.stderr)
    head, secs, full = _RUNS[k]
    if only not in secs:
        return 1, full + f"\n(test-gates: no section for {only})"
    return (0 if secs[only][0].split(": ", 1)[1].startswith("OK ") else 1), "\n".join(head + secs[only])


def expect_fail(scen, d, check, needles, *extra):
    t = time.perf_counter()
    rc, out = gates(d, check, *extra)
    ok = rc != 0 and f"{check}: FAIL" in out and all(n in out for n in needles)
    print(f"{'PASS' if ok else 'MISS'} {scen}: {check} fails ({time.perf_counter() - t:.2f} s)")
    if not ok:
        FAILS.append(f"{scen}/{check}: expected FAIL with {needles}; got:\n{out}")


def expect_ok(scen, d, check, *extra):
    rc, out = gates(d, check, *extra)
    ok = rc == 0 and f"{check}: OK" in out
    print(f"{'PASS' if ok else 'MISS'} {scen}: {check} passes")
    if not ok:
        FAILS.append(f"{scen}/{check}: expected OK; got:\n{out}")


PAR = 3


# Scenarios that are older than the tree and that nobody has repaired. They run nothing, they say so by name, and
# neither they nor a run of all scenarios with them counts as green (exit 3). To repair one: drop its row here and run it.
NOT_REPAIRED = {
    "claim": "it deletes every module that imports OSWitness and the lock needs those files; its rows name modules in "
             "CertiFFI/Programs/S. claim-rows tests C-claim on the real claims, but not these fine steps: exemptions, "
             "rulings and their dates, OPEN and SUSPENDED claims, the guard against the land base",
    "imgbind": "release check only: it asks for an image d69f2a75 that tools/images.tsv no longer lists",
    "ladder": "release check only: it reads tools/programs.tsv, which now lies under the program (Evidence/)",
    "cbridge": "release check only: its light copy lacks lake-manifest.json",
}


def scenario(name):
    return A.only == name


if not A.only:   # parent: every scenario as a child process, PAR at a time
    names = re.findall(r'^if scenario\("([\w-]+)"\)', open(__file__, encoding="utf-8").read(), re.M)
    t0, running, results = time.perf_counter(), [], {}
    todo = list(names)
    while todo or running:
        while todo and len(running) < PAR:
            n = todo.pop(0)
            running.append((n, time.perf_counter(), subprocess.Popen(
                [sys.executable, "-u", __file__, "--root", ROOT, "--only", n],
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)))
        for item in list(running):
            n, ts, pr = item
            if pr.poll() is not None:
                out = pr.stdout.read()
                results[n] = (pr.returncode, time.perf_counter() - ts, out)
                running.remove(item)
        time.sleep(0.5)
    bad = []
    for n in names:
        rc, dt, out = results[n]
        print(f"== {n}: rc={rc} {dt:.0f} s")
        print(out.rstrip())
        if rc != 0 and n not in NOT_REPAIRED: bad.append(n)
    old = [n for n in names if n in NOT_REPAIRED]
    print(f"test-gates (all, {PAR} parallel): {len(names) - len(bad) - len(old)} of {len(names)} scenarios OK; "
          f"failed: {', '.join(bad) or 'none'}; NOT REPAIRED, not run: {', '.join(old) or 'none'} "
          f"{time.perf_counter() - t0:.0f} s")
    sys.exit(1 if bad else 3 if old else 0)
if A.only not in re.findall(r'^if scenario\("([\w-]+)"\)', open(__file__, encoding="utf-8").read(), re.M):
    sys.exit(f"test-gates: no scenario {A.only!r}" + (" (boss D2436: run evidence-a and evidence-b)" if A.only == "evidence" else ""))
if A.only in NOT_REPAIRED:
    own_rmtree(BASE)
    print(f"NOT REPAIRED {A.only}: nothing was tested: {NOT_REPAIRED[A.only]}")
    sys.exit(3)


MOD = "module\n@[expose] public section\n"

# 0. the unseeded tree passes every check (C-time with a clean log)
if scenario("clean"):
    d = copy("clean")
    as_repository(d)
    if build(d):
        log = os.path.join(d, "build.log")
        write(d, "build.log", "✔ [1/1] Built CertiFFI.X (1.0s)\n")
        for c in ("G-dep", "C-layer", "C-importall", "C-card", "C-generic", "C-thin", "C-split", "C-claim", "G-exec",
                  "G-ledger", "G-lock", "C-srcpin", "C-flow", "C-gen",
                  "C-regress", "C-evidence", "C-level"):
            expect_ok("clean", d, c)
        expect_ok("clean", d, "C-time", "--build-log", log, "--build-wall", "10")
        # Doug D2301: past the real exemptions' date (--today only moves the clock forward) every gate stays
        # green and the exempted claims are NOT CITABLE
        rc, out = gates(d, "C-claim", "--today", "2099-01-01")
        nexp = out.count("INFO WARN EXPIRED claim ")
        ok = rc == 0 and "C-claim: OK" in out and nexp == len(__import__("ast").literal_eval(
            re.search(r"\nWITNESS_EXEMPT_IDS = (\{.*?\n\})", open(os.path.join(d, "tools", "gates.py"), encoding="utf-8").read(), re.S)[1]))
        print(f"{'PASS' if ok else 'MISS'} clean: past the exemption dates C-claim passes, {nexp} claims NOT CITABLE")
        if not ok:
            FAILS.append(f"clean/C-claim --today 2099-01-01: expected OK with every exempted claim EXPIRED; got rc={rc}:\n{out}")
        # boss 12:48Z: with card-vocab.tsv agreeing, a stale V/O name list fails C-card
        append(d, "tools/card-vocab-names.tsv", "V\tPlanted.notInV\n")
        expect_fail("clean", d, "C-card", ["tools/card-vocab-names.tsv: differs from the run\x27s V/O names while tools/card-vocab.tsv agrees (+0 -1"])

# 1. graph and literal checks (no build)
if scenario("graph"):
    d = copy("graph", lib="link")
    G = "CertiFFI"                              # the framework: every folder but Programs
    write(d, f"{G}/Card/A.lean", "module\npublic import CertiFFI.Join.B\ndef a := 1\n")
    write(d, f"{G}/Join/B.lean", "module\ndef b := 2\n")
    write(d, f"{G}/Card/C.lean", "module\nimport all CertiFFI.Join.B\nimport IsaWitness\ndef c := 3\n")
    write(d, f"{G}/Card/Agg.lean", "module\npublic import CertiFFI.Join.B\n")
    write(d, f"{G}/Card/D.lean", "module\n-- lp_secp256k1_Foo 07FEA54D\nimport CertiFFI.Programs.PlantedApp.Function.F\ndef d := 4\n")
    write(d, "CertiFFI/Programs/PlantedApp/Function/F.lean", "module\ndef f := 5\n")
    write(d, "CertiFFI/Programs/PlantedApp/Join/J.lean", "module\nimport CertiFFI.Programs.PlantedApp.Function.F\ndef j := 6\n")
    append(d, "lakefile.toml", '\n[[require]]\nname = "Mathlib"\ngit = "x"\nrev = "main"\n')
    expect_fail("graph", d, "G-dep", ["require 'Mathlib'"])
    expect_fail("graph", d, "C-layer", ["Card/A.lean:2: upward import CertiFFI.Join.B"])
    expect_fail("graph", d, "C-importall", ["aggregate module", "`import all CertiFFI.Join.B`",
                                            "library root IsaWitness"])
    expect_fail("graph", d, "C-generic", ["framework imports CertiFFI.Programs.PlantedApp.Function.F", "digest of signer-p2",
                                          "symbol prefix lp_secp256k1_"])
    expect_fail("graph", d, "C-thin", ["cross-lane import CertiFFI.Programs.PlantedApp.Function.F"])
    write(d, "CertiFFI/Programs/PlantedApp/Function/Plant.lean", "module\npublic import IsaWitness.Cycle.Proof.S3V2.PartMid\ndef p := 1\n")
    write(d, "CertiFFI/Programs/PlantedApp/Function/Plant2.lean", "module\npublic import OSWitness.Linux.KillFacts\npublic import OSWitness.Deploy.V1\ndef p2 := 1\n")
    expect_fail("graph", d, "C-card", ["Plant.lean:2: import IsaWitness.Cycle.Proof.S3V2.PartMid: only CertiFFI.Card modules may import IsaWitness",
                                       "Plant2.lean:2: import OSWitness.Linux.KillFacts is not an OSWitness interface module",
                                       "Card/C.lean:3: import IsaWitness is not a card interface module"])

# 2b. C-card semantic (card vocabulary) on real IsaWitness modules of the pinned store
if scenario("card"):
    d = copy("card")
    with_programs_lib(d)
    write(d, "tools/card-interface.tsv", "module\tkind\tnote\nIsaWitness.Cycle.Interface.Vocab\tcard\ttest card module\n")
    write(d, "CertiFFI/Card/TgPlant/CardOk.lean", "module\npublic import IsaWitness.Cycle.Interface.Vocab\n@[expose] public section\n"
          "noncomputable def okDef := @IsaWitness.Std.Cycle.ModelEmulatorOff\n"
          "theorem okProj {s} (h : IsaWitness.Std.Cycle.DataMemoryBacked s) : ∀ va : BitVec 64, "
          "(IsaWitness.Std.Translate.cfgAt s va).isSome := h.cfg\n"
          "theorem okUnfold {s} (h : IsaWitness.Std.Cycle.ModelEmulatorOff s) : IsaWitness.Std.Cycle.ModelEmulatorOff s := by\n"
          "  unfold IsaWitness.Std.Cycle.ModelEmulatorOff at h ⊢; exact h\n"
          "theorem okCases {s} (h : IsaWitness.Std.Cycle.DataMemoryBacked s) : True := by cases h; trivial\n"
          "theorem okInj {a b} (h : IsaWitness.Std.DebugOp.changeState a = IsaWitness.Std.DebugOp.changeState b) : a = b := by\n"
          "  injection h\n"
          "theorem okDecide : IsaWitness.Std.PacKey.ia ≠ IsaWitness.Std.PacKey.ib := by decide\nend\n")
    write(d, "CertiFFI/Card/TgPlant/CardBad.lean", "module\npublic import IsaWitness.Cycle.Proof.S3V2.PartMid\n@[expose] public section\n"
          "theorem citesInternal : True := by have := @IsaWitness.Std.Cycle.Proof.S3V2.s3_partMid; trivial\n"
          "def usesAux : {n : Nat // True} := ⟨0, by have := @IsaWitness.Std.Cycle.Proof.S3V2.s3_partMid; trivial⟩\n"
          "theorem badSimp : IsaWitness.Std.Cycle.Proof.S3V2.prefixRegFn = IsaWitness.Std.Cycle.Proof.S3V2.prefixRegFn := by\n"
          "  simp [IsaWitness.Std.Cycle.Proof.S3V2.prefixRegFn]\nend\n")
    # per-definition OSWitness rows (Doug 17:56Z): a listed constant is usable; an unlisted constant of
    # the same module is not; a row with the wrong module or a missing constant fails
    write(d, "tools/oswitness-constants.tsv", "constant\tmodule\tnote\n"
          "OSWitness.Standard.EntryY.AccessOK\tOSWitness.Standard.V1EntryY\ttest\n"
          "OSWitness.Standard.EntryY.Closed\tOSWitness.Contract.Row\twrong module\n"
          "OSWitness.Standard.EntryY.ghostConst\tOSWitness.Standard.V1EntryY\tmissing\n")
    write(d, "CertiFFI/Card/TgPlant/OswRows.lean", "module\npublic import OSWitness.Standard.V1EntryY\n@[expose] public section\n"
          "noncomputable def oswOk := @OSWitness.Standard.EntryY.AccessOK\n"
          "noncomputable def oswBad := @OSWitness.Standard.EntryY.Restores\nend\n")
    # per-definition card rows (boss 19:33Z): listed IsaWitness constants are usable (and a listed
    # theorem citable) through their module's import; an unlisted constant of that module is not; a
    # row with the wrong module or a missing constant fails
    write(d, "tools/card-constants.tsv", "constant\tmodule\tselector\n"
          "IsaWitness.Export.S7.classifySound\tIsaWitness.Cycle.Export.S7\tIsaWitness.Cycle.Export.S7\n"
          "IsaWitness.Export.S7.classifyDecodeAgrees\tIsaWitness.Cycle.Export.S7\tIsaWitness.Cycle.Export.S7\n"
          "IsaWitness.Std.Cycle.ModelEmulatorOff\tIsaWitness.Cycle.Export.S7\tIsaWitness.Cycle.Export.S7\n"
          "IsaWitness.Export.S7.ghostC\tIsaWitness.Cycle.Export.S7\tIsaWitness.Cycle.Export.S7\n")
    write(d, "CertiFFI/Card/TgPlant/CardConst.lean", "module\npublic import IsaWitness.Cycle.Export.S7\n@[expose] public section\n"
          "theorem cardcOk : True := by have := IsaWitness.Export.S7.classifySound; trivial\n"
          "theorem cardcCite : True := by have := IsaWitness.Export.S7.classifyDecodeAgrees; trivial\n"
          "theorem cardcBad : True := by have := @IsaWitness.Export.S7.classifyComplete; trivial\nend\n")
    write(d, "CertiFFI/Programs/ZqProg/Function/NotCard.lean", "module\npublic import IsaWitness.Cycle.Interface.Vocab\ndef nc := 1\n")
    if build(d):
        expect_fail("card", d, "C-card", ["NotCard.lean:2: import IsaWitness.Cycle.Interface.Vocab: only CertiFFI.Card modules may import IsaWitness",
                                          "CardBad.lean:2: import IsaWitness.Cycle.Proof.S3V2.PartMid is not a card interface module",
                                          "citesInternal (CertiFFI.Card.TgPlant.CardBad): uses IsaWitness constant IsaWitness.Std.Cycle.Proof.S3V2.s3_partMid",
                                          "usesAux", "badSimp", "card vocabulary V:",
                                          "oswBad (CertiFFI.Card.TgPlant.OswRows): uses OSWitness constant OSWitness.Standard.EntryY.Restores",
                                          "OSWitness.Standard.EntryY.Closed: per-definition OSWitness row says module OSWitness.Contract.Row, but it is declared in",
                                          "OSWitness.Standard.EntryY.ghostConst: per-definition OSWitness row names a constant that is not in the environment",
                                          "cardcBad (CertiFFI.Card.TgPlant.CardConst): uses IsaWitness constant IsaWitness.Export.S7.classifyComplete",
                                          "IsaWitness.Std.Cycle.ModelEmulatorOff: per-definition card row says module IsaWitness.Cycle.Export.S7, but it is declared in",
                                          "IsaWitness.Export.S7.ghostC: per-definition card row names a constant that is not in the environment",
                                          "card vocabulary V delta vs tools/card-vocab-names.tsv: +"])
        rc, out = gates(d, "C-card")
        if any(x in out for x in ("okDef", "okProj", "okUnfold", "okCases", "okInj", "okDecide", "oswOk", "cardcOk", "cardcCite")):
            FAILS.append(f"card/C-card: vocabulary use was refused:\n{out}")

# 2d. C-card G4 (boss C-card (A), 07:58Z): a kind-defs interface module adds vocabulary (uses) but
# no citable theorem (theorem-bearing Data modules included); a bad kind fails
if scenario("carddefs"):
    d = copy("carddefs")
    with_programs_lib(d)
    write(d, "tools/card-interface.tsv", "module\tkind\tnote\n"
          "IsaWitness.Cycle.Interface.Vocab\tcard\ttest card module\n"
          "IsaWitness.Cycle.Interface.Outcome\tdefs\tclean definition-only module\n"
          "IsaWitness.Forms.LogicalShift.Data\tdefs\tdefinition module holding theorems\n"
          "IsaWitness.Forms.Common.Data0\tdefs\tdefinition module holding theorems\n"
          "IsaWitness.Forms.Common.Data2\tdefs\tdeclares a Monad instance (not allowlisted)\n")
    write(d, "CertiFFI/Programs/Signer/Function/Card/Defs/DefsUse.lean", "module\npublic import IsaWitness.Cycle.Interface.Outcome\n"
          "public import IsaWitness.Forms.LogicalShift.Data\npublic import IsaWitness.Forms.Common.Data0\n"
          "public import IsaWitness.Forms.Common.Data2\n"
          "@[expose] public section\n"
          "noncomputable def okOutcome := @IsaWitness.Std.Cycle.CycleOutcome\n"
          "theorem citesDefsThm : True := by have := @IsaWitness.Forms.Impl.Forms.LogicalShift.frames; trivial\n"
          "theorem citesData0 : True := by have := @IsaWitness.Forms.Impl.agree_SP_EL0; trivial\n"
          "def CardShape : Prop := True\n"
          "theorem instStmt : @IsaWitness.Forms.Impl.Forms.ScalarFP.Effects.instMonad = "
          "@IsaWitness.Forms.Impl.Forms.ScalarFP.Effects.instMonad := rfl\nend\n")
    # burn-3 08:20Z plant 1: a card claim carrying a Prop-valued def of a defs module as a hypothesis
    write(d, "CertiFFI/Programs/Signer/Function/Card/Proofs/Smuggle.lean", "module\npublic import CertiFFI.Programs.Signer.Function.Card.Defs.DefsUse\n"
          "@[expose] public section\n"
          "theorem smuggleDefs (s t : IsaWitness.Std.State) (h : IsaWitness.Std.Cycle.TakenMem s t) : "
          "CardShape := trivial\nend\n")
    write(d, "tools/claims.tsv", "theorem\tstatement\tprogram\tpremises\tnote\tstatus\twitness\tunexercised\n"
          "smuggleDefs\tCardShape\tS\t-\tplant: defs-module Prop def as a hypothesis\tPROVED\t-\t-\n")
    relock_test(d)
    if build(d):
        expect_fail("carddefs", d, "C-card", [
            "citesDefsThm (CertiFFI.Programs.Signer.Function.Card.Defs.DefsUse): cites IsaWitness theorem IsaWitness.Forms.Impl.Forms.LogicalShift.frames",
            "citesData0 (CertiFFI.Programs.Signer.Function.Card.Defs.DefsUse): cites IsaWitness theorem IsaWitness.Forms.Impl.agree_SP_EL0",
            "instStmt (CertiFFI.Programs.Signer.Function.Card.Defs.DefsUse): uses IsaWitness constant IsaWitness.Forms.Impl.Forms.ScalarFP.Effects.instMonad"])
        expect_fail("carddefs", d, "C-claim", ["smuggleDefs: hypothesis h : IsaWitness.Std.Cycle.TakenMem s t is not a named premise"])
        rc, out = gates(d, "C-card")
        if "okOutcome" in out or "declares theorem" in out:
            FAILS.append(f"carddefs/C-card: the clean definition-only module or its vocabulary was refused:\n{out}")
        write(d, "tools/card-interface.tsv", "module\tkind\tnote\nIsaWitness.Cycle.Interface.Vocab\tcards\tbad kind\n")
        expect_fail("carddefs", d, "C-card", ["kind 'cards' of IsaWitness.Cycle.Interface.Vocab is not one of"])

# 2e. C-below (D4610): new statements that belong to IsaWitness or OSWitness, and their neighbours that do not
if scenario("below"):
    d = copy("below")
    write(d, "CertiFFI/Card/PlantedBelow.lean", "module\npublic import CertiFFI.Card.Walk.Memory\n"
          "public import OSWitness.Deploy.V1\n@[expose] public section\nnamespace CertiFFI.Card.PlantedBelow\n"
          "def armOnly (s : IsaWitness.Std.State) : Prop := s = s\n"
          "theorem armFact (s : IsaWitness.Std.State) : armOnly s := rfl\n"
          "theorem linuxFact (c : OSWitness.Contract.OSContract) : c = c := rfl\n"
          "theorem neither (n : Nat) : n = n := rfl\n"
          "def Stays (s : IsaWitness.Std.State) : Prop := armOnly s\n"
          "theorem aboutWhatStays (s : IsaWitness.Std.State) : Stays s := rfl\n"
          "theorem proofOnly : True := by have := armFact; trivial\n"
          "def five (n : Nat) (s : IsaWitness.Std.State) : Prop := match n with | 5 => s = s | _ => True\n"
          "def six (n : Nat) (s : IsaWitness.Std.State) : Prop := match n with | 6 => s = s | _ => True\n"
          "theorem _x (s : IsaWitness.Std.State) : s = s := rfl\nend CertiFFI.Card.PlantedBelow\nend\n")
    # ct2's plants (27 December 2026): a short name in a folder that stays, and a fact written as a definition
    write(d, "CertiFFI/Card/Walk/PlantedBelow.lean", "module\npublic import CertiFFI.Card.Walk.Memory\n"
          "@[expose] public section\nnamespace CertiFFI.Card.Walk.PlantedBelow\nabbrev S := IsaWitness.Std.State\n"
          "theorem shortName (s : S) : s = s := rfl\ndef Kept (s : IsaWitness.Std.State) : Prop := s = s\n"
          "theorem aboutKept (s : IsaWitness.Std.State) : Kept s := rfl\n"
          "set_option warningAsError false in\ndef asDef (s : IsaWitness.Std.State) : s = s := aboutKept s\n"
          "end CertiFFI.Card.Walk.PlantedBelow\nend\n")
    write(d, "CertiFFI/Math/PlantedBelow.lean", "module\npublic import OSWitness.Deploy.V1\n@[expose] public section\n"
          "theorem CertiFFI.Math.PlantedBelow.linux (c : OSWitness.Contract.OSContract) : c = c := rfl\nend\n")
    # ct2's fifth: a private structure and its constructor name each other
    write(d, "CertiFFI/Card/PlantedHidden.lean", "import CertiFFI.Card.Walk.Memory\nnamespace CertiFFI.Card.PlantedBelow\n"
          "private structure Hidden where\n  s : IsaWitness.Std.State\n"
          "def namesHidden (s : IsaWitness.Std.State) : Prop := (Hidden.mk s).s = s\nend CertiFFI.Card.PlantedBelow\n")
    append(d, "tools/layer-stay.tsv", "constant\tCertiFFI.Card.PlantedBelow.Stays\tplant\n")
    relock_test(d)
    if build(d):
        N, W = "CertiFFI.Card.PlantedBelow.", "CertiFFI.Card.Walk.PlantedBelow."
        expect_fail("below", d, "C-below", [f"{n}: a new statement about Arm alone" for n in (N + "armOnly", N + "armFact", N + "five",
                    N + "_x", N + "namesHidden", W + "S", W + "shortName", W + "asDef")] + [f"{n}: a new statement about Linux alone" for n in
                    (N + "linuxFact", "CertiFFI.Math.PlantedBelow.linux")] + [f"layer-stay-defs.tsv: {W}Kept is missing"])
        rc, out = gates(d, "C-below")
        for n in (N + "neither", N + "aboutWhatStays", N + "proofOnly", N + "Stays", W + "Kept", W + "aboutKept"):
            if n + ": a new" in out:
                FAILS.append(f"below/C-below: {n} was refused:\n{out}")
        with open(os.path.join(d, ".lake", "probe", "layer-leaks.tsv"), encoding="utf-8") as f:
            digest = {r[0]: r[2] for r in (l.rstrip("\n").split("\t") for l in f)}
        if digest[N + "five"] == digest[N + "six"]:
            FAILS.append("below/C-below: two statements with another pattern in a match have the same digest")

# 2b'. no-cite CertiFFI module (boss 11:2xZ, card_v1 held): a CertiFFI module listed as `defs` in
# card-interface.tsv contributes its defs, never a citable theorem; a registered claim may not live in it.
if scenario("nocite"):
    d = copy("nocite")
    with_programs_lib(d)
    write(d, "tools/card-interface.tsv", "module\tkind\tnote\n"
          "IsaWitness.Cycle.Interface.Vocab\tcard\ttest card module\n"
          "CertiFFI.Programs.Signer.Function.Card.Proofs.Held\tdefs\theld (no-cite) CertiFFI module\n")
    write(d, "CertiFFI/Programs/Signer/Function/Card/Proofs/Held.lean", "module\n@[expose] public section\n"
          "def HeldShape : Prop := True\n"
          "def heldVal : Nat := 3\n"
          "theorem card_v1 : HeldShape := trivial\nend\n")
    write(d, "CertiFFI/Programs/Signer/Function/Card/Proofs/HeldUse.lean", "module\npublic import CertiFFI.Programs.Signer.Function.Card.Proofs.Held\n"
          "@[expose] public section\n"
          "theorem citesHeld : HeldShape := card_v1\n"
          "theorem usesHeldDef : heldVal = 3 := rfl\nend\n")
    write(d, "tools/claims.tsv", "theorem\tstatement\tprogram\tpremises\tnote\tstatus\twitness\tunexercised\n"
          "card_v1\tHeldShape\tS\t-\tplant: claim declared in a no-cite module\tPROVED\t-\t-\n")
    relock_test(d)
    if build(d):
        expect_fail("nocite", d, "C-card", [
            "citesHeld: cites theorem card_v1 of no-cite (defs) module CertiFFI.Programs.Signer.Function.Card.Proofs.Held"])
        expect_fail("nocite", d, "C-claim", [
            "card_v1: registered claim is declared in no-cite (defs) module CertiFFI.Programs.Signer.Function.Card.Proofs.Held"])
        rc, out = gates(d, "C-card")
        if "usesHeldDef" in out:
            FAILS.append(f"nocite/C-card: a def of the no-cite module (heldVal) was refused:\n{out}")
        write(d, "tools/card-interface.tsv", "module\tkind\tnote\n"
              "IsaWitness.Cycle.Interface.Vocab\tcard\ttest card module\n"
              "CertiFFI.Programs.Signer.Function.Card.Proofs.Held\tcard\tbad: CertiFFI module as card\n")
        expect_fail("nocite", d, "C-card", ["CertiFFI module CertiFFI.Programs.Signer.Function.Card.Proofs.Held may only be kind defs"])


# 2c. supersession (D1746): a card citing a superseded M1 theorem fails C-card, since its module is not
# in card-interface.tsv; the replacement passes. Needs the card modules in the store: a store without
# them is a FAIL (burn-3), not a skip, since the card interface would then be unbuildable. The old module is an
# EXPORT module (scenario card has the internal one): InstrFrameCycleSplit, whose successor ...SplitPL is in the table.
# LIMIT: this repository's history has no row for the old module, so it stands for a replaced one; that it was once
# allowed is not shown. The replacement that must pass is a theorem of Export.S7: the row of ...SplitPL grants no citation.
SUPERSEDED_OLEAN = os.path.join(ROOT, ".lake", "packages", "IsaWitness", ".lake", "build", "lib", "lean",
                                "IsaWitness", "Cycle", "Export", "InstrFrameCycleSplit.olean")
if scenario("supersede"):
    if not os.path.exists(SUPERSEDED_OLEAN):
        FAILS.append("supersede: the IsaWitness store has no Cycle.Export.InstrFrameCycleSplit (rebuild at the card rev)")
    else:
        d = copy("supersede")
        write(d, "CertiFFI/Card/TgPlant/Sup.lean", "module\npublic import IsaWitness.Cycle.Export.S7\n"
              "public import IsaWitness.Cycle.Export.InstrFrameCycleSplit\n@[expose] public section\n"
              "theorem okNew : True := by have := @IsaWitness.Export.S7.classifySound; trivial\n"
              "theorem citesOld : True := by have := @IsaWitness.Std.Cycle.InstrFrame.cycle_agree_split; trivial\nend\n")
        if build(d):
            expect_fail("supersede", d, "C-card", ["import IsaWitness.Cycle.Export.InstrFrameCycleSplit is not a card interface module",
                                                   "citesOld (CertiFFI.Card.TgPlant.Sup)"])
            rc, out = gates(d, "C-card")
            if "okNew" in out:
                FAILS.append(f"supersede/C-card: the replacement theorem was refused:\n{out}")

# 2. semantic checks: C-thin, C-split, G-exec, C-generic (semantic), G-ledger
if scenario("semantic"):
    d = copy("semantic")
    with_programs_lib(d)
    G, P = "CertiFFI/Grades/TgPlant", "CertiFFI/Programs/ZqProg"
    write(d, f"{G}/Interface/I.lean", MOD + "theorem t : True := trivial\ninstance instX : Inhabited (Fin 3) := ⟨0⟩\ndef okDef : Nat := 1\nend\n")
    write(d, f"{G}/Defs/D.lean", MOD + "theorem d : 1 = 1 := rfl\nstructure St where\n  n : Nat\n  ok : n = n\nend\n")
    write(d, f"{G}/Interface/Priv.lean", "module\nprivate theorem plantThm : True := trivial\ndef okPub : Nat := 1\n")
    write(d, f"{G}/Proofs/P.lean", MOD + "def pubDef : Nat := 1\ntheorem fine : True := trivial\nend\nprivate def priv : Nat := 2\n")
    write(d, f"{G}/Proofs/Ax.lean", MOD + "axiom bad : False\ntheorem usesBad : 1 = 2 := bad.elim\nend\n")
    write(d, f"{P}/Function/F.lean", MOD + "def CertiFFI.Programs.ZqProg.Function.f : Nat := 5\nend\n")
    write(d, f"{G}/Defs/G.lean", "module\npublic import CertiFFI.Programs.ZqProg.Function.F\n@[expose] public section\n"
          "def g : Nat := CertiFFI.Programs.ZqProg.Function.f + 0\nend\n")
    write(d, f"{P}/Deploy/Defs/Dep.lean", MOD +
          "namespace CertiFFI.Programs.ZqProg\ndef depA : Nat := 1\ndef depB : Nat := 2\nend CertiFFI.Programs.ZqProg\nend\n")
    write(d, f"{P}/Evidence/ledgers/ZqProg.tsv", "clause\tkernel\tmechanism\tevidence\tverdict\tjustification\n"
          "CertiFFI.Programs.ZqProg.depA\tk\tm\te\tv\tj\nCertiFFI.Programs.ZqProg.ghost\tk\tm\te\tv\tj\n")
    write(d, f"{P}/Evidence/records.tsv", "kind\tpath\tsha256\ndata\tledgers/ZqProg.tsv\t-\n")
    subprocess.run([sys.executable, "-I", os.path.join(d, "tools/owner-draft.py"), d, "--write"], check=True)
    relock_test(d)
    if build(d):
        expect_fail("semantic", d, "C-thin", ["Interface.I: theorem t", "Interface.I: instance instX",
                                              "Interface.Priv: theorem"])
        rc, out = gates(d, "C-split")            # Doug D2651: C-split only reports, it never fails
        ok = rc == 0 and all(n in out for n in ("Defs.D: proof-carrying d", "Proofs.P: non-private def pubDef"))
        print(f"{'PASS' if ok else 'MISS'} semantic: C-split reports both and does not fail")
        if not ok: FAILS.append(f"semantic/C-split: expected OK with both reports; got:\n{out}")
        if "St.ok" in out or "mk.inj" in out:
            FAILS.append("semantic/C-split: structure projections or generated lemmas were flagged")
        expect_fail("semantic", d, "G-exec", ["usesBad uses axiom bad"])
        expect_fail("semantic", d, "C-generic", ["g (CertiFFI.Grades.TgPlant.Defs.G) mentions CertiFFI.Programs.ZqProg.Function.f"])
        expect_fail("semantic", d, "G-ledger", ["depB: no ledger row", "row CertiFFI.Programs.ZqProg.ghost names no public Deploy constant"])

# 3. C-claim with stand-ins for the OSWitness constants
if scenario("claim"):
    d = copy("claim")
    with_programs_lib(d)
    # the stand-ins below redefine OSWitness.Deploy names: drop every module of this copy that imports an
    # OSWitness module, transitively, so the semantic run doesn't import both (a fixed list went stale when
    # master d861c1e's heap stack started importing OSWitness.Deploy.Interface; d is this scenario's own copy)
    srcs = {}
    for dp, _, fs in os.walk(os.path.join(d, "CertiFFI")):
        for fn in fs:
            if fn.endswith(".lean"):
                p = os.path.join(dp, fn)
                with open(p, encoding="utf-8") as f:
                    srcs[os.path.relpath(p, d)[:-5].replace(os.sep, ".")] = (p, re.findall(
                        r"^(?:public )?(?:meta )?import (\S+)", f.read(), re.M))
    drop = {m for m, (_, im) in srcs.items() if any(i.startswith("OSWitness.") for i in im)}
    while True:
        more = {m for m, (_, im) in srcs.items() if m not in drop and any(i in drop for i in im)}
        if not more:
            break
        drop |= more
    for m in sorted(drop):
        p = srcs[m][0]
        if not os.path.realpath(p).startswith(os.path.realpath(d) + os.sep):
            sys.exit(f"test-gates: refusing to remove {p}: outside the scenario copy {d}")
        os.remove(p)
    write(d, "CertiFFI/Programs/Signer/Function/Card/Defs/Fake.lean", MOD + """structure OSWitness.Deploy.DeploymentConstraints where
  Executes : Nat → Prop
structure ChipA where
  n : Nat
  ok : n = n
def OSWitness.Deploy.Trust (_ : OSWitness.Deploy.DeploymentConstraints) : Prop := True
def OSWitness.Deploy.ExecSingleThread (_ : OSWitness.Deploy.DeploymentConstraints) : Prop := True
def OSWitness.Deploy.v1Deploy (path : Nat) (chip : ChipA) (agree : chip.n = chip.n)
    (maintains : 1 = 1) (Executes : Nat → Prop) : OSWitness.Deploy.DeploymentConstraints := ⟨Executes⟩
def Shape (_ : OSWitness.Deploy.DeploymentConstraints) : Prop := True
def NotShape (_ : OSWitness.Deploy.DeploymentConstraints) : Prop := True
def PShape (_ : OSWitness.Deploy.DeploymentConstraints) (P : Prop) : Prop := P → True
def ModelOk : Prop := True
def ModelBad : Prop := True
def RtOk : Prop := True
def Proved : Prop := True
def PProved (_ : Nat) : Prop := True
def Inv0 (n : Nat) : Prop := n = n
def CardStmt (n : Nat) : Prop := n ≤ n + 1
def CardStmt2 (n : Nat) : Prop := CardStmt n
def CardStmt3 (n : Nat) : Prop := CardStmt2 n
theorem card_v1Z (n : Nat) : CardStmt n := Nat.le_succ n
theorem card_v1Q (n : Nat) : ∃ m, m = n + 1 := ⟨n + 1, rfl⟩
theorem card_v1Plant (n : Nat) : n = n := rfl
opaque hidden : Nat
def usesHidden : Nat := hidden
-- D2099 stand-in for the exemptable window guard (the real module imports OSWitness, dropped above),
-- parameterised like the real one (review-ct 05:01Z): the window [i0, i0 + n) is empty iff n = 0
def CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow (i0 n i : Nat) : Prop := i0 ≤ i ∧ i < i0 + n
end
""")
    H = "(path : Nat) (chip : ChipA) (agree : chip.n = chip.n) (E : Nat → Prop)"
    V = "(v1Deploy path chip agree rfl E)"
    X = "(∃ (path : Nat) (chip : ChipA) (agree : chip.n = chip.n) (E : Nat → Prop)"   # D2084 witnesses
    # boss D-OVERNIGHT Q3 C2: a planted package (root Q3Pkg: not CertiFFI, not Init/Std/Lean), so the
    # reach follows it by meaning; state 2 (below) re-pins it
    append(d, "lakefile.toml", '\n[[lean_lib]]\nname = "Q3Pkg"\nroots = []\nglobs = ["Q3Pkg.+"]\n')
    write(d, "Q3Pkg/Defs.lean", MOD + "def Q3Pkg.bound : Nat := 7\ndef Q3Pkg.stable : Nat := 3\ndef Q3Pkg.other : Nat := 1\n")
    write(d, "Q3Pkg/Same.lean", MOD + "def Q3Pkg.same : Nat := 5\n")
    # K5 C-fixture (Doug D2466): a fixture-pool bound (the FE.square Card1WritePool class) reached from a claim
    # STATEMENT fails; the same constant used only inside a PROOF is not in the statement closure and passes
    write(d, "CertiFFI/Programs/S/Fixtures/Pool.lean", MOD + "def CertiFFI.Programs.S.Fixtures.poolHi : Nat := 32\ndef CertiFFI.Programs.S.Fixtures.poolLo : Nat := 4\n"
          "def CertiFFI.Programs.S.Fixtures.inPool (x : Nat) : Prop := x < CertiFFI.Programs.S.Fixtures.poolHi\nend\n")
    write(d, "CertiFFI/Programs/S/Program/Proofs/Claims.lean",
          "module\npublic import CertiFFI.Programs.Signer.Function.Card.Defs.Fake\npublic import CertiFFI.Programs.S.Fixtures.Pool\npublic import Q3Pkg.Defs\npublic import Q3Pkg.Same\npublic section\nopen OSWitness.Deploy\n"
          f"theorem fixLeak {H} (h : ∀ x, CertiFFI.Programs.S.Fixtures.inPool x) : Shape {V} := trivial\n"
          f"theorem fixProofOnly {H} : Shape {V} := (fun (_ : Nat) => trivial) CertiFFI.Programs.S.Fixtures.poolHi\n"
          # runtime-arch 06:14Z: two def levels down (statement -> fixDeepA -> fixDeepB := poolLo) must FAIL too
          "def fixDeepB (x : Nat) : Prop := CertiFFI.Programs.S.Fixtures.poolLo ≤ x\n"
          "def fixDeepA (x : Nat) : Prop := fixDeepB x ∧ x = x\n"
          f"theorem fixDeep {H} (h : ∀ x, fixDeepA x) : Shape {V} := trivial\n"
          f"theorem good {H} (h1 : ExecSingleThread {V}) (h2 : Trust {V}) (x : Nat) (hx : {V}.Executes x) : Shape {V} := trivial\n"
          f"theorem extraHyp {H} (h : 1 = 2) : Shape {V} := trivial\n"
          f"theorem noRow (path : Nat) (chip : ChipA) (agree : chip.n = chip.n) (mt : 1 = 1) (E : Nat → Prop) : Shape (v1Deploy path chip agree mt E) := trivial\n"
          f"theorem wrongShape {H} : NotShape {V} := trivial\n"
          f"theorem smuggle {H} (u : {{u : Unit // False}}) : Shape {V} := trivial\n"
          f"theorem inst {H} [Inhabited Nat] : Shape {V} := trivial\n"
          f"theorem opaq {H} : Shape (v1Deploy (path + usesHidden) chip agree rfl E) := trivial\n"
          f"theorem unregistered {H} (h : 1 = 2) : Shape {V} := trivial\n"
          f"theorem modelOk {H} (m : ModelOk) : Shape {V} := trivial\n"
          f"theorem modelBad {H} (m : ModelBad) : Shape {V} := trivial\n"
          f"theorem propArg {H} : PShape {V} (1 = 2 → False) := fun _ => trivial\n"
          f"theorem premMissing {H} (h1 : ExecSingleThread {V}) (h2 : Trust {V}) : Shape {V} := trivial\n"
          f"theorem premExtra {H} : Shape {V} := trivial\n"
          f"theorem rtOk {H} (m : RtOk) : Shape {V} := trivial\n"
          f"def stubOk : Prop := ∀ {H}, ExecSingleThread {V} → Trust {V} → ∀ x, {V}.Executes x → Shape {V}\n"
          f"def stubBad : Prop := ∀ {H}, 1 = 2 → Shape {V}\n"
          f"theorem stubThm {H} : Shape {V} := trivial\n"
          f"def stubDone : Prop := ∀ {H}, ExecSingleThread {V} → Trust {V} → ∀ x, {V}.Executes x → Shape {V}\n"
          "theorem stubOkProof : stubDone := fun _ _ _ _ _ _ _ _ => trivial\n"
          f"theorem stubFlipOk {H} (h1 : ExecSingleThread {V}) (h2 : Trust {V}) (x : Nat) (hx : {V}.Executes x) : Shape {V} := trivial\n"
          f"theorem stubFlipBad {H} : Shape {V} := trivial\n"
          "theorem stubDrift : stubBad := fun _ _ _ _ _ => trivial\n"
          f"def stubType : Prop := ∀ (α : Type) {H}, Shape {V}\n"
          f"def stubNoRow : Prop := ∀ {H}, Shape {V}\n"
          f"def stubProved : Prop := ∀ {H}, Shape {V}\n"
          "theorem stubUnreg : stubProved := fun _ _ _ _ => trivial\n"
          "theorem citesStub (h : stubOk) : True := trivial\n"
          "theorem provedIt : Proved := trivial\n"
          "theorem pprovedIt : ∀ n, PProved n := fun _ => trivial\n"
          "theorem notExact : ModelOk ∧ True := ⟨trivial, trivial⟩\n"
          "theorem invLemma (n : Nat) : Inv0 n := rfl\n"
          "theorem stmtDirect (n : Nat) : CardStmt n := Nat.le_succ n\n"
          "theorem stmtUnfold (n : Nat) : n ≤ n + 1 := Nat.le_succ n\n"
          "theorem stmtAlias (n : Nat) : CardStmt2 n := Nat.le_succ n\n"
          "theorem stmtAlias2 (n : Nat) : CardStmt3 n := Nat.le_succ n\n"
          "theorem stmtExists (k : Nat) : ∃ m, m = k + 1 := ⟨k + 1, rfl⟩\n"
          "theorem otherExists (k : Nat) : ∃ m, m ≤ k := ⟨k, Nat.le_refl k⟩\n"
          "theorem otherEq (k : Nat) : k * 1 = k := Nat.mul_one k\n"
          "theorem otherLe (k : Nat) : k ≤ k := Nat.le_refl k\n"
          # Doug D2084: witnesses (agree, a proof binder later binders mention, is existential)
          f"theorem wGood : {X} (x : Nat), ExecSingleThread (v1Deploy path chip agree rfl E) ∧ Trust (v1Deploy path chip agree rfl E) ∧ (v1Deploy path chip agree rfl E).Executes x) := ⟨0, ⟨0, rfl⟩, rfl, fun _ => True, 0, trivial, trivial, trivial⟩\n"
          f"theorem wModel : {X}, ModelOk) := ⟨0, ⟨0, rfl⟩, rfl, fun _ => True, trivial⟩\n"
          f"theorem wRt : {X}, RtOk) := ⟨0, ⟨0, rfl⟩, rfl, fun _ => True, trivial⟩\n"
          f"theorem wRtExtra : {X}, RtOk ∧ RtOk) := ⟨0, ⟨0, rfl⟩, rfl, fun _ => True, trivial, trivial⟩\n"
          "axiom witAxiom : False\n"
          f"theorem wRtSorry : {X}, RtOk) := witAxiom.elim\n"
          f"theorem wRtUnfold : {X}, True) := ⟨0, ⟨0, rfl⟩, rfl, fun _ => True, trivial⟩\n"
          f"theorem witWrong {H} (m : RtOk) : Shape {V} := trivial\n"
          f"theorem witExtra {H} (m : RtOk) : Shape {V} := trivial\n"
          f"theorem witAx {H} (m : RtOk) : Shape {V} := trivial\n"
          f"theorem witDefW {H} (m : RtOk) : Shape {V} := trivial\n"
          f"theorem witUnfold {H} (m : RtOk) : Shape {V} := trivial\n"
          # D2084 spec v2 plants: a guarded hypothesis must be exercised (E := False no longer passes)
          f"theorem witVac {H} (h : ∀ x, E x → RtOk) : Shape {V} := trivial\n"
          f"theorem witExer {H} (h : ∀ x, E x → RtOk) : Shape {V} := trivial\n"
          f"theorem witRoot {H} (h : ∀ x, E x → RtOk) : Shape {V} := trivial\n"
          f"theorem witStale {H} (h : ∀ x, E x → RtOk) : Shape {V} := trivial\n"
          f"theorem witNeg {H} (h : ∀ x, E x → ¬ x = 1) : Shape {V} := trivial\n"
          # Doug D2157 (review-ct 05:33Z table): unexercised only by ruling or claim-level vacuity (id@L)
          f"theorem vacWitOnly {H} (k : Nat) (hk : k ≤ 1) (h : ∀ m : Nat, m = m → ∀ i : Nat, CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 k i → RtOk) : Shape {V} := trivial\n"
          f"theorem vacExtraHyp {H} (k : Nat) (hk : k ≤ 1) (h : ∀ m : Nat, m = m → ∀ i : Nat, CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 k i → RtOk) : Shape {V} := trivial\n"
          f"theorem vacRuled {H} (k : Nat) (hk : k ≤ 1) (h : ∀ m : Nat, m = m → ∀ i : Nat, CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 k i → RtOk) : Shape {V} := trivial\n"
          f"theorem vacClaimOk {H} (k : Nat) (hk : k = 0) (h : ∀ m : Nat, m = m → ∀ i : Nat, CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 k i → RtOk) : Shape {V} := trivial\n"
          f"theorem vacSorry {H} (k : Nat) (hk : k = 0) (h : ∀ m : Nat, m = m → ∀ i : Nat, CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 k i → RtOk) : Shape {V} := trivial\n"
          f"theorem vacLiteral {H} (h : ∀ n : Nat, n = 0 → ∀ i : Nat, CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 n i → RtOk) : Shape {V} := trivial\n"
          f"theorem vacSat {H} (h : ∀ n : Nat, n = 1 → ∀ i : Nat, CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 n i → RtOk) : Shape {V} := trivial\n"
          f"theorem vacMixed {H} (h : ∀ n : Nat, (n = 0 ∨ n = 1) → ∀ i : Nat, CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 n i → RtOk) : Shape {V} := trivial\n"
          f"theorem vacWrongClause {H} (h : ∀ n : Nat, n = 0 → ∀ i : Nat, CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 n i → RtOk) (g : ∀ n : Nat, n = 1 → ∀ i : Nat, CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 n i → RtOk) : Shape {V} := trivial\n"
          f"theorem vacHypsFalse {H} (k : Nat) (hk : k < 0) (h : ∀ m : Nat, m = m → ∀ i : Nat, CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 k i → RtOk) : Shape {V} := trivial\n"
          f"theorem witOr {H} (h : ∀ x, E x → (RtOk ∨ ∀ y : Nat, y = y → RtOk)) : Shape {V} := trivial\n"
          f"theorem wVac : {X}, ∀ x, E x → RtOk) := ⟨0, ⟨0, rfl⟩, rfl, fun _ => False, fun _ h => h.elim⟩\n"
          f"theorem wExer : {X}, (∀ x, E x → RtOk) ∧ ∃ x, ∃ (_ : E x), RtOk) := ⟨0, ⟨0, rfl⟩, rfl, fun _ => True, fun _ _ => trivial, 0, trivial, trivial⟩\n"
          f"theorem wNeg : {X}, ∀ x, E x → ¬ x = 1) := ⟨0, ⟨0, rfl⟩, rfl, fun _ => False, fun _ h => h.elim⟩\n"
          f"theorem wVacK1 : {X} (k : Nat), (k ≤ 1 ∧ (∀ m : Nat, m = m → ∀ i : Nat, CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 k i → RtOk)) ∧ (∃ m : Nat, ∃ (_ : m = m), ∀ i : Nat, CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 k i → RtOk)) := ⟨0, ⟨0, rfl⟩, rfl, fun _ => True, 0, ⟨Nat.zero_le _, fun _ _ _ _ => trivial⟩, 0, rfl, fun _ _ => trivial⟩\n"
          f"theorem wVacK0 : {X} (k : Nat), (k = 0 ∧ (∀ m : Nat, m = m → ∀ i : Nat, CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 k i → RtOk)) ∧ (∃ m : Nat, ∃ (_ : m = m), ∀ i : Nat, CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 k i → RtOk)) := ⟨0, ⟨0, rfl⟩, rfl, fun _ => True, 0, ⟨rfl, fun _ _ _ _ => trivial⟩, 0, rfl, fun _ _ => trivial⟩\n"
          f"theorem wVacN0 : {X}, (∀ n : Nat, n = 0 → ∀ i : Nat, CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 n i → RtOk) ∧ (∃ n : Nat, ∃ (_ : n = 0), ∀ i : Nat, CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 n i → RtOk)) := ⟨0, ⟨0, rfl⟩, rfl, fun _ => True, fun _ _ _ _ => trivial, 0, rfl, fun _ _ => trivial⟩\n"
          f"theorem wVacN1 : {X}, (∀ n : Nat, n = 1 → ∀ i : Nat, CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 n i → RtOk) ∧ (∃ n : Nat, ∃ (_ : n = 1), ∀ i : Nat, CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 n i → RtOk)) := ⟨0, ⟨0, rfl⟩, rfl, fun _ => True, fun _ _ _ _ => trivial, 1, rfl, fun _ _ => trivial⟩\n"
          f"theorem wVacMixed : {X}, (∀ n : Nat, (n = 0 ∨ n = 1) → ∀ i : Nat, CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 n i → RtOk) ∧ (∃ n : Nat, ∃ (_ : (n = 0 ∨ n = 1)), ∀ i : Nat, CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 n i → RtOk)) := ⟨0, ⟨0, rfl⟩, rfl, fun _ => True, fun _ _ _ _ => trivial, 1, Or.inr rfl, fun _ _ => trivial⟩\n"
          f"theorem wVacTwo : {X}, ((∀ n : Nat, n = 0 → ∀ i : Nat, CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 n i → RtOk) ∧ (∀ n : Nat, n = 1 → ∀ i : Nat, CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 n i → RtOk)) ∧ (∃ n : Nat, ∃ (_ : n = 0), ∀ i : Nat, CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 n i → RtOk)) := ⟨0, ⟨0, rfl⟩, rfl, fun _ => True, ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩, 0, rfl, fun _ _ => trivial⟩\n"
          f"theorem wVacHyps : {X} (k : Nat), (∀ m : Nat, m = m → ∀ i : Nat, CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 k i → RtOk) ∧ (∃ m : Nat, ∃ (_ : m = m), ∀ i : Nat, CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 k i → RtOk)) := ⟨0, ⟨0, rfl⟩, rfl, fun _ => True, 0, fun _ _ _ _ => trivial, 0, rfl, fun _ _ => trivial⟩\n"
          f"theorem lWitOnly : ∀ (path : Nat) (chip : ChipA) (agree : chip.n = chip.n) (E : Nat → Prop) (k : Nat) (hk : k ≤ 1) (h : ∀ m : Nat, m = m → ∀ i : Nat, CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 k i → RtOk), ¬ (∃ m : Nat, ∃ (_ : m = m), ∃ i : Nat, ∃ (_ : CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 0 i), True) := fun _ _ _ _ _ _ _ ⟨_, _, i, hi, _⟩ => by simp [CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow] at hi\n"
          f"theorem lExtraHyp : ∀ (path : Nat) (chip : ChipA) (agree : chip.n = chip.n) (E : Nat → Prop) (k : Nat) (hk : k ≤ 1) (h : ∀ m : Nat, m = m → ∀ i : Nat, CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 k i → RtOk) (_ : k = 0), ¬ (∃ m : Nat, ∃ (_ : m = m), ∃ i : Nat, ∃ (_ : CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 k i), True) := fun _ _ _ _ k _ _ hk0 ⟨_, _, i, hi, _⟩ => by subst hk0; simp [CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow] at hi\n"
          f"theorem lClaimOk : ∀ (path : Nat) (chip : ChipA) (agree : chip.n = chip.n) (E : Nat → Prop) (k : Nat) (hk : k = 0) (h : ∀ m : Nat, m = m → ∀ i : Nat, CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 k i → RtOk), ¬ (∃ m : Nat, ∃ (_ : m = m), ∃ i : Nat, ∃ (_ : CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 k i), True) := fun _ _ _ _ k hk _ ⟨_, _, i, hi, _⟩ => by subst hk; simp [CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow] at hi\n"
          f"theorem lSorry : ∀ (path : Nat) (chip : ChipA) (agree : chip.n = chip.n) (E : Nat → Prop) (k : Nat) (hk : k = 0) (h : ∀ m : Nat, m = m → ∀ i : Nat, CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 k i → RtOk), ¬ (∃ m : Nat, ∃ (_ : m = m), ∃ i : Nat, ∃ (_ : CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 k i), True) := witAxiom.elim\n"
          f"theorem lLiteral : ∀ (path : Nat) (chip : ChipA) (agree : chip.n = chip.n) (E : Nat → Prop) (h : ∀ n : Nat, n = 0 → ∀ i : Nat, CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 n i → RtOk), ¬ (∃ n : Nat, ∃ (_ : n = 0), ∃ i : Nat, ∃ (_ : CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 n i), True) := fun _ _ _ _ _ ⟨n, hn, i, hi, _⟩ => by subst hn; simp [CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow] at hi\n"
          f"theorem lMixed : ∀ (path : Nat) (chip : ChipA) (agree : chip.n = chip.n) (E : Nat → Prop) (h : ∀ n : Nat, (n = 0 ∨ n = 1) → ∀ i : Nat, CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 n i → RtOk), ¬ (∃ n : Nat, ∃ (_ : n = 0), ∃ i : Nat, ∃ (_ : CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 n i), True) := fun _ _ _ _ _ ⟨n, hn, i, hi, _⟩ => by subst hn; simp [CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow] at hi\n"
          f"theorem lWrongClause : ∀ (path : Nat) (chip : ChipA) (agree : chip.n = chip.n) (E : Nat → Prop) (h : ∀ n : Nat, n = 0 → ∀ i : Nat, CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 n i → RtOk) (g : ∀ n : Nat, n = 1 → ∀ i : Nat, CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 n i → RtOk), ¬ (∃ n : Nat, ∃ (_ : n = 0), ∃ i : Nat, ∃ (_ : CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 n i), True) := fun _ _ _ _ _ _ ⟨n, hn, i, hi, _⟩ => by subst hn; simp [CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow] at hi\n"
          f"theorem lHypsFalse : ∀ (path : Nat) (chip : ChipA) (agree : chip.n = chip.n) (E : Nat → Prop) (k : Nat) (hk : k < 0) (h : ∀ m : Nat, m = m → ∀ i : Nat, CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 k i → RtOk), ¬ (∃ m : Nat, ∃ (_ : m = m), ∃ i : Nat, ∃ (_ : CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 k i), True) := fun _ _ _ _ _ hk _ _ => absurd hk (Nat.not_lt_zero _)\n"
          f"theorem witExemptBad {H} (h : ∀ x, E x → ∀ y : Nat, y < 0 → RtOk) : Shape {V} := trivial\n"
          f"theorem witRuled {H} (h : ∀ x, E x → ∀ y : Nat, y = y → RtOk) : Shape {V} := trivial\n"
          # Doug D2171 (burn-5): the ruled clause of witRuled, changed (y = y + 0): its ruling's hash no longer matches
          f"theorem witRuledChg {H} (h : ∀ x, E x → ∀ y : Nat, y = y + 0 → RtOk) : Shape {V} := trivial\n"
          f"theorem witRuledNoHash {H} (h : ∀ x, E x → ∀ y : Nat, y = y → RtOk) : Shape {V} := trivial\n"
          f"theorem witRuledRoot {H} (h : ∀ x, E x → RtOk) : Shape {V} := trivial\n"
          # burn-5 Q3 review (06:44Z): H1 literals beyond 2^64, M1 a ruled id gone, M2 a reached def's body,
          # a shifted conjunct, binder renames only, row order
          f"def Q3Leaf (y : Nat) : Prop := y = y\n"
          f"theorem q3LitBase {H} (h : ∀ x, E x → ∀ y : Nat, y = 0 → RtOk) : Shape {V} := trivial\n"
          f"theorem q3Susp {H} (h : ∀ x, E x → ∀ y : Nat, y = 18446744073709551616 → RtOk) : Shape {V} := trivial\n"
          f"theorem suspCiter : True := (fun _ => trivial) @q3Susp\n"
          f"theorem q3Exp {H} (h : ∀ x, E x → ∀ y : Nat, y = 18446744073709551616 → RtOk) : Shape {V} := trivial\n"
          f"theorem expCiter : True := (fun _ => trivial) @q3Exp\n"
          f"theorem q3Lit {H} (h : ∀ x, E x → ∀ y : Nat, y = 18446744073709551616 → RtOk) : Shape {V} := trivial\n"
          f"theorem q3Gone {H} (h : (∀ x, E x → ∀ y : Nat, y = y → RtOk) ∨ False) : Shape {V} := trivial\n"
          f"theorem q3DefBody {H} (h : ∀ x, E x → ∀ y : Nat, y = y → Q3Leaf y) : Shape {V} := trivial\n"
          f"theorem q3ShiftBase {H} (h : (∀ x, E x → RtOk) ∧ (∀ x, E x → ∀ y : Nat, y = y → RtOk)) : Shape {V} := trivial\n"
          # q3Shift: a conjunct moved ahead of the ruled one; its id now names no clause (M1), and were it a
          # clause its content would differ (the hash covers all claim binders, N1). q3ShiftBase issued H_SHIFT
          f"theorem q3Shift {H} (h : (∀ x, E x → ∀ y : Nat, y = y → RtOk) ∧ (∀ x, E x → RtOk)) : Shape {V} := trivial\n"
          f"theorem q3Alpha {H} (h : ∀ a, E a → ∀ b : Nat, b = b → RtOk) : Shape {V} := trivial\n"
          f"theorem q3Order {H} (h : ∀ x, E x → ∀ y : Nat, y = y → RtOk) : Shape {V} := trivial\n"
          # re-issue evidence: a literal swept to a generated facts name (OK), one whose bound also changed (FAIL)
          f"def CertiFFI.Programs.Q3.Facts.q3Bound : Nat := 7\n"
          f"theorem q3RiBase {H} (h : ∀ x, E x → ∀ y : Nat, y = 7 → RtOk) : Shape {V} := trivial\n"
          f"theorem q3Ri {H} (h : ∀ x, E x → ∀ y : Nat, y = CertiFFI.Programs.Q3.Facts.q3Bound → RtOk) : Shape {V} := trivial\n"
          f"theorem q3RiBad {H} (h : ∀ x, E x → ∀ y : Nat, y = CertiFFI.Programs.Q3.Facts.q3Bound + 1 → RtOk) : Shape {V} := trivial\n"
          f"theorem q3PkgDef {H} (h : ∀ x, E x → ∀ y : Nat, y = Q3Pkg.bound → RtOk) : Shape {V} := trivial\n"
          f"theorem q3PkgUnreached {H} (h : ∀ x, E x → ∀ y : Nat, y = Q3Pkg.stable → RtOk) : Shape {V} := trivial\n"
          f"theorem q3PkgRepinSame {H} (h : ∀ x, E x → ∀ y : Nat, y = Q3Pkg.same → RtOk) : Shape {V} := trivial\n"
          f"theorem q3RiNs {H} (h : ∀ x, E x → ∀ y : Nat, y = CertiFFI.Programs.Q3.Facts.q3Bound → RtOk) : Shape {V} := trivial\n"
          # review-ct 02:31Z: HIGH-1 duplicate ids, HIGH-2 a mentioned Prop binder, HIGH-3 live table, MED-1 C1 listed
          f"theorem witDup {H} : (∀ x, E x → ∀ y : Nat, CertiFFI.Programs.Signer.Function.Card.LessThanBit.InWindow 0 x y → RtOk) → (∀ x, E x → ∀ y : Nat, y < 0 → RtOk) → Shape {V} := fun _ _ => trivial\n"
          f"theorem witDep {H} (h : ∀ x, E x → RtOk) (_ : h = h) : Shape {V} := trivial\n"
          f"theorem wDep : {X}, ∃ (h : ∀ x, E x → RtOk), h = h) := ⟨0, ⟨0, rfl⟩, rfl, fun _ => False, fun _ hx => hx.elim, rfl⟩\n"
          f"theorem witNegNeg {H} (h : ∀ x, E x → ¬¬ RtOk) : Shape {V} := trivial\n"
          f"theorem wNegNeg : {X}, ∀ x, E x → ¬¬ RtOk) := ⟨0, ⟨0, rfl⟩, rfl, fun _ => False, fun _ h => h.elim⟩\n"
          f"theorem witRuledNotUnex {H} (h : ∀ x, E x → RtOk) : Shape {V} := trivial\n"
          # review-ct 03:37Z: an unsatisfiable nested clause is neither exemptable nor skippable
          f"theorem witUnsatSub {H} (h : ∀ x, E x → (RtOk ∧ ∀ y : Nat, y < 0 → RtOk)) : Shape {V} := trivial\n"
          f"theorem witUnsatSubW {H} (h : ∀ x, E x → (RtOk ∧ ∀ y : Nat, y < 0 → RtOk)) : Shape {V} := trivial\n"
          f"theorem wUnsatW : {X}, (∀ x, E x → (RtOk ∧ ∀ y : Nat, y < 0 → RtOk)) ∧ ∃ x, ∃ (_ : E x), RtOk ∧ ∀ y : Nat, y < 0 → RtOk) := ⟨0, ⟨0, rfl⟩, rfl, fun _ => True, fun _ _ => ⟨trivial, fun _ h => absurd h (Nat.not_lt_zero _)⟩, 0, trivial, trivial, fun _ h => absurd h (Nat.not_lt_zero _)⟩\n"
          f"theorem wRuled : {X}, (∀ x, E x → ∀ y : Nat, y = y → RtOk) ∧ ∃ x, ∃ (_ : E x), ∀ y : Nat, y = y → RtOk) := ⟨0, ⟨0, rfl⟩, rfl, fun _ => True, fun _ _ _ _ => trivial, 0, trivial, fun _ _ => trivial⟩\n"
          f"theorem wRuledChg : {X}, (∀ x, E x → ∀ y : Nat, y = y + 0 → RtOk) ∧ ∃ x, ∃ (_ : E x), ∀ y : Nat, y = y + 0 → RtOk) := ⟨0, ⟨0, rfl⟩, rfl, fun _ => True, fun _ _ _ _ => trivial, 0, trivial, fun _ _ => trivial⟩\n"
          f"theorem wRi7 : {X}, (∀ x, E x → ∀ y : Nat, y = 7 → RtOk) ∧ ∃ x, ∃ (_ : E x), ∀ y : Nat, y = 7 → RtOk) := ⟨0, ⟨0, rfl⟩, rfl, fun _ => True, fun _ _ _ _ => trivial, 0, trivial, fun _ _ => trivial⟩\n"
          f"theorem wRiF : {X}, (∀ x, E x → ∀ y : Nat, y = CertiFFI.Programs.Q3.Facts.q3Bound → RtOk) ∧ ∃ x, ∃ (_ : E x), ∀ y : Nat, y = CertiFFI.Programs.Q3.Facts.q3Bound → RtOk) := ⟨0, ⟨0, rfl⟩, rfl, fun _ => True, fun _ _ _ _ => trivial, 0, trivial, fun _ _ => trivial⟩\n"
          f"theorem wRiF1 : {X}, (∀ x, E x → ∀ y : Nat, y = CertiFFI.Programs.Q3.Facts.q3Bound + 1 → RtOk) ∧ ∃ x, ∃ (_ : E x), ∀ y : Nat, y = CertiFFI.Programs.Q3.Facts.q3Bound + 1 → RtOk) := ⟨0, ⟨0, rfl⟩, rfl, fun _ => True, fun _ _ _ _ => trivial, 0, trivial, fun _ _ => trivial⟩\n"
          f"theorem wPkgD : {X}, (∀ x, E x → ∀ y : Nat, y = Q3Pkg.bound → RtOk) ∧ ∃ x, ∃ (_ : E x), ∀ y : Nat, y = Q3Pkg.bound → RtOk) := ⟨0, ⟨0, rfl⟩, rfl, fun _ => True, fun _ _ _ _ => trivial, 0, trivial, fun _ _ => trivial⟩\n"
          f"theorem wPkgU : {X}, (∀ x, E x → ∀ y : Nat, y = Q3Pkg.stable → RtOk) ∧ ∃ x, ∃ (_ : E x), ∀ y : Nat, y = Q3Pkg.stable → RtOk) := ⟨0, ⟨0, rfl⟩, rfl, fun _ => True, fun _ _ _ _ => trivial, 0, trivial, fun _ _ => trivial⟩\n"
          f"theorem wPkgS : {X}, (∀ x, E x → ∀ y : Nat, y = Q3Pkg.same → RtOk) ∧ ∃ x, ∃ (_ : E x), ∀ y : Nat, y = Q3Pkg.same → RtOk) := ⟨0, ⟨0, rfl⟩, rfl, fun _ => True, fun _ _ _ _ => trivial, 0, trivial, fun _ _ => trivial⟩\n"
          f"theorem wLit0 : {X}, (∀ x, E x → ∀ y : Nat, y = 0 → RtOk) ∧ ∃ x, ∃ (_ : E x), ∀ y : Nat, y = 0 → RtOk) := ⟨0, ⟨0, rfl⟩, rfl, fun _ => True, fun _ _ _ _ => trivial, 0, trivial, fun _ _ => trivial⟩\n"
          f"theorem wLit64 : {X}, (∀ x, E x → ∀ y : Nat, y = 18446744073709551616 → RtOk) ∧ ∃ x, ∃ (_ : E x), ∀ y : Nat, y = 18446744073709551616 → RtOk) := ⟨0, ⟨0, rfl⟩, rfl, fun _ => True, fun _ _ _ _ => trivial, 0, trivial, fun _ _ => trivial⟩\n"
          f"theorem wDefBody : {X}, (∀ x, E x → ∀ y : Nat, y = y → Q3Leaf y) ∧ ∃ x, ∃ (_ : E x), ∀ y : Nat, y = y → Q3Leaf y) := ⟨0, ⟨0, rfl⟩, rfl, fun _ => True, fun _ _ _ _ => by unfold Q3Leaf; first | rfl | trivial, 0, trivial, fun _ _ => by unfold Q3Leaf; first | rfl | trivial⟩\n"
          f"theorem wOr : {X}, (∀ x, E x → (RtOk ∨ ∀ y : Nat, y = y → RtOk)) ∧ ∃ x, ∃ (_ : E x), (RtOk ∨ ∀ y : Nat, y = y → RtOk)) := ⟨0, ⟨0, rfl⟩, rfl, fun _ => True, fun _ _ => Or.inl trivial, 0, trivial, Or.inl trivial⟩\nend\n")
    names = ["extraHyp", "noRow", "wrongShape", "smuggle", "inst", "opaq", "modelBad"]
    write(d, "tools/claims.tsv", "theorem\tstatement\tprogram\tpremises\tnote\tstatus\twitness\tunexercised\n"
          + "good\tShape\tS\tExecSingleThread,Trust,Executes,chip,agree\ttest\tPROVED\twGood\t-\n"
          + "fixLeak\tShape\tS\tchip,agree\tK5 plant\tPROVED\t-\t-\n"
          + "fixProofOnly\tShape\tS\tchip,agree\tK5 control\tPROVED\t-\t-\n"
          + "fixDeep\tShape\tS\tchip,agree\tK5 plant (2 levels)\tPROVED\t-\t-\n"

          + "modelOk\tShape\tS\tchip,agree,M-TEST\ttest\tPROVED\twModel\t-\n"
          + "".join(f"{n}\tShape\tS\tchip,agree\ttest\tPROVED\t-\t-\n" for n in names)
          + "propArg\tPShape\tS\tchip,agree\ttest\tPROVED\t-\t-\n"
          + "premMissing\tShape\tS\tchip,agree,ExecSingleThread\ttest\tPROVED\t-\t-\n"
          + "premExtra\tShape\tS\tchip,agree,M-TEST\ttest\tPROVED\t-\t-\n"
          + "rtOk\tShape\tS\tchip,agree,R-RT\ttest\tPROVED\twRt\t-\n"
          # Doug D2049 OPEN claim stubs
          + "stubOk\tShape\tS\tExecSingleThread,Trust,Executes,chip,agree\ttest\tOPEN\twGood\t-\n"
          + "stubBad\tShape\tS\tchip,agree\ttest\tOPEN\t-\t-\n"
          + "stubThm\tShape\tS\tchip,agree\ttest\tOPEN\t-\t-\n"
          + "stubOkProof\tShape\tS\tExecSingleThread,Trust,Executes,chip,agree\ttest\tPROVED\twGood\t-\n"
          + "stubFlipOk\tShape\tS\tExecSingleThread,Trust,Executes,chip,agree\ttest\tPROVED:stubDone\twGood\t-\n"
          + "stubFlipBad\tShape\tS\tchip,agree\ttest\tPROVED:stubDone\t-\t-\n"
          + "stubDrift\tShape\tS\tchip,agree\ttest\tPROVED\t-\t-\n"
          + "stubType\tShape\tS\tchip,agree\ttest\tOPEN\t-\t-\n"
          + "stubNoRow\tShape\tS\tchip,agree,M-NONE\ttest\tOPEN\t-\t-\n"
          + "stubProved\tShape\tS\tchip,agree\ttest\tOPEN\t-\t-\n"
          # Doug D2084 witness column
          + "witWrong\tShape\tS\tchip,agree,R-RT\ttest\tPROVED\twGood\t-\n"
          + "witExtra\tShape\tS\tchip,agree,R-RT\ttest\tPROVED\twRtExtra\t-\n"
          + "witAx\tShape\tS\tchip,agree,R-RT\ttest\tPROVED\twRtSorry\t-\n"
          + "witDefW\tShape\tS\tchip,agree,R-RT\ttest\tPROVED\tInv0\t-\n"
          + "witUnfold\tShape\tS\tchip,agree,R-RT\ttest\tPROVED\twRtUnfold\t-\n"
          # D2084 spec v2: guarded clauses exercised (reviewer-2 C1-C3)
          + "witVac\tShape\tS\tchip,agree\ttest\tPROVED\twVac\t-\n"
          + "witExer\tShape\tS\tchip,agree\ttest\tPROVED\twExer\t-\n"
          + "witRoot\tShape\tS\tchip,agree\ttest\tPROVED\twVac\th\n"
          + "witStale\tShape\tS\tchip,agree\ttest\tPROVED\twExer\tnope\n"
          + "witNeg\tShape\tS\tchip,agree\ttest\tPROVED\twNeg\t-\n"
          + "witOr\tShape\tS\tchip,agree\ttest\tPROVED\twOr\t-\n"
          + "vacWitOnly\tShape\tS\tchip,agree\ttest\tPROVED\twVacK1\th→@lWitOnly\n"
          + "vacExtraHyp\tShape\tS\tchip,agree\ttest\tPROVED\twVacK1\th→@lExtraHyp\n"
          + "vacRuled\tShape\tS\tchip,agree\ttest\tPROVED\twVacK1\th→\n"
          + "vacClaimOk\tShape\tS\tchip,agree\ttest\tPROVED\twVacK0\th→@lClaimOk\n"
          + "vacSorry\tShape\tS\tchip,agree\ttest\tPROVED\twVacK0\th→@lSorry\n"
          + "vacLiteral\tShape\tS\tchip,agree\ttest\tPROVED\twVacN0\th→@lLiteral\n"
          + "vacSat\tShape\tS\tchip,agree\ttest\tPROVED\twVacN1\th→\n"
          + "vacMixed\tShape\tS\tchip,agree\ttest\tPROVED\twVacMixed\th→@lMixed\n"
          + "vacWrongClause\tShape\tS\tchip,agree\ttest\tPROVED\twVacTwo\tg→@lWrongClause\n"
          + "vacHypsFalse\tShape\tS\tchip,agree\ttest\tPROVED\twVacHyps\th→@lHypsFalse\n"
          + "witExemptBad\tShape\tS\tchip,agree\ttest\tPROVED\twExer\th→\n"
          + "q3Order\tShape\tS\tchip,agree\ttest\tPROVED\twRuled\th→\n"
          + "witRuled\tShape\tS\tchip,agree\ttest\tPROVED\twRuled\th→\n"
          + "witRuledChg\tShape\tS\tchip,agree\ttest\tPROVED\twRuledChg\th→\n"
          + "witRuledNoHash\tShape\tS\tchip,agree\ttest\tPROVED\twRuled\th→\n"
          + "q3LitBase\tShape\tS\tchip,agree\ttest\tPROVED\twLit0\th→\n"
          + "q3Lit\tShape\tS\tchip,agree\ttest\tPROVED\twLit64\th→\n"
          + "q3Susp\tShape\tS\tchip,agree\ttest\tSUSPENDED\twLit64\th→\n"
          + "q3Exp\tShape\tS\tchip,agree\ttest\tPROVED\twLit64\th→\n"
          + "q3Gone\tShape\tS\tchip,agree\ttest\tPROVED\twRuled\th→\n"
          + "q3DefBody\tShape\tS\tchip,agree\ttest\tPROVED\twDefBody\th→\n"
          + "q3ShiftBase\tShape\tS\tchip,agree\ttest\tPROVED\twRuled\th.2→\n"
          + "q3Shift\tShape\tS\tchip,agree\ttest\tPROVED\twRuled\th.2→\n"
          + "q3Alpha\tShape\tS\tchip,agree\ttest\tPROVED\twRuled\th→\n"
          + "q3RiBase\tShape\tS\tchip,agree\ttest\tPROVED\twRi7\th→\n"
          + "q3Ri\tShape\tS\tchip,agree\ttest\tPROVED\twRiF\th→\n"
          + "q3RiBad\tShape\tS\tchip,agree\ttest\tPROVED\twRiF1\th→\n"
          + "q3RiNs\tShape\tS\tchip,agree\ttest\tPROVED\twRiF\th→\n"
          + "q3PkgDef\tShape\tS\tchip,agree\ttest\tPROVED\twPkgD\th→\n"
          + "q3PkgUnreached\tShape\tS\tchip,agree\ttest\tPROVED\twPkgU\th→\n"
          + "q3PkgRepinSame\tShape\tS\tchip,agree\ttest\tPROVED\twPkgS\th→\n"
          + "witRuledRoot\tShape\tS\tchip,agree\ttest\tPROVED\twExer\th\n"
          + "witDup\tShape\tS\tchip,agree\ttest\tPROVED\twExer\t-\n"
          + "witDep\tShape\tS\tchip,agree\ttest\tPROVED\twDep\t-\n"
          + "witNegNeg\tShape\tS\tchip,agree\ttest\tPROVED\twNegNeg\t-\n"
          + "witRuledNotUnex\tShape\tS\tchip,agree\ttest\tPROVED\twExer\t-\n"
          + "witUnsatSub\tShape\tS\tchip,agree\ttest\tPROVED\twExer\th→.2\n"
          + "witUnsatSubW\tShape\tS\tchip,agree\ttest\tPROVED\twUnsatW\t-\n")
    # reviewer-2 (b'): a Doug-listed exemption by clause id (an Eq guard, not InWindow), in this copy only
    gp = os.path.join(d, "tools", "gates.py")
    with open(gp, encoding="utf-8") as f:
        gsrc = f.read()
    assert gsrc.count("# end WITNESS_EXEMPT_IDS") == 1
    with open(gp, "w", encoding="utf-8") as f:
        f.write(gsrc.replace("# end WITNESS_EXEMPT_IDS",
                             'WITNESS_EXEMPT_IDS.update({"q3Susp": (("h→", "D9000 test", "2099-12-31", HLIT),), "q3Exp": (("h→", "D9000 test", "2020-01-01", "0000000000000000"),), "witRuled": (("h→", "D9000 test", "2099-12-31", HRULED),), "witRuledRoot": (("h", "D9000 test", "2099-12-31", HRULED),), "witGhost": (("h→", "D9000 test", "2099-12-31", HRULED),), "witRuledNotUnex": (("h→", "D9000 test", "2099-12-31", HRULED),), "vacRuled": (("h→", "D9000 test", "2099-12-31", HVAC),), "witRuledChg": (("h→", "D9000 test", "2099-12-31", HRULED),), "witRuledNoHash": (("h→", "D9000 test", "2099-12-31"),), "q3LitBase": (("h→", "D9000 test", "2099-12-31", HLIT),), "q3Lit": (("h→", "D9000 test", "2099-12-31", HLIT),), "q3Gone": (("h→", "D9000 test", "2099-12-31", HRULED),), "q3DefBody": (("h→", "D9000 test", "2099-12-31", HDEF),), "q3ShiftBase": (("h.2→", "D9000 test", "2099-12-31", HSHIFT),), "q3Shift": (("h.2→", "D9000 test", "2099-12-31", HSHIFT),), "q3Alpha": (("h→", "D9000 test", "2099-12-31", HRULED),), "q3Order": (("h→", "D9000 test", "2099-12-31", HRULED),), "q3RiBase": (("h→", "D9000 test", "2099-12-31", HRI1),), "q3Ri": (("h→", "D9000 test", "2099-12-31", HRI2, HRIQ3),), "q3RiBad": (("h→", "D9000 test", "2099-12-31", HRI3, HRIQ3),), "q3RiNs": (("h→", "D9000 test", "2099-12-31", HRI2, HRIGEN),), "q3PkgDef": (("h→", "D9000 test", "2099-12-31", "0000000000000000"),), "q3PkgUnreached": (("h→", "D9000 test", "2099-12-31", "0000000000000000"),), "q3PkgRepinSame": (("h→", "D9000 test", "2099-12-31", "0000000000000000"),)})\n# end WITNESS_EXEMPT_IDS'.replace("HRULED", repr(H_RULED)).replace("HVAC", repr(H_VAC)).replace("HLIT", repr(H_LIT)).replace("HDEF", repr(H_DEF)).replace("HSHIFT", repr(H_SHIFT)).replace("HRIQ3", repr(H_RI + "@CertiFFI.Programs.Q3.Facts")).replace("HRIGEN", repr(H_RI + "@CertiFFI.Q3")).replace("HRI1", repr(H_RI)).replace("HRI2", repr(H_RI2)).replace("HRI3", repr(H_RI3))))
    # Doug D2301 (reviewer-2 LOW-1 (b)): each dated claim's note carries gates.expiry_note (setup), except
    # the plants: witRuledChg has none, witRuledNotUnex a wrong date, premMissing (no exemption) a stale one
    _sp = importlib.util.spec_from_file_location("scen_gates", gp)
    _sg = importlib.util.module_from_spec(_sp)
    _sp.loader.exec_module(_sg)
    _cp = os.path.join(d, "tools", "claims.tsv")
    _rows = open(_cp, encoding="utf-8").read().split("\n")
    for _k, _l in enumerate(_rows[1:], 1):
        _c = _l.split("\t")
        if len(_c) < 8:
            continue
        _w = _sg.expiry_note(_sg.WITNESS_EXEMPT_IDS.get(_c[0], ()))
        _w = {"witRuledChg": None, "witRuledNotUnex": "NOT CITABLE after 2099-12-30 (D2301)",
              "premMissing": "NOT CITABLE after 2099-01-01 (D2301)"}.get(_c[0], _w)
        if _w:
            _c[4] += " " + _w
            _rows[_k] = "\t".join(_c)
    write(d, "tools/claims.tsv", "\n".join(_rows))
    write(d, "tools/card-statements.tsv", "theorem\tnote\ncard_v1Z\ttest\ncard_v1Q\ttest\nghostStmt\ttest\n")
    write(d, "tools/premises.tsv", "id\tkind\tconstant\tstatement\towner\tevidence\tverdict\tlevel\n"
          "chip\tv1deploy-param\tOSWitness.Deploy.v1Deploy\ts\tDoug\tdoc\tpending\tchip\n"
          "agree\tv1deploy-param\tOSWitness.Deploy.v1Deploy\ts\tDoug\tdoc\tpending\tos-deployment\n"
          "M-TEST\tmodel-premise\tModelOk\ts\tDoug\tdoc\tpending\tmodel\n"
          "R-RT\truntime-premise\tRtOk\ts\tDoug\tdoc\tpending\tprogram\n"
          "M-PROVED\tmodel-premise\tProved\ts\tDoug\tdoc\tpending\tmodel\n"
          "D-PPROVED\tdeployment-premise\tPProved\ts\tDoug\tdoc\tpending\tos-deployment\n")
    # reviewer-2 ruling guard: this copy is its own git repo, whose master is the land base. At the base:
    # the guard plants' hashes 1111..., q3Shift and q3Gone SUSPENDED. Now: changed hashes with no
    # evidence (gNoEv) / a new ruling id (gNewRul) / rename evidence (gRename) / '@function' with equal
    # sources (gFnOk) / evidence for another hash (gFnBad); q3Shift back to PROVED under the same ruling
    # (BAD), q3Gone under a new ruling id (OK)
    H1, H2 = "1111111111111111", "2222222222222222"
    gnow, cnow = open(gp, encoding="utf-8").read(), open(os.path.join(d, "tools", "claims.tsv"), encoding="utf-8").read()
    gbase = gnow.replace("# end WITNESS_EXEMPT_IDS", "WITNESS_EXEMPT_IDS.update({" + ", ".join(
        f'"{n}": (("h→", "D9000 test", "2099-12-31", "{H1}"),)' for n in ("gNoEv", "gNewRul", "gRename", "gFnOk", "gFnBad", "gFakeRul", "gScope", "gDateMove", "gDateNew", "gRegExp"))
        + f', "gDateFirst": (("h→", "D9000 test", "until the executed witness lands", "{H1}"),)'
        + "})\n# end WITNESS_EXEMPT_IDS")
    cbase = cnow
    for n in ("q3Shift", "q3Gone"):
        # (the note column may carry the D2301 expiry text)
        cbase, k = re.subn(rf"^({re.escape(n)}\tShape\tS\tchip,agree\t[^\t]*\t)PROVED\t", r"\1SUSPENDED\t", cbase, flags=re.M)
        assert k == 1, n
    write(d, "tools/gates.py", gbase)
    write(d, "tools/claims.tsv", cbase)
    # D9000: the plants' standing test ruling, its scope every planted WITNESS_EXEMPT_IDS name (this file's)
    d9000 = ",".join(sorted(set(re.findall(r'"(\w+)": \(\("h', open(__file__, encoding="utf-8").read()))))
    write(d, "tools/rulings.tsv", "id\tby\tdate\tscope\tnote\texpires\n"
          f"D9000\tDoug\t2026-12-17\t{d9000}\ttest\t2099-12-31\n"
          "D9001\tDoug\t2026-12-17\tgNewRul\ttest\t2099-12-31\nD9002\tDoug\t2026-12-17\tq3Gone\ttest\t2099-12-31\n"
          "D9003\tDoug\t2026-12-17\tq3PkgDef,q3PkgUnreached,q3PkgRepinSame\ttest\t2099-12-31\n"
          "D9004\tDoug\t2026-12-17\tgDateNew\ttest\t2099-12-31\nD9006\tDoug\t2026-12-17\tgRegNoExp\ttest\t-\nD9005\tDoug\t2026-12-17\tgRegExp\ttest\t2099-06-30\n")
    write(d, ".gitignore", ".lake/\n")
    gg = lambda *a: subprocess.run(["git", "-C", d, "-c", "user.name=t", "-c", "user.email=t@x", *a],
                                   capture_output=True, text=True)
    for args in (("init", "-q", "-b", "master"), ("add", "-A"), ("commit", "-q", "-m", "land base")):
        r = gg(*args)
        if r.returncode != 0:
            sys.exit(f"test-gates: claim: git {args[0]} failed: {r.stderr[:300]}")
    a = '"q3Gone": (("h→", "D9000 test", "2099-12-31", '
    assert gnow.count(a) == 1
    write(d, "tools/gates.py", gnow.replace(a, '"q3Gone": (("h→", "D9002 test re-ruling", "2099-12-31", ').replace(
        "# end WITNESS_EXEMPT_IDS", "WITNESS_EXEMPT_IDS.update({"
        f'"gNoEv": (("h→", "D9000 test", "2099-12-31", "{H2}"),), "gNewRul": (("h→", "D9001 test re-ruling", "2099-12-31", "{H2}"),), '
        f'"gRename": (("h→", "D9000 test", "2099-12-31", "{H2}", "{H1}@CertiFFI.Programs.Q3.Facts"),), '
        f'"gFnOk": (("h→", "D9000 test", "2099-12-31", "{H2}", "{H1}@function"),), '
        f'"gFnBad": (("h→", "D9000 test", "2099-12-31", "{H2}", "{"3" * 16}@function"),), '
        f'"gFakeRul": (("h→", "D9999 invented", "2099-12-31", "{H2}"),), "gScope": (("h→", "D9002 other claim", "2099-12-31", "{H2}"),), '
        f'"gDateMove": (("h→", "D9000 test", "2099-12-30", "{H2}", "{H1}@function"),), '
        f'"gDateNew": (("h→", "D9004 test re-ruling", "2099-12-30", "{H1}"),), '
        f'"gDateFirst": (("h→", "D9000 test", "2099-12-31", "{H1}"),), '
        f'"gRegExp": (("h→", "D9005 test ruling", "2099-12-31", "{H1}"),), '
        # reviewer-2 LOWs (D2266): malformed dates, a short entry, a cited ruling with no registered expiry
        f'"gBadDate": (("h→", "D9000 test", "2026-13-45", "{H1}"),), "gSoon": (("h→", "D9000 test", "soon", "{H1}"),), '
        f'"gShort": (("h→", "D9000 test"),), "gNoRul": (("h→", "Doug said so", "2099-12-31", "{H1}"),), "gRegNoExp": (("h→", "D9006 test ruling", "2099-12-31", "{H1}"),)'
        "})\n# end WITNESS_EXEMPT_IDS"))
    write(d, "tools/claims.tsv", cnow)
    relock_test(d)
    if build(d):
        rcg, outg = gates(d, "C-claim")
        for n in ("gNoEv", "gFnBad"):
            if f"{n}: ruled id h→: hash {H1} at the land base is now {H2} with the same ruling" not in outg:
                FAILS.append(f"claim/C-claim: the ruling guard missed {n}:\n{outg}")
        for n, i in (("gFakeRul", "D9999"), ("gScope", "D9002")):
            if f"{n}: ruled id h→: ruling id(s) {i} not in the land base's tools/rulings.tsv with {n} in scope" not in outg:
                FAILS.append(f"claim/C-claim: the ruling guard accepted the unregistered ruling id {i} for {n}:\n{outg}")
        # Doug D2266: hard expiry dates
        for nd in (
                   "gDateMove: ruled id h→: expiry date 2099-12-31 at the land base is now 2099-12-30 under the same ruling",
                   "gRegExp: ruled id h→: date 2099-12-31 is past ruling D9005's expiry 2099-06-30",
                   "gBadDate: ruled id h→: until '2026-13-45' is not a hard expiry date",
                   "gSoon: ruled id h→: until 'soon' is not a hard expiry date",
                   "gShort: WITNESS_EXEMPT_IDS entry ('h→', 'D9000 test') has no until date",
                   "gRegNoExp: ruled id h→: ruling D9006 has no registered expiry date",
                   "gNoRul: ruled id h→: ruling field 'Doug said so' names no ruling id registered"):
            if nd not in outg:
                FAILS.append(f"claim/C-claim: D2266 date check missed: {nd}:\n{outg}")
        for nd in ("gDateNew: ruled id h→: expiry date", "gDateFirst: ruled id h→: expiry date",
                   "gNoEv: ruled id h→: expired", "gDateNew: ruled id h→: date", "gNewRul: ruled id h→: ruling D9001 has no",
                   "q3Gone: ruled id h→: ruling D9002 has no", "names no ruling id registered in the land base's tools/rulings.tsv with witRuled ",
                   "gNewRul: ruled id h→: ruling field", "q3Gone: ruled id h→: ruling field", "gDateNew: ruled id h→: ruling field"):
            if nd in outg:
                FAILS.append(f"claim/C-claim: D2266 date check refused a legitimate entry ({nd}):\n{outg}")
        if "q3Shift: SUSPENDED at the land base, now PROVED, with the same ruling" not in outg:
            FAILS.append(f"claim/C-claim: the ruling guard let q3Shift leave SUSPENDED under the same ruling:\n{outg}")
        for n in ("gNewRul: ruled id", "gRename: ruled id", "gFnOk: ruled id", "q3Gone: SUSPENDED at the land base",
                  "cannot read the land base"):
            if n in outg:
                FAILS.append(f"claim/C-claim: the ruling guard refused a legitimate change ({n}):\n{outg}")
        print(f"{'PASS' if rcg != 0 else 'MISS'} claim: ruling guard")
        expect_fail("claim", d, "C-fixture", ["fixLeak: statement closure has CertiFFI.Programs.S.Fixtures.inPool "
                                              "from the fixture-like module CertiFFI.Programs.S.Fixtures.Pool",
                                              "fixLeak: statement closure has CertiFFI.Programs.S.Fixtures.poolHi",
                                              "fixDeep: statement closure has CertiFFI.Programs.S.Fixtures.poolLo"])
        write(d, "tools/imgbind-allow.tsv", "path\treason\tguard\nCertiFFI/Programs/S/Fixtures/Pool.lean\tplant\tnoclosure\n")
        subprocess.run(["git", "-C", d, "add", "-A"], capture_output=True)
        SEMANTIC.add("C-imgbind")
        expect_fail("claim", d, "C-imgbind", ["tools/imgbind-allow.tsv: CertiFFI/Programs/S/Fixtures/Pool.lean is "
                                              "guarded 'noclosure' but is in the closure of claim"])
        SEMANTIC.discard("C-imgbind")
        _rc, _out = gates(d, "C-fixture")
        _sec = _out.split("C-fixture:", 1)[-1].split("\nG-exec:", 1)[0]
        _ok = "fixProofOnly" not in _sec and "good:" not in _sec
        print(f"{'PASS' if _ok else 'MISS'} claim: C-fixture skips a fixture constant used only in a proof")
        if not _ok:
            FAILS.append(f"claim/C-fixture: flagged a proof-only use or a clean claim:\n{_sec[:1500]}")
        expect_fail("claim", d, "C-claim", ["extraHyp: hypothesis h : 1 = 2", "noRow: hypothesis mt", "wrongShape: statement head NotShape",
                                            "smuggle: hypothesis u", "inst: hypothesis", "opaq: closure has opaque hidden",
                                            "unregistered: concludes statement Shape but is not registered",
                                            "stmtDirect: concludes statement CardStmt but is not registered",
                                            "stmtUnfold: concludes card statement",
                                            "stmtAlias: concludes card statement",
                                            "stmtAlias2: concludes card statement",
                                            "card_v1Plant: a card_v1* theorem in neither",
                                            "ghostStmt: listed in tools/card-statements.tsv but not a theorem",
                                            "stmtExists: concludes card statement card_v1Q (up to unfolding)",
                                            "propArg: statement argument 1 = 2 → False is a proposition",
                                            "modelBad: hypothesis m : ModelBad",
                                            "premMissing: premise Trust is used but not listed",
                                            "premExtra: claims.tsv lists premise M-TEST, which no hypothesis uses",
                                            "premise M-PROVED: constant Proved is proved by provedIt",
                                            "premise D-PPROVED: constant PProved is proved by pprovedIt",
                                            "stubBad: hypothesis",
                                            "stubThm: OPEN row is not a Prop definition",
                                            "stubDrift: hypothesis",
                                            "stubBad: OPEN, but stubDrift proves it",
                                            "stubFlipBad: flip check: its statement is not definitionally equal to the stub stubDone",
                                            "stubType: hypothesis α : Type is a type parameter",
                                            "stubNoRow: OPEN row names premise M-NONE",
                                            "stubProved: OPEN, but stubUnreg proves it",
                                            "stubUnreg: concludes statement stubProved but is not registered",
                                            "citesStub: cites the OPEN claim stub stubOk",
                                            "extraHyp: no non-vacuity witness",
                                            "witWrong: witness wGood does not state the generated type",
                                            "witExtra: witness wRtExtra does not state the generated type",
                                            "witAx: witness wRtSorry uses axiom witAxiom",
                                            "witDefW: witness Inv0 is not a theorem",
                                            "witVac: witness wVac does not state the generated type",
                                            "witRoot: root clause h may not be exempted",
                                            "witStale: unexercised id nope is not a guarded clause",
                                            "vacWitOnly: claim-level vacuity lemma lWitOnly for h→ does not state the generated type",
                                            "vacExtraHyp: claim-level vacuity lemma lExtraHyp for h→ does not state the generated type",
                                            "INFO WARN by-ruling witness exemption (debt): vacRuled: h→ (D9000 test; until 2099-12-31)",
                                            "vacSorry: claim-level vacuity lemma lSorry uses axiom witAxiom",
                                            "vacSat: unexercised id h→ is neither ruled by id (gates.py WITNESS_EXEMPT_IDS) nor proved vacuous at claim level",
                                            "vacMixed: claim-level vacuity lemma lMixed for h→ does not state the generated type",
                                            "vacWrongClause: claim-level vacuity lemma lWrongClause for g→ does not state the generated type",
                                            "vacHypsFalse: witness wVacHyps does not state the generated type",
                                            "INFO vacClaimOk: witness wVacK0: 1 guarded clauses exercised; unexercised: [h→@lClaimOk] (with descendants: [h→]); by ruling: []; vacuous at claim level (D2157): [h→ (lClaimOk)]",
                                            "INFO vacLiteral: witness wVacN0: 1 guarded clauses exercised; unexercised: [h→@lLiteral] (with descendants: [h→]); by ruling: []; vacuous at claim level (D2157): [h→ (lLiteral)]",
                                            "witExemptBad: unexercised clause h→ has no exemptable guard",
                                            "INFO WARN by-ruling witness exemption (debt): witRuled: h→ (D9000 test; until 2099-12-31)",
                                            f"witRuledChg: ruled id h→: clause hash ",
                                            f"the ruling is for {H_RULED} (Doug D2171: the clause changed since the ruling",
                                            "witRuledNoHash: WITNESS_EXEMPT_IDS entry ('h→', 'D9000 test', '2099-12-31') is not (id, ruling, until, clause hash[, previous hash@facts namespace]) (Doug D2171)",
                                            f"q3RiBad: ruled id h→: re-issue evidence fails: with CertiFFI.Programs.Q3.Facts.* unfolded the clause hashes to ",
                                            f"not the previous {H_RI} (more than a renaming to facts names",
                                            "q3RiNs: WITNESS_EXEMPT_IDS entry ('h→', 'D9000 test', '2099-12-31', ",
                                            f"q3Lit: ruled id h→: clause hash ",
                                            f"the ruling is for {H_LIT} (Doug D2171",
                                            "q3Gone: ruled id h→ is not a clause of the claim (burn-5 M1",
                                            f"the ruling is for {H_DEF} (Doug D2171",
                                            "q3DefBody: ruled id h→: clause hash ",
                                            "q3Shift: ruled id h.2→ is not a clause of the claim (burn-5 M1",
                                            "witRuledRoot: root clause h may not be exempted (W1)",
                                            "witDup: duplicate clause id",
                                            "witDep: witness wDep does not state the generated type",
                                            "WITNESS_EXEMPT_IDS names witGhost, which is not a claims.tsv row",
                                            "witRuledNotUnex: WITNESS_EXEMPT_IDS id h→ is not in its unexercised column",
                                            "witRuledChg: tools/claims.tsv note must carry 'NOT CITABLE after 2099-12-31 (D2301)' exactly once",
                                            "witRuledNotUnex: tools/claims.tsv note must carry 'NOT CITABLE after 2099-12-31 (D2301)' exactly once",
                                            "premMissing: tools/claims.tsv note says ['NOT CITABLE after 2099-01-01 (D2301)'] but the claim has no dated exemption",
                                            "witUnsatSub: unexercised clause h→.2 has no exemptable guard",
                                            "witUnsatSubW: witness wUnsatW does not state the generated type",
                                            "INFO witRuled: witness wRuled: 1 guarded clauses exercised; unexercised: [h→] (with descendants: [h→]); by ruling: [h→ (D9000 test, until 2099-12-31)]",
                                            "INFO witOr: witness wOr: 1 guarded clauses exercised; unexercised: [] (with descendants: []); by ruling: []; vacuous at claim level (D2157): []; not walked (∨/↔, C1 constraint, def not unfolded, depth; nothing below): [h→]"])
        rc, out = gates(d, "C-claim")
        if "INFO OPEN claim stubOk" not in out:
            FAILS.append(f"claim/C-claim: the OPEN row stubOk is not listed (INFO):\n{out}")
        if "  stubOk:" in out or "  stubOkProof:" in out or "  stubFlipOk:" in out:
            FAILS.append(f"claim/C-claim: the good OPEN stub or its registered proof was refused:\n{out}")
        if not any(l.strip().startswith("INFO witNegNeg:") and "h (C1 constraint)" in l for l in out.splitlines()):
            FAILS.append(f"claim/C-claim: the C1 constraint of witNegNeg is not listed in its label (review-ct MED-1):\n{out}")
        # boss 08:45Z: a SUSPENDED claim's moved ruled hash is debt (INFO), and citing it is BAD
        if "  q3Susp: ruled id" in out or "BAD q3Susp: ruled id" in out or \
                "INFO WARN SUSPENDED (NOT CITABLE; Doug re-rules) q3Susp: ruled id h→: clause hash " not in out or \
                "INFO WARN SUSPENDED claim q3Susp: NOT CITABLE" not in out:
            FAILS.append(f"claim/C-claim: the SUSPENDED claim q3Susp is not reported as debt only:\n{out}")
        # Doug D2301: an expired exemption makes its claim NOT CITABLE (citers FAIL; its stale ruled
        # hash is debt), and nothing else about it fails
        if "INFO WARN EXPIRED claim q3Exp: NOT CITABLE (Doug D2301): its exemption(s) h→ (until 2020-01-01)" not in out or \
                "expCiter: cites the SUSPENDED claim q3Exp" not in out or \
                "INFO WARN SUSPENDED (NOT CITABLE; Doug re-rules) q3Exp: ruled id h→: clause hash " not in out or \
                any((l.startswith("  q3Exp:") or l.startswith("  BAD q3Exp")) and "INFO" not in l
                    and "is not a named premise" not in l for l in out.splitlines()):   # the plants' h on purpose
            FAILS.append(f"claim/C-claim: the expired claim q3Exp is not NOT CITABLE with debt only (D2301):\n{out}")
        if "suspCiter: cites the SUSPENDED claim q3Susp" not in out:
            FAILS.append(f"claim/C-claim: a theorem citing the SUSPENDED claim q3Susp was not refused:\n{out}")
        for bad_hash in ("q3LitBase", "q3ShiftBase", "q3Alpha", "q3Order", "witRuled", "vacRuled", "q3RiBase", "q3Ri"):   # burn-5: as issued
            if f"BAD {bad_hash}: ruled id" in out or f"  {bad_hash}: ruled id" in out:
                FAILS.append(f"claim/C-claim: {bad_hash}'s ruling hash does not match its unchanged clause:\n{out}")
        for ok_name in ("witExer", "witNeg", "witOr", "witRuled", "witNegNeg", "vacClaimOk", "vacLiteral", "vacRuled", "q3LitBase", "q3Alpha", "q3Order", "q3RiBase", "q3Ri"):   # D2084 v2: exercised / C1 / exempted / C2
            # its witness lines only: the plants carry an unlisted hypothesis h on purpose (premise check)
            if any(l.startswith(f"  {ok_name}:") and "INFO" not in l and "is not a named premise" not in l
                   for l in out.splitlines()):
                FAILS.append(f"claim/C-claim: the D2084 v2 witness of {ok_name} was refused:\n{out}")
        if "  witUnfold:" in out:   # D2084: definitional equality, not syntax (RtOk := True)
            FAILS.append(f"claim/C-claim: a witness equal to the generated type up to unfolding was refused:\n{out}")
        if "BAD good" in out or "  good:" in out or "  modelOk:" in out or "  rtOk:" in out:
            FAILS.append(f"claim/C-claim: the good claim (or the runtime-premise claim rtOk) was refused:\n{out}")
        for ln in out.splitlines():   # burn-3 MED-2: show which cover checks ran out of budget
            if "heartbeat budget" in ln:
                print("INFO claim: cover timeout:", ln.strip()[:200])
        for ok_name in ("invLemma", "otherExists", "otherEq", "otherLe", "card_v1Z", "card_v1Q", "notExact"):
            if f"BAD {ok_name}:" in out or f"  {ok_name}:" in out:
                FAILS.append(f"claim/C-claim reverse cover (Doug 16:52Z narrowing) flagged {ok_name}:\n{out}")
        if "premise M-TEST:" in out or "premise R-RT:" in out:
            FAILS.append(f"claim/C-claim: a premise without an exact proof was reported proved:\n{out}")
        # boss D-OVERNIGHT Q3 C2, state 2: issue each package plant's ruling with the hash state 1
        # computed, then re-pin the planted package: q3PkgDef's reached definition changes (FAIL);
        # q3PkgUnreached's module changes but not its reached constant (OK); q3PkgRepinSame's module is
        # rewritten with the same meaning (comment, an added declaration) (OK)
        issued = {}
        for nm in ("q3PkgDef", "q3PkgUnreached", "q3PkgRepinSame"):
            m = re.search(rf"  {nm}: ruled id h→: clause hash ([0-9a-f]{{16}}), the ruling is for 0{{16}}", out)
            if m:
                issued[nm] = m[1]
            else:
                FAILS.append(f"claim/C-claim: state 1 printed no clause hash for {nm}:\n{out}")
        if len(issued) == 3:
            with open(gp, encoding="utf-8") as f:
                g2 = f.read()
            for nm, hx in issued.items():
                a = f'"{nm}": (("h→", "D9000 test", "2099-12-31", "0000000000000000"),)'
                assert g2.count(a) == 1, nm
                g2 = g2.replace(a, f'"{nm}": (("h→", "D9003 test issue", "2099-12-31", "{hx}"),)')
            with open(gp, "w", encoding="utf-8") as f:
                f.write(g2)
            write(d, "Q3Pkg/Defs.lean", MOD + "def Q3Pkg.bound : Nat := 8\ndef Q3Pkg.stable : Nat := 3\ndef Q3Pkg.other : Nat := 2\n")
            write(d, "Q3Pkg/Same.lean", MOD + "/-! re-pinned: same meaning -/\ndef Q3Pkg.extra : Nat := 9\n\ndef Q3Pkg.same : Nat := 5\n")
            append(d, "CertiFFI/Programs/S/Program/Proofs/Claims.lean", "-- a source change since the land base\n")
            if build(d):
                expect_fail("claim-guard2", d, "C-claim", ["gFnOk: ruled id h→: re-issue '@function' but the CertiFFI sources"])
                # --base is honoured (the hook passes its old tip): move this copy's master to a decoy
                # commit whose table equals the current one; against --base <the land base> gNoEv stays BAD
                b0 = gg("rev-parse", "HEAD").stdout.strip()
                for args in (("add", "-A"), ("commit", "-q", "-m", "decoy master")):
                    r = gg(*args)
                    if r.returncode != 0:
                        sys.exit(f"test-gates: claim: git {args[0]} failed: {r.stderr[:300]}")
                expect_fail("claim-base", d, "C-claim", [f"gNoEv: ruled id h→: hash {H1} at the land base is now {H2}"],
                            "--base", b0)
                expect_fail("claim-q3pkg", d, "C-claim", [f"q3PkgDef: ruled id h→: clause hash ", f"the ruling is for {issued['q3PkgDef']}"])
                rc2, out2 = gates(d, "C-claim")
                for nm in ("q3PkgUnreached", "q3PkgRepinSame"):
                    if f"  {nm}: ruled id" in out2:
                        FAILS.append(f"claim/C-claim: {nm}'s ruling no longer matches after a same-meaning re-pin:\n{out2}")

# review-ct 02:47Z: CertiFFI/Programs/Signer/Function/Card/WitnessType.lean is the gate generator, regenerated (no drift)
_wt = os.path.join(ROOT, "CertiFFI", "Generic", "Card", "WitnessType.lean")
if os.path.exists(_wt):
    with tempfile.TemporaryDirectory() as _td:
        _out = os.path.join(_td, "WitnessType.lean")
        _r = subprocess.run([sys.executable, "-I", os.path.join(ROOT, "tools", "mkwitnesstype.py"),
                             os.path.join(ROOT, "tools", "semantic.lean.in"), _out], capture_output=True, text=True)
        with open(_wt, encoding="utf-8") as f:
            if _r.returncode != 0 or not os.path.exists(_out) or open(_out, encoding="utf-8").read() != f.read():
                FAILS.append("witnesstype: CertiFFI/Programs/Signer/Function/Card/WitnessType.lean differs from tools/mkwitnesstype.py output (regenerate it)")

# 4. C-time, G-lock, C-srcpin, C-flow (no build)
# the land hook lets a no-move transaction through (git pack-refs/gc) and still refuses a move
# (sve-c 19:56Z: the hook refused gc's pack-refs). A scratch repo under this run's BASE only.
if scenario("claim-rows"):
    d = copy("claim-rows")
    S, NS = "CertiFFI/Programs/Signer/", "CertiFFI.Programs.Signer.Runtime.EntryCard."
    T = "CertiFFI.Programs.Signer.Function.Card.CTKernel."
    A_, C_, P_ = "(r : LaunchRecord) (k : LinuxK) (s : State) (e : LArgs)", "ComparatorContract r k s e", "comparatorResult r k s e"
    src = open(os.path.join(d, S + "Function/Card/EntryResult.lean"), encoding="utf-8").read()
    opens = "\n".join(l for l in src.splitlines() if l.startswith(("open ", "set_option ")))
    write(d, S + "Function/CcFixtures.lean", MOD + "namespace CertiFFI.Programs.Signer\ndef ccPool : Nat := 32\nend CertiFFI.Programs.Signer\nend\n")
    write(d, S + "Function/Card/CcPlantClaims.lean", "module\npublic import CertiFFI.Programs.Signer.Function.Card.EntryResultExercise\n"
          "public import CertiFFI.Programs.Signer.Function.CcFixtures\n\n@[expose] public noncomputable section\n"
          "namespace CertiFFI.Programs.Signer.Runtime.EntryCard\n" + opens + f"""
theorem ccUnreg {A_} : {C_} := {P_}
theorem ccUnfolded {A_} : (XL r e k s ∧ OnCore s) → InitialAccess r k s → ComparatorResult r k s e := {P_}
theorem ccExtra {A_} (h : 1 = 2) : {C_} := {P_}
theorem ccNoWit {A_} : {C_} := {P_}
theorem ccWrongWit {A_} : {C_} := {P_}
theorem ccShape {A_} : {C_} := {P_}
theorem ccPrem {A_} : {C_} := {P_}
def ccFixStmt {A_} : Prop := {C_} ∧ CertiFFI.Programs.Signer.ccPool = 32
theorem ccFix {A_} : ccFixStmt r k s e := ⟨{P_}, rfl⟩
opaque ccHidden : Nat
def ccOpqStmt {A_} : Prop := {C_} ∧ ccHidden = ccHidden
theorem ccOpq {A_} : ccOpqStmt r k s e := ⟨{P_}, rfl⟩
theorem card_v1Cc : 1 = 1 := rfl
theorem ccHarmless (n : Nat) : n + 0 = n := rfl
end CertiFFI.Programs.Signer.Runtime.EntryCard
end
""")
    if build(d):
        relock_test(d)
        expect_fail("claim-rows", d, "C-claim", [
            NS + "ccUnreg: concludes statement " + NS + "ComparatorContract but is not registered",
            NS + "ccUnfolded: concludes card statement " + NS + "comparatorResult (up to unfolding) but is not registered",
            NS + "ccExtra: concludes statement " + NS + "ComparatorContract but is not registered",
            NS + "card_v1Cc: a card_v1* theorem in neither"])
        rc, out = gates(d, "C-claim")
        # the theorems of the tree and the harmless one are not named in a finding
        named = [n for n in ("ccHarmless", "comparatorResult:", "ct0Contract:", "ctSignPageAddressFactsProved:")
                 if any(n in l for l in out.splitlines() if "INFO" not in l)]
        print(f"{'PASS' if not named else 'MISS'} claim-rows: the claims of the tree and a harmless theorem are left alone")
        if named: FAILS.append(f"claim-rows: refused {named}:\n{out}")
        W, SH = NS + "comparatorEntryExercise", NS + "ComparatorContract"
        CL = "CertiFFI/Programs/Signer/Evidence/claims.tsv"
        cgood = open(os.path.join(d, CL), encoding="utf-8").read()
        row = lambda n, sh, pr, w: f"{NS}{n}\t{sh}\tsigner-v2\t{pr}\tplanted\tPROVED\t{w}\t-\t{'-' if w == '-' else 'joint'}\n"
        write(d, CL, cgood + row("ccExtra", SH, "-", W) + row("ccNoWit", SH, "-", "-")
              + row("ccWrongWit", SH, "-", T + "ctSignPageAddressFactsProvedExercise") + row("ccShape", NS + "CT0.CT0Contract", "-", W)
              + row("ccPrem", SH, "Trust", W) + row("ccFix", NS + "ccFixStmt", "-", W) + row("ccOpq", NS + "ccOpqStmt", "-", W))
        relock_test(d)
        expect_fail("claim-rows", d, "C-claim", [
            NS + "ccExtra: hypothesis h : 1 = 2 is not a named premise",
            NS + "ccNoWit: no non-vacuity witness",
            NS + "ccWrongWit: witness " + T + "ctSignPageAddressFactsProvedExercise does not state the generated type",
            NS + "ccShape: statement head " + SH + ", registry says " + NS + "CT0.CT0Contract",
            NS + "ccPrem: claims.tsv lists premise Trust, which no hypothesis uses",
            NS + "ccOpq: closure has opaque " + NS + "ccHidden",
            "claim/ladder mismatch"])
        expect_fail("claim-rows", d, "C-fixture", [NS + "ccFix: statement closure has CertiFFI.Programs.Signer.ccPool from the fixture-like module"])
        # the row of a theorem that does not exist stops the whole Lean pass, so it has a state of its own
        write(d, CL, cgood + row("ccGhostClaim", SH, "-", W))
        relock_test(d)
        expect_fail("claim-rows", d, "C-claim", [f"C-claim check of {NS}ccGhostClaim did not complete"])


if scenario("hooknoop"):
    d = os.path.join(BASE, "hooknoop-repo")
    own_rmtree(d)
    os.makedirs(os.path.join(d, ".hooks"))
    g = lambda *a, **k: subprocess.run(["git", "-C", d, *a], capture_output=True, text=True, **k)
    g("init", "-q", "-b", "master")
    shutil.copy(os.path.join(ROOT, "tools", "reference-transaction.sh"), os.path.join(d, ".hooks", "reference-transaction"))
    os.chmod(os.path.join(d, ".hooks", "reference-transaction"), 0o755)
    env = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@x", GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@x")
    g("commit", "-q", "--allow-empty", "-m", "a", env=env)
    a = g("rev-parse", "HEAD").stdout.strip()
    g("commit", "-q", "--allow-empty", "-m", "b", env=env)
    b = g("rev-parse", "HEAD").stdout.strip()
    g("update-ref", "refs/heads/master", a, b)            # before the hook is active
    g("config", "core.hooksPath", os.path.join(d, ".hooks"))
    r = g("pack-refs", "--all")
    ok1 = r.returncode == 0 and g("rev-parse", "refs/heads/master").stdout.strip() == a
    print(f"{'PASS' if ok1 else 'MISS'} hooknoop: pack-refs admitted")
    if not ok1:
        FAILS.append(f"hooknoop: pack-refs refused or master moved:\n{r.stderr}")
    r = g("update-ref", "-d", "refs/heads/master", a)    # master is packed now: a real deletion
    ok3 = r.returncode != 0 and g("rev-parse", "refs/heads/master").stdout.strip() == a
    print(f"{'PASS' if ok3 else 'MISS'} hooknoop: deleting a packed master refused")
    if not ok3:
        FAILS.append(f"hooknoop: deletion of packed master not refused:\n{r.stderr}")
    r = g("update-ref", "refs/heads/master", b, a)
    ok2 = r.returncode != 0 and g("rev-parse", "refs/heads/master").stdout.strip() == a
    print(f"{'PASS' if ok2 else 'MISS'} hooknoop: a move without a clean registered worktree refused")
    if not ok2:
        FAILS.append(f"hooknoop: move of master not refused:\n{r.stderr}")

if scenario("misc"):
    d = copy("misc", lib="link")
    # D2493. Exercise the generator from the semantic gate against the built
    # proofs. Losing the joint parent exercises must fail on both signer heads.
    sem = "tools/semantic.lean.in"
    original = open(os.path.join(d, sem), encoding="utf-8").read()
    fold = "parents.foldr mkAnd (mkConst ``True)"
    for plant in (False, True):
        if plant:
            write(d, sem, original.replace(fold, "mkConst ``True"))
        r = subprocess.run(["bash", "CertiFFI/Programs/Signer/Checks/test-selected-ow.sh"], cwd=d, capture_output=True,
                           text=True, timeout=90)
        label = "selected Ow " + ("reject missing parent fold" if plant else "same-view controls")
        ok = (r.returncode != 0 and r.stdout.count("parent detached:") == 2) if plant else r.returncode == 0
        print(f"{'PASS' if ok else 'MISS'} misc: {label}")
        if not ok:
            FAILS.append(f"misc: {label}: {(r.stdout + r.stderr)[-900:]}")
    write(d, sem, original)
    # The rules on premises read the records in the flat projection that owner_records.py makes (tools/X.tsv). The
    # plants of this part go into such a projection; the tree itself comes back below, for G-lock.
    tree = d
    d = projection(tree)
    # D2461 P1 (boss D2473): read_claims reads premises.tsv's 8 columns and refuses a level outside
    # PREMISE_LEVELS or a 7-column row (the real registry first: it must read; then two plants)
    _mp = importlib.util.spec_from_file_location("misc_gates", os.path.join(d, "tools", "gates.py"))
    _mg = importlib.util.module_from_spec(_mp); _mp.loader.exec_module(_mg)
    _mg._views[d] = d
    _dep = _mg.deployment       # composite(tree) is projected_composite(its projection), and d is the projection
    _mg.deployment = lambda root: (lambda api: dict(api, composite=api["projected_composite"]))(_dep(root))
    _pp = os.path.join(d, "tools", "premises.tsv"); _pg = open(_pp, encoding="utf-8").read()
    _row = next(l for l in _pg.splitlines()[1:] if l.endswith("\tmodel"))
    for _name, _txt, _want in (("the real registry", _pg, None),
                               ("a level outside PREMISE_LEVELS", _pg.replace(_row, _row[:-len("model")] + "bundle", 1), "level 'bundle' not in"),
                               ("a 7-column row", _pg.replace(_row, _row[:-len("\tmodel")], 1), "bad row")):
        write(d, "tools/premises.tsv", _txt)
        try:
            _mg.read_claims(d); _got = None
        except ValueError as e:
            _got = str(e)
        ok = (_got is None) if _want is None else (_got is not None and _want in _got)
        print(f"{'PASS' if ok else 'MISS'} misc: read_claims on {_name}")
        if not ok:
            FAILS.append(f"misc: read_claims on {_name}: got {_got!r}")
    write(d, "tools/premises.tsv", _pg)
    # D2461 P7 (boss D2473): the program premise sets are read by gates.py (program_premises, read_claims),
    # run.py (required) and _common (premise_rows: trust_inputs, D-LAUNCHSTATE). Plants, each restored after.
    _sp = os.path.join(d, "tools", "program-premises", "sets.tsv"); _sg0 = open(_sp, encoding="utf-8").read()
    _xp = os.path.join(d, "tools", "programs", "signer-v2", "premises.tsv"); _xg = open(_xp, encoding="utf-8").read()
    _sha = _sg0.splitlines()[1].split("\t")[1]; _badpin = _sg0.replace(_sha, _sha[:-1] + ("1" if _sha[-1] == "0" else "0"), 1)
    _rp = importlib.util.spec_from_file_location("misc_run", os.path.join(d, "tools", "evidence", "check", "run.py"))
    _rm = importlib.util.module_from_spec(_rp); _rp.loader.exec_module(_rm)
    def _p7(name, files, call, want):
        for f, t in files: write(d, f, t)
        relock_projection(d)
        try:
            got = call()
        except ValueError as e:
            got = "ValueError: " + str(e)
        for f, t in ((os.path.relpath(_pp, d), _pg), (os.path.relpath(_sp, d), _sg0), (os.path.relpath(_xp, d), _xg)): write(d, f, t)
        relock_projection(d)
        ok = want(got)
        print(f"{'PASS' if ok else 'MISS'} misc: P7 {name}")
        if not ok:
            FAILS.append(f"misc: P7 {name}: got {got!r}")
    _sx = lambda f: os.path.relpath(f, d)
    # the expected count is the sets' own non-empty rows (P4 grows the signer-v2 set; a fixed number went stale)
    _nset = sum(len([l for l in open(os.path.join(d, "tools", "programs", s.split("\t")[0], "premises.tsv"), encoding="utf-8").read().splitlines()[1:] if l.strip()]) for s in open(_sp, encoding="utf-8").read().splitlines()[1:] if s.strip())
    _p7(f"the real sets load (every set row, {_nset})", [], lambda: len(_mg.program_premises(d)), lambda g: g == _nset and _nset > 0)
    _p7("a set sha that is not the programs.tsv pin", [(_sx(_sp), _badpin)],
        lambda: _mg.program_premises(d), lambda g: "is not its tools/programs.tsv pin" in str(g))
    _p7("a non-program level in a set", [(_sx(_xp), _xg.replace("\tprogram\t", "\tos-deployment\t", 1))],
        lambda: _mg.program_premises(d), lambda g: "in a program set (must be 'program')" in str(g))
    _dl = next(l for l in _xg.splitlines() if l.startswith("D-RSEQ\t"))
    _dc = _dl.split("\t"); _dc[2] = "Forged.const"
    # D2461 P8: no id overlaps any more (retired or split), so each agreement plant first puts the D-RSEQ row back
    # into premises.tsv (the set row's 8 columns) and then forges the set row: the check must see the disagreement
    _ov = (_pg if _pg.endswith("\n") else _pg + "\n") + "\t".join(_dl.split("\t")[:8]) + "\n"
    _p7("a set row whose constant differs from premises.tsv's", [(_sx(_pp), _ov), (_sx(_xp), _xg.replace(_dl, "\t".join(_dc)))],
        lambda: _mg.read_claims(d), lambda g: "duplicate premise id" in str(g))
    # the P8 shape: rows retired from premises.tsv still resolve through the set; an id in neither does not
    _nop8 = "".join(l + "\n" for l in _pg.splitlines() if not l.startswith(("D-RSEQ\t", "D-LAUNCHSTATE\t")))
    _p7("P8 shape: required ids resolve through the set", [(_sx(_pp), _nop8)], lambda: _rm.required(d), lambda g: g == [])
    _p7("D2501: an overlapping row that agrees is refused", [(_sx(_pp), _ov)], lambda: len(_mg.read_claims(d)), lambda g: "duplicate premise id" in str(g))
    _p7("P8 shape: D-LAUNCHSTATE's check reads its row from the set", [(_sx(_pp), _nop8)],
        lambda: subprocess.run([sys.executable, "-I", os.path.join(d, "tools", "evidence", "check", "D-LAUNCHSTATE.py"), d],
                               capture_output=True, text=True).returncode, lambda g: g == 0)
    _dv = _dl.split("\t"); _dv[6] = "pending" if _dv[6] != "pending" else "checked"
    _p7("a set verdict that differs from premises.tsv's (reviewer-2 LOW-1)", [(_sx(_pp), _ov), (_sx(_xp), _xg.replace(_dl, "\t".join(_dv)))],
        lambda: _mg.read_claims(d), lambda g: "duplicate premise id" in str(g))
    _p7("run.py refuses an unpinned set standalone (reviewer-2 LOW-2)", [(_sx(_sp), _badpin)],
        lambda: _rm.required(d), lambda g: any("is not its tools/programs.tsv pin" in x for x in g))
    _p7("an id in neither premises.tsv nor a set is refused", [(_sx(_pp), _nop8), (_sx(_xp), _xg.replace(_dl + "\n", ""))],
        lambda: _rm.required(d), lambda g: any("D-RSEQ is not a premise row" in x for x in g))
    # D2461 P10 (Doug D2487): C-level's rules L1-L5, each planted on the real tree (restored after). The real tree's
    # own findings are the baseline: each plant must ADD its rule's line.
    _cp = os.path.join(d, "tools", "program-gates.tsv"); _cg = open(_cp, encoding="utf-8").read()
    def _col(text, rid, col, new):       # set column `col` of the row whose id is rid
        out = []
        for l in text.split("\n"):
            c = l.split("\t")
            if c[0] == rid: c[col] = new
            out.append("\t".join(c))
        return "\n".join(out)
    _ph = _pg.split("\n", 1)[0].split("\t"); _ch = _cg.split("\n", 1)[0].split("\t")
    _lv0 = set(_mg.c_level(d, []))
    def _lv(name, files, want):
        for f, t in files: write(d, f, t)
        relock_projection(d)
        try:
            got = [x for x in _mg.c_level(d, []) if x not in _lv0]
        except Exception as e:
            got = ["raised " + type(e).__name__ + ": " + str(e)]
        for f, t in ((_pp, _pg), (_xp, _xg), (_cp, _cg)): write(d, _sx(f), t)
        relock_projection(d)
        ok = any(want in x for x in got)
        print(f"{'PASS' if ok else 'MISS'} misc: C-level {name}")
        if not ok:
            FAILS.append(f"misc: C-level {name}: new lines {got!r}")
    _ok0 = any(x.startswith("INFO ") and "premises.tsv rows" in x for x in _lv0)
    print(f"{'PASS' if _ok0 else 'MISS'} misc: C-level reads the real tree")
    if not _ok0: FAILS.append(f"misc: C-level real tree: {sorted(_lv0)!r}")
    _okl = not any(x.startswith("L3 LAUNCHCFG") for x in _lv0)
    print(f"{'PASS' if _okl else 'MISS'} misc: C-level L3 lets a launcher entry cite a program row (LAUNCHCFG)")
    if not _okl: FAILS.append("misc: C-level L3 flags the launcher entry LAUNCHCFG")
    _lv("L1 a level outside the five", [(_sx(_pp), _col(_pg, "D-LEAKCONTRACT", _ph.index("level"), "os"))], "non-model deployment premise")
    _lv("L1 a program half of a model row", [(_sx(_xp), _xg.replace("osw:hosts/gb10/premises.tsv#D-VDSO", "osw:hosts/gb10/premises.tsv#D-LEAKCONTRACT"))],
        "L1 D-VDSO-SIGNER: a program half of D-LEAKCONTRACT")
    # No deployment row names program facts today, and their table lies in the OSWitness package: the row is planted
    # where C-level reads it. With its program half it is fine, without the half it is not.
    _pt = _mg.premise_table
    _mg.premise_table = lambda root: [r[:3] + [r[3] + " @facts:Signer.x"] + r[4:] if r[0] == "D-LINUXMAP" else r for r in _pt(root)]
    _l2 = [x for x in _mg.c_level(d, []) if x.startswith("L2 ")]
    print(f"{'MISS' if _l2 else 'PASS'} misc: C-level L2 lets a deployment row with a program half name @facts:Signer.")
    if _l2: FAILS.append(f"misc: C-level L2 with its half: {_l2!r}")
    _lv("L2 a deployment row naming @facts:Signer. without a half", [(_sx(_xp), _xg.replace("osw:hosts/gb10/premises.tsv#D-LINUXMAP", "tools/premises.tsv-D-LINUXMAP"))],
        "L2 D-LINUXMAP:")
    _mg.premise_table = _pt
    _lv("L3 a policy in a consumer", [(_sx(_cp), _col(_cg, "MEMLOCK", _ch.index("kind"), "policy"))],
        "only program gates allowed")
    _lv("L3 a program gate citing host", [(_sx(_cp), _col(_cg, "MEMLOCK", _ch.index("row"), "D-VHE"))],
        "L3 MEMLOCK: a program-gate entry must cite a program set row")
    _lv("L3 a program gate citing nothing", [(_sx(_cp), _col(_cg, "MEMLOCK", _ch.index("row"), "-"))],
        "L3 MEMLOCK: a program-gate entry must cite a program set row")
    _pgk = _cg
    for _cid in [x.split(":")[0][3:] for x in _lv0 if x.startswith("L3 ")]:
        _pgk = _col(_pgk, _cid, _ch.index("kind"), "program-gate")
    write(d, _sx(_cp), _pgk)
    _l3 = [x for x in _mg.c_level(d, []) if x.startswith("L3 ")]
    write(d, _sx(_cp), _cg)
    _npg = sum(1 for l in _pgk.split("\n")[1:] if l.strip() and l.split("\t")[_ch.index("kind")] == "program-gate") if _pgk else 0
    _okpg = not _l3 and _npg > 0     # not vacuous: at least one program-gate entry (real or re-kinded) is checked
    print(f"{'PASS' if _okpg else 'MISS'} misc: C-level L3 accepts program-gate entries citing set rows ({_npg})")
    if not _okpg: FAILS.append(f"misc: C-level program-gate: L3 lines {_l3!r}, {_npg} program-gate entries")
    _dc = next(l for l in _xg.splitlines() if l.startswith("D-RSEQ\t"))
    _lv("L4 a deployment row's id in a program set", [(_sx(_xp), _xg.rstrip("\n") + "\n" + "D-NOPERF" + _dc[len("D-RSEQ"):] + "\n")],
        "duplicate premise id D-NOPERF")
    _mst = _pg.split("\n")[[l.split("\t")[0] for l in _pg.split("\n")].index("D-LEAKCONTRACT")].split("\t")[_ph.index("statement")]
    _lv("L6 a model row naming @facts:Signer. (reviewer-2 MED-1)", [(_sx(_pp), _col(_pg, "D-LEAKCONTRACT", _ph.index("statement"), _mst + " @facts:Signer.x"))],
        "L6 D-LEAKCONTRACT: model row names program facts")
    _lv("L6 a model row's id in a program set", [(_sx(_xp), _xg.rstrip("\n") + "\n" + "D-LEAKCONTRACT" + _dc[len("D-RSEQ"):] + "\n")],
        "duplicate premise id D-LEAKCONTRACT")
    # At a land the library's own check for double ids refuses both plants before the rules L4 and L6 are asked. Here the
    # library's answer is held fixed, so that the two rules are tested, too.
    _dq = _mg.deployment; _good = _dq(d)["composite"](d)
    _mg.deployment = lambda root: dict(_dq(root), composite=lambda _: _good)
    for _pid, _rule in (("D-NOPERF", "L4 programs/signer-v2/premises.tsv: D-NOPERF is a"), ("D-LEAKCONTRACT", "L6 D-LEAKCONTRACT: model row's id is in the")):
        _lv(f"{_rule[:2]} itself, library held fixed", [(_sx(_xp), _xg.rstrip("\n") + "\n" + _pid + _dc[len("D-RSEQ"):] + "\n")], _rule)
    _mg.deployment = _dq
    # L5 checks the OSWitness host inventory and runs there.
    # D2461 P9 (runtime-arch): a SECOND program through the same pipeline (splice gen.py -> ct-m3 P7 loader), as a
    # dry run in this scratch tree, restored after. Fixture family 'fixture', pinned sha FXSHA, its own facts file,
    # two templates with stems distinct from the signer's, external ties. Plants: it generates and both sets load
    # with the signer set byte-unchanged; a fixture stem reusing a signer id is refused (ids are global, P7); a
    # fixture template citing the signer's facts is refused by gen.py (cross-program reference).
    import contextlib, io
    from pathlib import Path
    _gp = importlib.util.spec_from_file_location("misc_gen", os.path.join(d, "tools", "program-premises", "gen.py"))
    _gm = importlib.util.module_from_spec(_gp); _gp.loader.exec_module(_gm)
    FXSHA = "f1" * 32
    _pin = os.path.join(d, "tools", "programs.tsv"); _pin0 = open(_pin, encoding="utf-8").read()
    _tp = os.path.join(d, "tools", "program-premises", "templates.tsv"); _tp0 = open(_tp, encoding="utf-8").read()
    _ep = os.path.join(d, "tools", "program-premises", "edges.tsv"); _ep0 = open(_ep, encoding="utf-8").read()
    _fx = os.path.join(d, "tools", "facts", "fixture.tsv"); _fxd = os.path.join(d, "tools", "programs", "fixture-p")
    def _p9(name, stems, want, text="The fixture program does X before its seal."):
        nl = lambda t: t if t.endswith("\n") else t + "\n"
        write(d, _sx(_pin), nl(_pin0) + f"fixture-p\t{FXSHA}\tfx_\n")
        write(d, _sx(_sp), nl(_sg0) + f"fixture-p\t{FXSHA}\tfixture\tfixture\n")
        write(d, _sx(_fx), f"name\tvalue\tkind\tderivation\nsha\t{FXSHA}\tSHA\t\n")
        _req = {l.strip() for l in open(os.path.join(d, "tools", "evidence", "check", "required.txt"), encoding="utf-8")}
        # a reused stem gets its registered check, so gen.py accepts it and the P7 loader must be what refuses it
        write(d, _sx(_tp), nl(_tp0) + "".join(f"fixture\t{st}\tdeployment-premise\t-\t{text}\truntime-arch (P9 fixture)\t"
                                             f"P9 dry run, no evidence\tpending\t{st + '.py' if st in _req else 'OPEN'}\n" for st in stems))
        write(d, _sx(_ep), nl(_ep0) + "".join(f"fixture\t{st}\tNONE\texternal\tfixture/README\tP9 dry-run tie\n" for st in stems))
        _sig0 = open(_xp, "rb").read()
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                _gm.run(Path(d) / "tools", False)
            sets_ = _mg.program_premises(d)
            got = (sorted({v[0] for v in sets_.values()}), sorted(k for k, v in sets_.items() if v[0] == "fixture-p"),
                   open(_xp, "rb").read() == _sig0)
        except ValueError as e:
            got = "ValueError: " + str(e)
        finally:   # reviewer-2 LOW: restore on any exception, so a later plant never sees fixture rows
            for f, t in ((_pin, _pin0), (_sp, _sg0), (_tp, _tp0), (_ep, _ep0)): write(d, _sx(f), t)
            if os.path.exists(_fx): os.remove(_fx)
            shutil.rmtree(_fxd, ignore_errors=True)
        relock_projection(d)
        ok = want(got)
        print(f"{'PASS' if ok else 'MISS'} misc: P9 {name}")
        if not ok:
            FAILS.append(f"misc: P9 {name}: got {got!r}")
    _p9("a second program generates; both sets load; the signer set is unchanged", ["D-FXSEAL", "D-FXRES"],
        lambda g: g == (["fixture-p", "signer-v2"], ["D-FXRES", "D-FXSEAL"], True))
    _p9("a second program reusing a signer id is refused (ids are global)", ["D-FXSEAL", "D-SEALRES"],
        lambda g: "D-SEALRES is also in the" in str(g))
    _p9("a second program citing the signer's facts is refused by gen.py", ["D-FXSEAL"],
        lambda g: "cross-program reference" in str(g), text="The fixture reads @facts:Signer.sha8 before its seal.")
    d = tree
    write(d, "build.log", "✔ [1/3] Built CertiFFI.A (512ms)\n⚠ [2/3] Built CertiFFI.B (61.2s)\n"
          "✔ [3/3] Built CertiFFI.C (1m 5s)\n✔ [3/3] Built CertiFFI.D (weird)\n")
    log = os.path.join(d, "build.log")
    # Doug D2588: C-time reports times and never fails a land
    rc, out = gates(d, "C-time", "--build-log", log, "--build-wall", "250")
    good = rc == 0 and "C-time: OK" in out and "INFO 4 modules built, 250.0 s wall" in out \
        and "CertiFFI.C 65.0 s" in out and "CertiFFI.B 61.2 s" in out and "unparsed time, e.g. CertiFFI.D" in out
    print(f"{'PASS' if good else 'MISS'} misc: C-time reports slow modules without failing (D2588)")
    if not good: FAILS.append(f"misc/C-time: expected OK with report lines; got:\n{out}")
    expect_ok("misc", d, "C-time")
    prog = "CertiFFI/Programs/Signer/Evidence/programs.tsv"
    append(d, prog, "x\t" + "0" * 64 + "\tzz_\n")
    write(d, "CertiFFI/Programs/Signer/Function/Card/Defs/X.lean", "-- x\n")
    append(d, "tools/lock.tsv", "frozen\tCertiFFI/Programs/Signer/Function/Card/\t-\n")
    expect_fail("misc", d, "G-lock", [f"{prog}: hash differs", "Card/Defs/X.lean: under frozen"])
    write(d, "CertiFFI/Programs/S/Spec/source-pin.py", "import sys\nprint('source-pin: FAIL test')\nsys.exit(1)\n")
    expect_fail("misc", d, "C-srcpin", ["source-pin: FAIL test"])
    write(d, "CertiFFI/Programs/S/Spec/flow-check.py", "import sys\nprint('flow-check: FAIL test')\nsys.exit(1)\n")
    expect_fail("misc", d, "C-flow", ["flow-check: FAIL test"])

# C-evidence (R3, Doug D2336): static evidence checks, cached by input hash, failing closed
# evidence is split in two halves, each under the 5-min probe limit (boss D2436, rule 8). The halves are the old
# block cut once: evidence-a ends with its copy restored and checks that it equals a fresh copy, so evidence-b
# starting from a fresh copy runs exactly what the single block ran. Each half also pins its check count.
EV_N = {"evidence-a": 16, "evidence-b": 71}   # PASS/MISS lines per half; a dropped or added check changes it
_ev_seen = [0]
def _ev_count(line):
    if line.startswith(("PASS evidence:", "MISS evidence:")): _ev_seen[0] += 1
_builtin_print = print
def print(*a, **k):   # module-level: the helpers here (expect_fail, runev, ...) resolve print to this
    if a and isinstance(a[0], str): _ev_count(a[0])
    _builtin_print(*a, **k)
def ev_done(half):
    ok = _ev_seen[0] == EV_N[half]
    _builtin_print(f"{'PASS' if ok else 'MISS'} {half}: {_ev_seen[0]} evidence checks ran, pinned {EV_N[half]}")
    if not ok: FAILS.append(f"{half}: ran {_ev_seen[0]} evidence checks, EV_N pins {EV_N[half]}")

if scenario("evidence-a"):
    CACHE = os.path.join(BASE, "evcache")
    d = copy("evidence", lib=None)
    # sve-v 18:51Z: a copy inside the land tree has no diff of its own, so C-evidence runs in FULL there, whatever
    # the enclosing branch touches (the plants below rely on it)
    rc, out = gates(d, "C-evidence")
    okf = rc == 0 and "no git diff of its own" in out and "full run OK" in out
    print(f"{'PASS' if okf else 'MISS'} evidence: a nested copy runs C-evidence in full")
    if not okf:
        FAILS.append(f"evidence: expected a full run in a nested copy; got:\n{out}")
    f = flat(d)
    FACTS, RES = "tools/facts/signer.tsv", "tools/evidence/results/signer.tsv"
    good, rgood = (open(os.path.join(f, x), encoding="utf-8").read() for x in (FACTS, RES))
    badslot = re.sub(r"(?m)^(dataSlot\.value\t)0x[0-9a-f]+", r"\g<1>0x10", good)
    assert badslot != good
    # developer cache (run.py with PHASEC_EVIDENCE_CACHE): full run writes, unchanged tree reads a cached OK
    ev_run(f, "dev: first run is a full OK", True, ["full run OK"], cache=CACHE)
    ev_run(f, "dev: second run is a cached OK", True, ["cached OK"], cache=CACHE)
    # stale-cache plant: an input changes while the cache holds OK for the old key -> full run -> FAIL
    write(f, FACTS, badslot)
    ev_run(f, "dev: stale cache, changed facts -> full run FAIL", False, ["full run FAIL", "D-DATASLOT.py: exit 1"], cache=CACHE)
    ev_run(f, "changed facts -> D-DATASLOT names the slot", False, ["D-DATASLOT.py: exit 1", "RELATIVE reloc at the slot"], "--no-cache")
    write(f, FACTS, good)
    # the gate itself: facts that differ from the recorded ones are refused before any check runs
    FD = "CertiFFI/Programs/Signer/Inputs/facts/signer.tsv"
    write(d, FD, badslot)
    expect_fail("evidence", d, "C-evidence", ["generated facts mismatch facts/signer.tsv"])
    write(d, FD, good)
    # D2311 plants run their one check directly (a C-evidence full run each would cost ~40 s; C-evidence's own
    # wiring of a failing check is covered by the D-DATASLOT plants)
    def check1(name, needles, what):
        relock_projection(f)
        r = subprocess.run([sys.executable, "-I", os.path.join(f, "tools", "evidence", "check", name + ".py"), f], capture_output=True, text=True)
        o = r.stdout + r.stderr
        ok = r.returncode != 0 and all(n in o for n in needles)
        print(f"{'PASS' if ok else 'MISS'} evidence: {name}: {what}")
        if not ok: FAILS.append(f"evidence/{name} {what}: expected rc!=0 with {needles}; got rc {r.returncode}:\n{o}")
    # Doug D2396 (D2311 L4 option A): post-seal vDSO reach must be D-VDSO's named functions (the set is in _common.py);
    # a check that no longer names clock_gettime FAILs (the post-seal closure reaches it via the allocator's free path)
    CM = "tools/evidence/check/_common.py"
    csrc = open(os.path.join(f, CM), encoding="utf-8").read()
    assert csrc.count('NAMED = {"clock_gettime", ') == 1
    write(f, CM, csrc.replace('NAMED = {"clock_gettime", ', 'NAMED = {'))
    check1("D-VDSO", ["not all named by D-VDSO"], "a check not naming clock_gettime FAILs")
    write(f, CM, csrc)
    # a changed results table FAILs; a cached FAIL stays FAIL; a corrupt or foreign entry means a full run
    write(f, RES, rgood + "D-PLANT\tk\tv\n")
    ev_run(f, "a changed results table FAILs", False, ["results table differs: -1 +0", "- D-PLANT\tk\tv"], "--no-cache")
    ev_run(f, "dev: results plant -> full run FAIL", False, ["full run FAIL", "results table differs"], cache=CACHE)
    ev_run(f, "dev: cached FAIL stays FAIL", False, ["cached FAIL", "results table differs"], cache=CACHE)
    for x in os.listdir(CACHE):
        write(CACHE, x, "{not json")
    ev_run(f, "dev: corrupt entry -> full run", False, ["full run FAIL"], cache=CACHE)
    for x in os.listdir(CACHE):
        write(CACHE, x, '{"key": "x", "status": "OK", "violations": []}')
    ev_run(f, "dev: foreign-key entry -> full run", False, ["full run FAIL"], cache=CACHE)
    write(f, RES, rgood)
    # reviewer-2 MED-2 + condition A: the land path (gates.py) never reads a cache, even with PHASEC_EVIDENCE_CACHE
    # exported: a forged OK entry at the CORRECT key does not let a planted failing check pass
    DS = "tools/evidence/check/D-DATASLOT.py"
    dsrc = open(os.path.join(d, DS), encoding="utf-8").read()
    write(d, DS, "import sys\nprint('planted')\nsys.exit(1)\n")
    relock_test(d)
    p = flat(d)
    sys.path.insert(0, os.path.join(p, "tools", "evidence", "check"))
    import importlib; runmod = importlib.import_module("run")
    k = runmod.input_key(p)
    write(CACHE, k + ".json", '{"key": "%s", "status": "OK", "violations": []}' % k)
    r = subprocess.run([sys.executable, "-I", os.path.join(p, "tools", "evidence", "check", "run.py"), p],
                       cwd=p, capture_output=True, text=True, env=dict(os.environ, PHASEC_EVIDENCE_CACHE=CACHE))
    ok = r.returncode == 0 and "cached OK" in r.stdout
    print(f"{'PASS' if ok else 'MISS'} evidence: dev: a forged correct-key OK is what a cache would trust")
    if not ok: FAILS.append(f"evidence: forged entry not read:\n{r.stdout + r.stderr}")
    os.environ["PHASEC_EVIDENCE_CACHE"] = CACHE
    expect_fail("evidence", d, "C-evidence", ["full run FAIL", "D-DATASLOT.py: exit 1"])
    del os.environ["PHASEC_EVIDENCE_CACHE"]
    write(d, DS, dsrc)
    relock_test(d)
    # reviewer-2 LOW-2: the required set is pinned: a check deleted with its result rows FAILs, an unlisted check FAILs
    vp = os.path.join(f, "tools", "evidence", "check", "D-VDSO.py"); vsrc = open(vp, encoding="utf-8").read()
    os.remove(vp)
    write(f, RES, "".join(l for l in rgood.splitlines(True) if not l.startswith("D-VDSO\t")))
    ev_run(f, "a check deleted with its rows FAILs", False, ["required row D-VDSO has no check tools/evidence/check/D-VDSO.py"], "--no-cache")
    write(f, "tools/evidence/check/D-VDSO.py", vsrc)
    write(f, "tools/evidence/check/D-EXTRA.py", vsrc)
    ev_run(f, "an unlisted check FAILs", False, ["check D-EXTRA.py is for a row not in required.txt"], "--no-cache")
    # the seam: this copy is back to a fresh copy (no file added, removed or changed), so evidence-b may start
    # from a fresh copy; the developer cache is no longer exported
    import filecmp
    def _diff(a, b, rel=""):
        c = filecmp.dircmp(a, b)
        out = [rel + x for x in c.left_only + c.right_only + c.diff_files + c.funny_files]
        out += [y for x in c.common_dirs for y in _diff(os.path.join(a, x), os.path.join(b, x), rel + x + "/")]
        return out
    seam = [y for x in ("CertiFFI", "tools", "docs") for y in _diff(os.path.join(d, x), os.path.join(ROOT, x), x + "/")]
    seam = [x for x in seam if "__pycache__" not in x]
    ok = not seam and "PHASEC_EVIDENCE_CACHE" not in os.environ
    _builtin_print(f"{'PASS' if ok else 'MISS'} evidence-a: the copy at the seam equals a fresh copy")
    if not ok: FAILS.append(f"evidence-a seam: copy differs from ROOT: {seam[:10]}")
    ev_done("evidence-a")

if scenario("evidence-b"):
    import runpy
    from pathlib import Path
    verified = runpy.run_path(str(Path(ROOT)/"tools/owner_records.py"))["records"](ROOT)
    addresses = [value for _, value, _, anchor, _ in
                 (line.split("\t") for line in verified["evidence/pins.tsv"].decode().splitlines()[1:])
                 if anchor.startswith("sym ") and value.startswith("0x")]
    import hashlib
    occupied = verified["evidence/ct0/sealpos-e.c"].decode().lower()
    a6_sample = next(hex(int(x, 16)) for x in addresses if hex(int(x, 16)) not in occupied)
    tree = copy("evidence", lib=None)
    f = flat(tree)
    FACTS, RES = "tools/facts/signer.tsv", "tools/evidence/results/signer.tsv"
    good, rgood = (open(os.path.join(f, x), encoding="utf-8").read() for x in (FACTS, RES))
    sys.path.insert(0, os.path.join(f, "tools", "evidence", "check"))   # as evidence-a set it: _common from the copy
    import importlib
    img = [l.split("\t") for l in open(os.path.join(tree, "tools", "images.tsv")).read().splitlines()[1:]]
    pin = os.path.join(BASE, "pinned.elf")                   # the facts image, copied, so it can be swapped
    fsha = re.search(r"(?m)^sha\t(\S+)", good)[1].removeprefix("0x")
    other = [recorded(p) for h, p in img if h != fsha][0]
    mine = [recorded(p) for h, p in img if h == fsha][0]
    # an address in the .bss of the facts image, 16 bytes before its end. No pinned image reaches 8 digits any more, so
    # the plant spells it with leading zeros: the 8 digits are read all the same (reviewer-2 MED-1)
    m = re.search(r"\s\.bss\s+NOBITS\s+([0-9a-f]+)\s+[0-9a-f]+\s+([0-9a-f]+)",
                  subprocess.run(["readelf", "-SW", mine], capture_output=True, text=True, check=True).stdout)
    bss_sample = hex(int(m[1], 16) + int(m[2], 16) - 16)
    bss_eight = "0x%08x" % int(bss_sample, 16)
    def put(src):                                            # (the pinned image file is read-only)
        if os.path.exists(pin): os.remove(pin)
        shutil.copyfile(src, pin)
    put(mine)
    # boss 17:07Z: diff-triggered. A git scenario whose base is its own first commit; the real tree, not the flat one.
    write(tree, "tools/images.tsv", "elf_sha256\tpath\n" + "".join(f"{h}\t{pin if h == fsha else p}\n" for h, p in img))
    relock_test(tree)
    as_repository(tree)
    g = lambda *a: subprocess.run(["git", "-C", tree, *a], capture_output=True, text=True,
                                  env=dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@x", GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@x"))
    base = g("rev-parse", "HEAD").stdout.strip()
    rc, out = gates(tree, "C-evidence", "--base", base)
    ok = rc == 0 and "no input path changed: cheap OK" in out
    print(f"{'PASS' if ok else 'MISS'} evidence: a land touching no input runs only the cheap part")
    if not ok:
        FAILS.append(f"evidence: expected cheap OK on an unchanged git tree; got:\n{out}")
    # A6-PINMAP on the cheap path: an image address added to a scanned file outside the evidence inputs (docs/)
    write(tree, "docs/a6plant.md", "# " + a6_sample + "\n"); g("add", "-A"); g("commit", "-q", "-m", "doc")
    expect_fail("evidence", tree, "C-evidence", ["no input path changed", "cheap FAIL", "unregistered image address " + a6_sample + " in docs/a6plant.md"], "--base", base)
    g("reset", "-q", "--hard", base)
    put(other)                                               # swapped image bytes, no diff
    expect_fail("evidence", tree, "C-evidence", ["no input path changed", "cheap FAIL", "hash differs"], "--base", base)
    put(mine)
    DS = "tools/evidence/check/D-DATASLOT.py"                # a changed check, registered and locked: an input
    write(tree, DS, "import sys\nprint('planted')\nsys.exit(1)\n")
    relock_test(tree)
    expect_fail("evidence", tree, "C-evidence", ["input path(s) changed, e.g. CertiFFI/Programs/Signer/", "full run FAIL",
                                                 "D-DATASLOT.py: exit 1"], "--base", base)
    g("checkout", "-q", "--", ".")
    NEW = "CertiFFI/Programs/Signer/Checks/evidence/check/D-NEW.py"      # a new check, registered: an input
    write(tree, NEW, "import sys\nsys.exit(0)\n")
    register(tree, [("check", "evidence/check/D-NEW.py")])
    relock_test(tree)
    expect_fail("evidence", tree, "C-evidence", ["input path(s) changed", "check D-NEW.py is for a row not in required.txt"], "--base", base)
    os.remove(os.path.join(tree, NEW)); g("checkout", "-q", "--", ".")
    # From here on the plants go into the flat tree; C-flow reads the real one.
    d = f
    def ev_fail(needles, what):
        ev_run(d, what, False, needles, "--no-cache")
    # reviewer-2 C1: an out-of-repo record whose sha no longer matches its result row FAILs the cheap path. Simulated
    # by a results row for the record that differs (the record itself is not ours to edit).
    edited = re.sub(r"(?m)^(D-LAUNCHSTATE\tsharecord\t)([0-9a-f])", lambda m: m[1] + ("1" if m[2] == "0" else "0"), rgood)
    assert edited != rgood
    write(d, RES, edited)
    ev_run(d, "cheap: an edited outside record FAILs", False, ["cheap FAIL", "evidence-v1-launchstate-2026-12-17.md: hash differs"], "--no-cache", "--cheap")
    write(d, RES, rgood)
    ev_run(d, "cheap: the unchanged tree is OK", True, ["cheap OK"], "--no-cache", "--cheap")
    # reviewer-2 LOW-1: a toolchain other than the committed stamp turns the cheap path into a full run
    TC = "tools/evidence/toolchain.txt"; tgood = open(os.path.join(d, TC)).read()
    write(d, TC, "objdump: planted 0.0\n")
    ev_run(d, "a toolchain change runs in full though no input path changed", True,
           ["toolchain differs from tools/evidence/toolchain.txt: full run instead of cheap", "full run OK"], "--no-cache", "--cheap")
    write(d, TC, tgood)
    # reviewer-2 C1: a check hashing an external file not in external.txt FAILs the full run
    ep = os.path.join(d, "tools", "evidence", "check", "external.txt"); egood = open(ep).read()
    write(d, "tools/evidence/check/external.txt", "".join(l for l in egood.splitlines(True) if "addendum2" not in l))
    ev_fail(["external.txt lists 0 files for D-LAUNCHSTATE shaaddendum2"], "external.txt without a hashed file")
    write(d, "tools/evidence/check/external.txt", egood)
    # reviewer-2 LOW (C1 follow-up): a check reading an outside path directly FAILs the required set
    lp = os.path.join(d, "tools", "evidence", "check", "D-VDSO.py"); lgood = open(lp).read()
    write(d, "tools/evidence/check/D-VDSO.py", lgood + "\n_x = open(os.path.expanduser('~/x')) if False else None\n")
    ev_fail(["required set FAIL", "D-VDSO.py", "reads outside the repo except through _common"], "a check with expanduser")
    write(d, "tools/evidence/check/D-VDSO.py", lgood + "\n_x = os.path.join(ROOT, '..', 'x')\n")
    ev_fail(["required set FAIL", "D-VDSO.py", "reads outside the repo except through _common"], "a check with a parent step")
    write(d, "tools/evidence/check/D-VDSO.py", lgood)
    # A6-PINMAP (Doug D2408): an unregistered image address in a non-Lean source FAILs C-evidence; the other
    # failure kinds are run on the check directly (literals are spelled split so this file adds none)
    write(d, "tools/evidence/a6plant.py", "# " + a6_sample + "\n")
    ev_fail(["A6-PINMAP.py: exit 1", "unregistered image address " + a6_sample + " in tools/evidence/a6plant.py"], "an unregistered image address")
    os.remove(os.path.join(d, "tools", "evidence", "a6plant.py"))
    a6 = os.path.join(d, "tools", "evidence", "check", "A6-PINMAP.py")
    def a6run():
        r = subprocess.run([sys.executable, "-I", a6, d], capture_output=True, text=True)
        return r.returncode, r.stdout + r.stderr
    def a6plant(name, path, new, want):
        fp = os.path.join(d, path); good = open(fp, encoding="utf-8").read()
        write(d, path, new(good)); rc, out = a6run(); write(d, path, good)
        ok = rc != 0 and want in out
        print(f"{'PASS' if ok else 'MISS'} evidence: A6-PINMAP {name}")
        if not ok:
            FAILS.append(f"evidence: A6-PINMAP {name}: rc {rc}: {out[-300:]}")
    # the stale-row plant takes a registered literal from pins.tsv itself (any file but this one), so a source that
    # drops its literals (flow-check.py at K4 (c), outcensus.py at K4 round 4) cannot leave the plant without a target
    _pr = [l.split("\t") for l in open(os.path.join(d, "tools", "evidence", "pins.tsv"), encoding="utf-8").read().splitlines()[1:] if l]
    _pr = [(f, v) for f, v, *_ in _pr if f != "tools/test-gates.py" and v.startswith("0x")
           and open(os.path.join(d, f), encoding="utf-8").read().count(v) >= 1]
    assert _pr, "A6 plant: no registered literal outside test-gates.py"
    _lf, lit = sorted(_pr)[0]
    a6plant("edited literal -> stale row", _lf,
            lambda s: s.replace(lit, lit[:-1] + ("1" if lit[-1] != "1" else "2")), "stale row: " + lit)
    a6plant("p2 unpinned -> repin rows with candidates", "tools/programs.tsv",
            lambda s: "".join(l for l in s.splitlines(True) if not l.startswith("signer-p2\t")),
            "image 07fea54d is not pinned (repin)")
    a6plant("anchor no longer gives the value", "tools/evidence/pins.tsv",
            lambda s: s.replace("_ZL16mi_error_handler+0x0", "_ZL16mi_error_handler+0x8"), "anchor sym _ZL16mi_error_handler+0x8 gives")
    a6plant("8-digit .bss address (reviewer-2 MED-1)", "tools/evidence/seal/marker.gdb",
            lambda s: s + "# x/8gx " + bss_eight + "\n", "unregistered image address " + bss_sample + " in tools/evidence/seal/marker.gdb")
    a6plant("C-suffixed literal in an evidence .c file (reviewer-2 LOW-4)", "tools/evidence/ct0/sealpos-e.c",
            lambda s: s + "// " + a6_sample + "ULL\n", "unregistered image address " + a6_sample + " in tools/evidence/ct0/sealpos-e.c")
    a6plant("'-' on an exact image value", "tools/evidence/pins.tsv",
            lambda s: re.sub(r"\t[0-9a-f]{8}\tsym _ZL16mi_error_handler\+0x0\t", "\tany\t-\t", s, count=1), "marked not-an-address but it is exactly")
    a6plant("dash row naming one image (reviewer-2 LOW)", "tools/evidence/pins.tsv",
            lambda s: s.replace("\tany\t-\t", "\t07fea54d\t-\t", 1), "rows take image")
    # C-flow must reject a valid but wrong instruction (operands swapped), then accept the restoration. Since signer v3
    # (D2975) it compares lessThanBitFlow only; the comments of the retired isCanonical segments are read by no gate.
    irel = "CertiFFI/Programs/Signer/Spec/Interface.lean"
    igood = open(os.path.join(tree, irel), encoding="utf-8").read()
    write(tree, irel, igood.replace("-- sub x13, x9, x8\n", "-- sub x13, x8, x9\n", 1))
    expect_fail("evidence", tree, "C-flow", ["flow-check: FAIL lessThanBitFlow insn 3", "objdump 'sub x13, x9, x8' vs comment 'sub x13, x8, x9'"])
    write(tree, irel, igood)
    expect_ok("evidence", tree, "C-flow")
    frel = "CertiFFI/Programs/Signer/Inputs/facts/signer.tsv"
    fgood = open(os.path.join(tree, frel), encoding="utf-8").read()
    write(tree, frel, re.sub(r"(?m)^sha\t(?:0x)?[0-9a-f]{64}", "sha\t" + "0" * 64, fgood))
    expect_fail("evidence", tree, "C-flow", ["flow-check: FAIL pinned image 00000000 not in the owner image table"])
    write(tree, frel, fgood)
    write(d, "tools/evidence/check/D-VDSO.py", lgood + "\n# reads the " + "A6-" + "PINMAP rows\n")   # reviewer-2 LOW-2
    ev_fail(["required set FAIL", "D-VDSO.py", "names the A-row"], "a check that names an A-row")
    write(d, "tools/evidence/check/D-VDSO.py", lgood)
    # D-TRUSTV/D-TRUSTVL conjunct coverage (boss D2448 R3 P6): _common.trust_cover / trust_refs, then the real check
    tcm = importlib.import_module("_common")
    TK = {"D-A": "deployment-premise", "D-B": "deployment-premise", "M-C": "model-premise"}
    def trustplant(name, got, want):
        ok = got if want is None else (want in got)
        print(f"{'PASS' if ok else 'MISS'} evidence: trust_cover {name}")
        if not ok:
            FAILS.append(f"evidence: trust_cover {name}: {got}")
    trustplant("baseline covered", not tcm.trust_cover(["D-A", "M-C"], TK, {"D-A"}, {}, {}, {})[0], None)
    trustplant("deploy-gate counts as covered", not tcm.trust_cover(["D-A", "D-B"], TK, {"D-A"}, {"D-B": ["X"]}, {}, {})[0], None)
    trustplant("cited id is not a row", " ".join(tcm.trust_cover(["D-A", "D-Z"], TK, {"D-A"}, {}, {}, {})[0]), "D-Z, which is not a premises.tsv row")
    trustplant("uncovered and not OPEN", " ".join(tcm.trust_cover(["D-B"], TK, set(), {}, {}, {})[0]), "conjunct row D-B")
    trustplant("uncovered but OPEN passes", not tcm.trust_cover(["D-B"], TK, set(), {}, {"D-B": "P9"}, {})[0], None)
    trustplant("covered OPEN entry is reported", " ".join(tcm.trust_cover(["D-A"], TK, {"D-A"}, {}, {"D-A": "P9"}, {})[1]), "drop it from TRUST_OPEN")
    trustplant("retired id that is a row", " ".join(tcm.trust_cover(["D-A"], TK, {"D-A"}, {}, {}, {"D-A": "x"})[0]), "listed retired")
    trustplant("refs expand the D-R1-* wildcard and skip self (reviewer-2 LOW-1)", tcm.trust_refs("D-R1-* and D-R1-KSM, R-3; M-MEMCOVER; D-TRUSTV.",
               ["D-TRUSTV"], ["D-R1-KSM", "D-R1-NEW", "D-VHE"]) == ["D-R1-KSM", "D-R1-NEW", "M-MEMCOVER", "R-3"], None)
    # D2776 removed the bundle scripts. Exercise the missing check via the classifier.
    premises, required, gated = tcm.trust_inputs(d)
    kinds = {key: row[1] for key, row in premises.items()}
    trustplant("cited row loses its check",
               " ".join(tcm.trust_cover(["D-NOPTRACE"], kinds, required - {"D-NOPTRACE"}, gated)[0]),
               "conjunct row D-NOPTRACE")
    # reviewer-2 LOW-2: a policy required only by another profile does not cover a signer conjunct
    import unittest.mock
    original = tcm.deployment_inputs(d)
    entries = [r[:] for r in original[0]]
    next(r for r in entries if r[0] == "NOPTRACE")[6] = "cited:D-NOPTRACE"
    other = (entries, original[1]+[["dev","NOPTRACE","test"]], *original[2:])
    with unittest.mock.patch.object(tcm, "deployment_inputs", return_value=other):
        ok = ("D-NOPTRACE" not in tcm.trust_inputs(d)[2] and
              tcm.trust_inputs(d, "dev")[2].get("D-NOPTRACE") == ["NOPTRACE"])
    r = subprocess.CompletedProcess([], 0, "", "")
    print(f"{'PASS' if ok else 'MISS'} evidence: D-TRUSTVL a policy required only by another profile does not cover")
    if not ok:
        FAILS.append(f"evidence: D-TRUSTVL other-profile plant: rc {r.returncode}: {(r.stdout + r.stderr)[-300:]}")
    # R3 P7: an ATTESTED row is its own class, never 'checked'
    tt = tcm.trust_cover(["D-EXTDEBUG"], {"D-EXTDEBUG": "deployment-premise"}, set(), {}, {}, {})
    trustplant("attested row is classed ATTESTED", not tt[0] and tt[2][0][1].startswith("ATTESTED (no check possible)"), None)
    # D-TLBMAINT (R3 P7): a drifted source anchor, and a strace run with an mmap, each FAIL (check run on a copy)
    def tlbplant(name, key, edit, want):
        src_ = [l.split("\t")[0] for l in egood.splitlines() if l.endswith("\tD-TLBMAINT\t" + key)][0]
        cp = os.path.join(BASE, "tlb-%s-plant" % key)
        write(BASE, os.path.basename(cp), edit(open(recorded(src_)).read()))
        write(d, "tools/evidence/check/external.txt", egood.replace(src_ + "\tD-TLBMAINT\t" + key, cp + "\tD-TLBMAINT\t" + key))
        r = subprocess.run([sys.executable, "-I", os.path.join(d, "tools", "evidence", "check", "D-TLBMAINT.py"), d], capture_output=True, text=True)
        write(d, "tools/evidence/check/external.txt", egood)
        ok = r.returncode != 0 and want in r.stdout + r.stderr
        print(f"{'PASS' if ok else 'MISS'} evidence: D-TLBMAINT {name}")
        if not ok:
            FAILS.append(f"evidence: D-TLBMAINT {name}: rc {r.returncode}: {(r.stdout + r.stderr)[-300:]}")
    def swap1540(s):
        L = s.split("\n"); L[1539], L[1540] = L[1540], L[1539]; return "\n".join(L)
    tlbplant("reclaim frees before the flush", "vmscan", swap1540, "vmscan.c:1540-1541 flush then free")
    tlbplant("flush_tlb_mm without the sync", "tlbflush", lambda s: s.replace("\t__tlbi_user(aside1is, asid);\n\t__tlbi_sync_s1ish();", "\t__tlbi_user(aside1is, asid);"), "flush_tlb_mm")
    tlbplant("a run maps memory", "strace1", lambda s: s.replace("mprotect(", "mmap(", 1), "mapping calls")
    kr = open(os.path.join(d, "tools/evidence/kernel/running-kernel-2026-12-18.txt")).read()
    write(d, "tools/evidence/kernel/running-kernel-2026-12-18.txt", kr.replace("7.0.0-1019.19~24.04.2-nvidia", "7.0.0-1019.18~24.04.1-nvidia"))
    r = subprocess.run([sys.executable, "-I", os.path.join(d, "tools", "evidence", "check", "D-TLBMAINT.py"), d], capture_output=True, text=True)
    write(d, "tools/evidence/kernel/running-kernel-2026-12-18.txt", kr)
    ok = r.returncode != 0 and "is not upload 7.0.0-1019.19~24.04.2" in r.stdout + r.stderr
    print(f"{'PASS' if ok else 'MISS'} evidence: D-TLBMAINT running kernel is another upload (reviewer-2 LOW-2)")
    if not ok:
        FAILS.append(f"evidence: D-TLBMAINT running-kernel plant: rc {r.returncode}: {(r.stdout + r.stderr)[-300:]}")
    fxp = os.path.join(d, "tools/facts/signer.tsv"); fxs_ = open(fxp).read()
    write(d, "tools/facts/signer.tsv", re.sub(r"(?m)^(filterAllow\t)([^\t]*)", lambda m: m.group(1) + m.group(2) + ",214", fxs_, 1))
    r = subprocess.run([sys.executable, "-I", os.path.join(d, "tools", "evidence", "check", "D-TLBMAINT.py"), d], capture_output=True, text=True)
    write(d, "tools/facts/signer.tsv", fxs_)
    ok = r.returncode != 0 and "not in the mapping-neutral set" in r.stdout + r.stderr
    print(f"{'PASS' if ok else 'MISS'} evidence: D-TLBMAINT allowlist admits brk (reviewer-2 LOW-1)")
    if not ok:
        FAILS.append(f"evidence: D-TLBMAINT brk plant: rc {r.returncode}: {(r.stdout + r.stderr)[-300:]}")
    tlbplant("a run mprotects writable", "strace1", lambda s: s.replace("PROT_READ) = 0", "PROT_READ|PROT_WRITE) = 0", 1), "pre-seal mprotect")
    # D-R1-MLOCK (boss D2448 R3 P5): _common.mlock_seal on synthetic disassembly
    pcm = importlib.import_module("_common")
    mgood = """0000000000002000 <v1_setup_failure>:
    2000:\tmov\tx8, #0x5e
    2004:\tsvc\t#0x0
    2008:\tbrk\t#0x3e8
0000000000002010 <v1_seal>:
    2010:\tmov\tx0, #0x3
    2014:\tmov\tx8, #0xe6
    2018:\tsvc\t#0x0
    201c:\tcbnz\tx0, 2040 <v1_seal+0x30>
    2020:\tmov\tx0, #0x26
    2024:\tmov\tx8, #0xa7
    2028:\tsvc\t#0x0
    202c:\tcbnz\tx0, 2040 <v1_seal+0x30>
    2030:\tmov\tx8, #0x115
    2034:\tsvc\t#0x0
    2038:\tcbnz\tx0, 2040 <v1_seal+0x30>
    203c:\tret
    2040:\tbl\t2000 <v1_setup_failure>
"""
    def mlockplant(name, text, want, allow=(22, 64, 94, 98)):
        bad = pcm.mlock_seal(text.splitlines(), set(allow))[0]
        ok = (not bad) if want is None else any(want in b for b in bad)
        print(f"{'PASS' if ok else 'MISS'} evidence: mlock_seal {name}")
        if not ok:
            FAILS.append(f"evidence: mlock_seal {name}: {bad}")
    mlockplant("baseline is clean", mgood, None)
    mlockplant("allowlist admits munlockall", mgood, "munlock/mlockall/munlockall", allow=(22, 64, 94, 98, 231))
    mlockplant("allowlist admits mlockall (MCL_FUTURE alone unlocks)", mgood, "munlock/mlockall/munlockall", allow=(22, 64, 94, 98, 230))
    mlockplant("MCL_FUTURE only", mgood.replace("2010:\tmov\tx0, #0x3", "2010:\tmov\tx0, #0x2"), "x0 is #0x2, not #0x3")
    mlockplant("no mlockall", mgood.replace("#0xe6", "#0xe5"), "not one each")
    mlockplant("seccomp before mlockall", mgood.replace("#0xe6", "#0xtmp").replace("#0x115", "#0xe6").replace("#0xtmp", "#0x115"), "mlockall first")
    mlockplant("a call between lock and seal", mgood.replace("2020:\tmov\tx0, #0x26", "2020:\tbl\t2000 <v1_setup_failure>"), "bl at 2020")
    mlockplant("lock result unchecked", mgood.replace("201c:\tcbnz\tx0, 2040 <v1_seal+0x30>", "201c:\tnop"), "not followed by cbnz x0")
    mlockplant("failure handler returns", mgood.replace("2008:\tbrk\t#0x3e8", "2008:\tret"), "failure handler")
    # reviewer-2 MED-1/2/3, LOW-1 on b78c8d6c: each was a false PASS of the first version
    mlockplant("svc clobbers x0 before the lock (MED-1)", mgood.replace("    2014:\tmov\tx8, #0xe6\n",
               "    2012:\tmov\tx8, #0x7c\n    2013:\tsvc\t#0x0\n    2014:\tmov\tx8, #0xe6\n"), "x0 is unknown")
    mlockplant("ldp writes x0 as second destination (MED-2)", mgood.replace("    2014:\tmov\tx8, #0xe6\n",
               "    2014:\tmov\tx8, #0xe6\n    2016:\tldp\tx1, x0, [sp]\n"), "x0 is unknown")
    mlockplant("register move into x0 before the lock", mgood.replace("    2014:\tmov\tx8, #0xe6\n",
               "    2014:\tmov\tx8, #0xe6\n    2016:\tmov\tx0, x5\n"), "x0 is unknown")
    mlockplant("handler jumps back to the seal (MED-3)", mgood.replace("    2000:\tmov\tx8, #0x5e\n",
               "    1ffc:\tb\t2030 <v1_seal+0x20>\n    2000:\tmov\tx8, #0x5e\n"), "failure handler")
    mlockplant("prctl with other arguments (LOW-1)", mgood.replace("2020:\tmov\tx0, #0x26", "2020:\tmov\tx0, #0x16"), "prctl at 2028: x0 is #0x16")
    mlockplant("branch target between the x0 move and the lock", mgood.replace("203c:\tret", "203c:\tb\t2014 <v1_seal+0x4>"), "branch target after the x0 move")
    # D-R1-MLOCK recorded half: a strace run without mlockall FAILs the check (run directly on a copy)
    msrc = [l.split("\t")[0] for l in egood.splitlines() if l.endswith("\tD-R1-MLOCK\tstrace1")][0]
    write(BASE, "full-1-mlock-plant.txt", "".join(l for l in open(recorded(msrc)).read().splitlines(True) if "mlockall(" not in l))
    write(d, "tools/evidence/check/external.txt", egood.replace(msrc + "\tD-R1-MLOCK\tstrace1", os.path.join(BASE, "full-1-mlock-plant.txt") + "\tD-R1-MLOCK\tstrace1"))
    r = subprocess.run([sys.executable, "-I", os.path.join(d, "tools", "evidence", "check", "D-R1-MLOCK.py"), d], capture_output=True, text=True)
    ok = r.returncode != 0 and "mlockall calls []" in r.stdout + r.stderr
    print(f"{'PASS' if ok else 'MISS'} evidence: D-R1-MLOCK strace run without mlockall")
    if not ok:
        FAILS.append(f"evidence: D-R1-MLOCK strace plant: rc {r.returncode}: {(r.stdout + r.stderr)[-300:]}")
    write(d, "tools/evidence/check/external.txt", egood)
    # R3a: a recorded strace run without the dumpable call FAILs D-NOPTRACE (external.txt redirected to a copy)
    src = [l.split("\t")[0] for l in egood.splitlines() if l.endswith("\tD-NOPTRACE\tstrace1")][0]
    cp = os.path.join(BASE, "full-1-plant.txt")
    write(BASE, "full-1-plant.txt", "".join(l for l in open(recorded(src)).read().splitlines(True) if "PR_SET_DUMPABLE" not in l))
    write(d, "tools/evidence/check/external.txt", egood.replace(src + "\tD-NOPTRACE\tstrace1", cp + "\tD-NOPTRACE\tstrace1"))
    ev_fail(["D-NOPTRACE.py: exit 1", "dumpable calls []"], "a strace run without the dumpable call")
    write(d, "tools/evidence/check/external.txt", egood)
    # D-NOPTRACE-SIGNER (program half): its own strace runs and its filter clause, each run directly on the copy
    def npsplant(name, want):
        r = subprocess.run([sys.executable, "-I", os.path.join(d, "tools", "evidence", "check", "D-NOPTRACE-SIGNER.py"), d],
                           capture_output=True, text=True)
        ok = r.returncode != 0 and want in r.stdout + r.stderr
        print(f"{'PASS' if ok else 'MISS'} evidence: D-NOPTRACE-SIGNER {name}")
        if not ok:
            FAILS.append(f"evidence: D-NOPTRACE-SIGNER {name}: rc {r.returncode}: {(r.stdout + r.stderr)[-300:]}")
    nsrc = [l.split("\t")[0] for l in egood.splitlines() if l.endswith("\tD-NOPTRACE-SIGNER\tstrace1")][0]
    write(BASE, "full-1-nps-plant.txt", "".join(l for l in open(recorded(nsrc)).read().splitlines(True) if "PR_SET_DUMPABLE" not in l))
    write(d, "tools/evidence/check/external.txt", egood.replace(nsrc + "\tD-NOPTRACE-SIGNER\tstrace1", os.path.join(BASE, "full-1-nps-plant.txt") + "\tD-NOPTRACE-SIGNER\tstrace1"))
    npsplant("strace run without the dumpable call", "dumpable calls []")
    write(d, "tools/evidence/check/external.txt", egood)
    _nfx = open(os.path.join(d, "tools", "facts", "signer.tsv"), encoding="utf-8").read()
    write(d, "tools/facts/signer.tsv", re.sub(r"(?m)^(filterAllow\t)([^\t]*)", lambda m: m.group(1) + m.group(2) + ",117", _nfx, 1))
    npsplant("filterAllow admitting ptrace 117", "admits ptrace/prctl/execve/process_vm")
    write(d, "tools/facts/signer.tsv", _nfx)
    # D-TLBMAINT-SIGNER (program half): a recorded mmap and an allowed mprotect each FAIL it
    def tlbplant(name, want):
        r = subprocess.run([sys.executable, "-I", os.path.join(d, "tools", "evidence", "check", "D-TLBMAINT-SIGNER.py"), d],
                           capture_output=True, text=True)
        ok = r.returncode != 0 and want in r.stdout + r.stderr
        print(f"{'PASS' if ok else 'MISS'} evidence: D-TLBMAINT-SIGNER {name}")
        if not ok:
            FAILS.append(f"evidence: D-TLBMAINT-SIGNER {name}: rc {r.returncode}: {(r.stdout + r.stderr)[-300:]}")
    tsrc = [l.split("\t")[0] for l in egood.splitlines() if l.endswith("\tD-TLBMAINT-SIGNER\tstrace1")][0]
    _tl = open(recorded(tsrc)).read().splitlines(True)
    _ti = next(i for i, l in enumerate(_tl) if "mprotect(" in l)
    write(BASE, "full-1-tlb-plant.txt", "".join(_tl[:_ti + 1] + ["1 mmap(NULL, 4096, PROT_READ, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0) = 0xffff00000000\n"] + _tl[_ti + 1:]))
    write(d, "tools/evidence/check/external.txt", egood.replace(tsrc + "\tD-TLBMAINT-SIGNER\tstrace1", os.path.join(BASE, "full-1-tlb-plant.txt") + "\tD-TLBMAINT-SIGNER\tstrace1"))
    tlbplant("strace run with an mmap", "mmap(NULL")
    write(d, "tools/evidence/check/external.txt", egood)
    write(d, "tools/facts/signer.tsv", re.sub(r"(?m)^(filterAllow\t)([^\t]*)", lambda m: m.group(1) + m.group(2) + ",226", _nfx, 1))
    tlbplant("filterAllow admitting mprotect 226", "admits a mapping call")
    write(d, "tools/facts/signer.tsv", _nfx)
    # D-NORESIDUAL-SIGNER / D-NORMALLEAF-SIGNER (program halves): a recorded mmap, and an io-flagged VMA in the twin record
    def sigplant(stem, name, want):
        r = subprocess.run([sys.executable, "-I", os.path.join(d, "tools", "evidence", "check", stem + ".py"), d],
                           capture_output=True, text=True)
        ok = r.returncode != 0 and want in r.stdout + r.stderr
        print(f"{'PASS' if ok else 'MISS'} evidence: {stem} {name}")
        if not ok:
            FAILS.append(f"evidence: {stem} {name}: rc {r.returncode}: {(r.stdout + r.stderr)[-300:]}")
    _tw = [f for f in os.listdir(os.path.join(d, "tools", "evidence", "linuxmap")) if f.startswith("linuxmap-")][0]
    _twp = os.path.join("tools", "evidence", "linuxmap", _tw); _tw0 = open(os.path.join(d, _twp), encoding="utf-8").read()
    for stem, vma, vwant in (("D-NORESIDUAL-SIGNER", " r-xp ", "envelope symbol VMA flags"),
                             ("D-NORMALLEAF-SIGNER", " r--p 00000000 ", "io/pf/mt VMAs ['/home/")):
        src_ = [l.split("\t")[0] for l in egood.splitlines() if l.endswith("\t%s\tstrace1" % stem)][0]
        _sl = open(recorded(src_)).read().splitlines(True)
        write(BASE, "full-1-%s.txt" % stem, "".join(_sl[:3] + ["1 mmap(NULL, 4096, PROT_READ, MAP_SHARED, 3, 0) = 0xffff00000000\n"] + _sl[3:]))
        write(d, "tools/evidence/check/external.txt", egood.replace(src_ + "\t%s\tstrace1" % stem, os.path.join(BASE, "full-1-%s.txt" % stem) + "\t%s\tstrace1" % stem))
        sigplant(stem, "strace run with an mmap", "mmap(NULL")
        write(d, "tools/evidence/check/external.txt", egood)
        _ln = [l for l in _tw0.splitlines(True) if l.startswith("VMA ") and vma in l and ".elf" in l][0]
        write(d, _twp, _tw0.replace(_ln, _ln.rstrip("\n") + " io\n"))
        sigplant(stem, "an io-flagged image VMA in the twin record", vwant)
        write(d, _twp, _tw0)
    # reviewer-2 MED-1: an operand outside its area FAILs D-NORMALLEAF-SIGNER: an envelope operand off the stack, and
    # (D3005, the pre-seal snapshot) the limbs of lessThanBit outside the arena
    _ent = [l for l in _tw0.splitlines() if l.startswith("TWIN post-seal card entry:")][0]
    write(d, _twp, _tw0.replace(_ent, re.sub(r"x0=0x[0-9a-f]+", "x0=0x1000", _ent)))
    sigplant("D-NORMALLEAF-SIGNER", "envelope operand x0 off the stack", "not in clean [stack] VMA")
    write(d, _twp, _tw0)
    _pre = "tools/evidence/linuxmap/ltb-preseal.txt"; _pre0 = open(os.path.join(d, _pre), encoding="utf-8").read()
    _ent = [l for l in _pre0.splitlines() if l.startswith("TWIN pre-seal LessThanBit entry:")][0]
    write(d, _pre, _pre0.replace(_ent, re.sub(r"x0=0x[0-9a-f]+", "x0=0xfffffffe0000", _ent)))
    sigplant("D-NORMALLEAF-SIGNER", "operand x0 of lessThanBit outside the arena", "pre-seal x0 limbs outside the arena")
    write(d, _pre, _pre0)
    # D-VDSO-SIGNER: a vDSO fallback number that is allowed post-seal FAILs it (filterAllow + 169 gettimeofday)
    write(d, "tools/facts/signer.tsv", re.sub(r"(?m)^(filterAllow\t)([^\t]*)", lambda m: m.group(1) + m.group(2) + ",169", _nfx, 1))
    sigplant("D-VDSO-SIGNER", "filterAllow admitting the gettimeofday fallback 169", "meet the allowlist")
    write(d, "tools/facts/signer.tsv", _nfx)
    # reviewer-2 MED-1 / LOW-A: the svc tracker resets at a pair-load write, a branch target, a call and a
    # writeback, and resolves nothing in a function with a `br`
    sv = importlib.import_module("_common").svc_numbers("""0000000000001000 <f>:
    1000:\tmov\tx8, #0x40
    1004:\tldp\tx7, x8, [sp]
    1008:\tsvc\t#0x0
    100c:\tmov\tx8, #0x40
    1010:\tcbz\tx0, 101c <f+0x1c>
    1014:\tmov\tx8, #0x5d
    1018:\tnop
    101c:\tsvc\t#0x0
    1020:\tmov\tw8, #0x125
    1024:\tsvc\t#0x0
    1028:\tbl\t2000 <g>
    102c:\tsvc\t#0x0
    1030:\tmov\tx8, #0x40
    1034:\tldr\tx0, [x8], #16
    1038:\tsvc\t#0x0
0000000000002000 <g>:
    2000:\tmov\tx8, #0x40
    2004:\tsvc\t#0x0
    2008:\tbr\tx1
""".splitlines())
    # reviewer-2 MED-1 / MED-2 on D-ALLOCOUT: the taint census merges paths and reports argument escapes
    cm = importlib.import_module("_common")
    st, es = cm.taint_census(cm.parse_funcs("""0000000000001000 <f>:
    1000:\tadrp\tx1, 9000 <p>
    1004:\tcbz\tx0, 1010 <f+0x10>
    1008:\tmov\tx1, x2
    100c:\tb\t1018 <f+0x18>
    1010:\tstr\tw3, [x1, #3768]
    1014:\tret
    1018:\tadrp\tx0, 9000 <p>
    101c:\tbl\t2000 <memset>
    1020:\tbl\t3000 <g>
    1024:\tstr\tw3, [x0]
    1028:\tret
0000000000003000 <g>:
    3000:\tadrp\tx0, 9000 <p>
    3004:\tret
""".splitlines()), {"f", "g"}, {0x9000})
    okc = ([(a, A) for _, a, _, _, A in st] == [(0x1010, 0x9eb8), (0x1024, None)]
           and [(a, cal) for _, a, cal, _ in es] == [(0x101c, "memset")])
    print(f"{'PASS' if okc else 'MISS'} evidence: taint_census finds the store reached by a branch, the returned pointer and the escape")
    if not okc:
        FAILS.append(f"evidence: taint_census plant: got {st} {es}")
    # reviewer-2 C2: a mov w9, #0 reaching an init-word store shows 0 among its possible values
    ci = cm.parse_funcs("""0000000000001000 <f>:
    1000:\tmov\tw9, #0x2
    1004:\tcbz\tx0, 1010 <f+0x10>
    1008:\tmov\tw9, #0x0
    100c:\tnop
    1010:\tstr\tw9, [x19, #8]
    1014:\tret
""".splitlines())["f"]
    okk = cm.const_states(ci)[4].get("x9") == frozenset({0, 2})
    print(f"{'PASS' if okk else 'MISS'} evidence: const_states sees the zero reaching the init store")
    if not okk:
        FAILS.append(f"evidence: const_states plant: got {cm.const_states(ci)[4]}")
    ok = [n for _, _, n in sv] == [None, None, 293, None, None, None]
    print(f"{'PASS' if ok else 'MISS'} evidence: svc_numbers resolves only the straight-line mov (ldp/branch target/call/writeback/br reset)")
    if not ok:
        FAILS.append(f"evidence: svc_numbers plant: got {sv}")
    ev_done("evidence-b")

# C-gen: card-gen output must be tied to a pinned image (reviewer-3 N7)
if scenario("cgen"):
    d = copy("cgen", lib=None)
    expect_ok("cgen", d, "C-gen")
    with open(os.path.join(d, "tools", "programs.tsv"), encoding="utf-8") as f:
        row = [l.rstrip("\n").split("\t") for l in f if l.strip()][1]
    sha, pfx = row[1], row[2]
    hdr = f"-- Generated by card-gen 0.5 (G4) from {pfx}Sym\n"
    write(d, "CertiFFI/Programs/Signer/Function/Card/GenOk/Body.lean",
          MOD + hdr + f"-- in the image sha256 {sha}\n-- (vaddr 0x0, file offset 0x0, 4 B).\n")
    expect_ok("cgen", d, "C-gen")
    write(d, "CertiFFI/Programs/Signer/Function/Card/GenSynth/Body.lean", MOD +
          "-- Generated by card-gen 0.5 (G4). SYNTHETIC: not tied to an image (C1); not citable.\n")
    write(d, "CertiFFI/Programs/Signer/Function/Card/GenBadSha/Body.lean",
          MOD + hdr + "-- in the image sha256 " + "ab" * 32 + "\n")
    write(d, "CertiFFI/Programs/Signer/Function/Card/GenNoSha/Body.lean", MOD + hdr)
    write(d, "CertiFFI/Programs/Signer/Function/Card/GenWrongSym/Body.lean",      # header copied from another program
          MOD + "-- Generated by card-gen 0.5 (G4) from other_prog_sym\n" + f"-- in the image sha256 {sha}\n")
    write(d, "CertiFFI/Programs/Signer/Function/Card/GenTwoSha/Body.lean",
          MOD + hdr + f"-- in the image sha256 {sha}\n-- in the image sha256 {sha}\n")
    expect_fail("cgen", d, "C-gen", ["GenSynth/Body.lean: synthetic card-gen output",
                                     "GenBadSha/Body.lean: card-gen image sha256 " + "ab" * 32,
                                     "GenNoSha/Body.lean: card-gen header records 0 image",
                                     "GenTwoSha/Body.lean: card-gen header records 2 image",
                                     "GenWrongSym/Body.lean: card-gen header symbol ['other_prog_sym'] does not start with the symbol prefix"])
    rc, out = gates(d, "C-gen")
    ok = "GenOk/" not in out
    print(f"{'PASS' if ok else 'MISS'} cgen: the pinned-sha module is not reported")
    if not ok:
        FAILS.append(f"cgen: GenOk reported:\n{out}")

# D2177 STEP A acceptance: a listed regression that no longer elaborates fails C-regress
if scenario("regress"):
    d = copy("regress")
    if build(d):
        expect_ok("regress", d, "C-regress")
        write(d, "tools/evidence/PlantRegress.lean", "example : (1 : Nat) = 2 := rfl\n")
        append(d, "tools/regressions.tsv",
               "tools/evidence/PlantRegress.lean\tplant: a false rfl\n"
               "tools/evidence/Absent.lean\tplant: missing\n"
               "CertiFFI/Outside.lean\tplant: not under tools/\n")
        expect_fail("regress", d, "C-regress", ["tools/evidence/PlantRegress.lean: regression fails",
                                                "tools/evidence/Absent.lean: missing",
                                                "CertiFFI/Outside.lean: not a .lean file under tools/"])

# C-const (D2177, sve-v-6050): image constants by value; plants FAIL, card words/comments/small values pass
if scenario("cconst"):
    d = copy("cconst", lib=None)
    P = "CertiFFI/Programs/Signer/CcPlant/"
    G = "CertiFFI/Card/CcPlant/"                   # a framework module
    hdr = ("/-!\nGenerated by program-facts (tools/card-gen/programfacts.py) -- do not edit\n"
           "image sha256: " + "ab" * 32 + "\ngenerator: 0\nspec: none\n-/\n")
    write(d, "CertiFFI/Programs/CcPlant/Facts.lean", "module\n" + hdr +
          "namespace CertiFFI.Programs.CcPlant.Facts\n/-- sym x -/\ndef ccBaseAddr : Nat := 0x5ab0a0\n/-- sym y -/\ndef ccSealOff : Nat := 0x5ab0c0\n/-- abi -/\ndef filterDefault : Nat := 0x80000000\n"
          "def ccSmall : Nat := 0x7\nend CertiFFI.Programs.CcPlant.Facts\n")
    write(d, "CertiFFI/Programs/CcPlant/Data.lean", MOD +
          "/-! Generated by tools/card-gen/programfacts.py from the ELF with sha256\n`" + "ab" * 32 + "` -/\n"
          "def ccCard : Nat × List Nat := (0x5ab0e0, [0xd503201f, 0x5ab0c1])\n")
    write(d, G + "Generic.lean", MOD + "def ccBase : Nat := 0x5ab0a0\n")
    write(d, P + "Dec.lean", MOD + "def ccDec : Nat := 5943456\n")
    write(d, P + "Wide.lean", MOD + "def ccWide : BitVec 64 := 0x5ab0a0#64\n")
    write(d, P + "Under.lean", MOD + "def ccUnder : Nat := 0x5a_b0a0\n")
    write(d, P + "UseFacts.lean", MOD + "def ccSeal : Nat := 0x5ab0c0\n")
    write(d, P + "UseData.lean", MOD + "def ccCardB : Nat := 0x5ab0e0\n")
    write(d, P + "Comment.lean", MOD + "-- the card base 0x5ab0a0\n/- sealOff 0x5ab0c0 -/\ndef ccC : Nat := 1\n")
    write(d, P + "Word.lean", MOD + "def ccW : BitVec 32 := 0xa940ac28#32\ndef ccM : BitVec 32 := 0xfff00000#32\n")
    write(d, P + "Small.lean", MOD + "def ccS : Nat := 0x140\n")
    write(d, P + "ListWord.lean", MOD + "def ccL : Nat := 0x5ab0c1\n")
    write(d, P + "Upper.lean", MOD + "def ccU : Nat := 0x5AB0A0\n")
    write(d, P + "AbiUse.lean", MOD + "def ccMask : Nat := 0x80000000\n")   # ABI-kind fact value: not an image constant
    write(d, P + "Cap.lean", MOD + "def ccX : Nat := 0X5ab0a0\n")
    # D2466 K7(a) (runtime-arch 06:28Z): a witness module gets no exemption: an image value written as a literal
    # FAILs (sealRet-style); a synthetic witness address that is no image value passes
    write(d, P + "A2W/SealWitness.lean", MOD + "def ccWitSeal : Nat := 0x5ab0c0\n")
    write(d, P + "Proofs/CcWitnessSynth.lean", MOD + "def ccWitSynth : Nat := 0x20000\n")
    write(d, P + "OfNat.lean", MOD + "def ccO : BitVec 64 := BitVec.ofNat 64 5943456\n")
    pin = [r.split("\t")[1] for r in open(os.path.join(d, "tools", "programs.tsv"), encoding="utf-8").read().splitlines()[1:] if r.strip()][0]
    write(d, P + "P2Good.lean", MOD + "-- Generated by p2facts (tools/card-gen/p2facts.py) -- do not edit\n-- image sha256: " + pin + "\ndef ccP2 : Nat := 0x5ab0a0\n")   # pinned, but no output of a generator
    write(d, P + "P2Late.lean", MOD + "def ccPad1 : Nat := 1\ndef ccPad2 : Nat := 2\ndef ccPad3 : Nat := 3\ndef ccPad4 : Nat := 4\n" + "-- Generated by p2facts (tools/card-gen/p2facts.py) -- do not edit\n-- image sha256: " + pin + "\ndef ccP2l : Nat := 0x5ab0a0\n")   # marker below line 6: scanned
    write(d, P + "P2Bad.lean", MOD + "-- Generated by p2facts (tools/card-gen/p2facts.py) -- do not edit\n-- image sha256: " + "ab" * 32 + "\ndef ccP2b : Nat := 0x5ab0a0\n")   # unpinned: BAD
    as_repository(d)               # C-const wants a git worktree; the plants below come after it
    append(d, "tools/premises.tsv", "D-CCR2\tdeployment\t-\tup 0x5AB0C0 cap 0X5ab0c0 dec 5943488 tag {const:0x5ab0c0} "
           "bare 5ab0c0\tsve-v\t-\t-\tos-deployment\nD-CCWORD\tdeployment\t-\ta decade of 2026-12-17 runs\tsve-v\t-\t-\tos-deployment\n")
    append(d, "tools/premises.tsv", "D-CCPLANT\tdeployment\t-\tseal at 0x5ab0c0 and @facts:CcPlant.ccSealOff "
           "and @facts:CcPlant.nope\tsve-v\t-\t-\tprogram\n")
    write(d, "tools/facts/ccplant.tsv", "sha\t" + "ab" * 32 + "\tSHA\t\nccSealOff\t0x5ab0c0\tSYM\tx\n"
          "ccSmall\t0x8\tSYM\ty\nfilterDefault\t0x80000000\tABI\tSECCOMP_RET_KILL_PROCESS\nfilterArch\t0x5ab0c0\tABI\tbogus\nccAbiX\t0x90000000\tABI\tunlisted\n")
    write(d, "tools/facts/witness-states.tsv", "sha\ttag\n" + "ab" * 32 + "\t1\n")   # not a facts table: skipped
    write(d, "tools/facts/signer2.tsv", "name\tvalue\tkind\tderivation\nccSealOff2\t0x5ab0c0\tSYM\tx\n")   # no sha row: BAD
    write(d, "tools/facts/ccbad.tsv", "imageSha256\t" + "ab" * 32 + "\tSHA\t\nccSealOff\tzz\tCOUNT\tx\n")
    relock_test(d)                 # beyond the lock: an unlocked input stops the replay before any rule
    rc, out = gates(d, "C-const")
    want = [
        G + "Generic.lean:3: image constant 0x5ab0a0 (= ",
        "Generic must take it as a parameter",
        P + "Dec.lean:3: image constant 5943456 ", P + "Wide.lean:3: image constant 0x5ab0a0#64 ",
        P + "Under.lean:3: image constant 0x5a_b0a0 ",
        P + "UseFacts.lean:3: image constant 0x5ab0c0 (= facts ",
        P + "UseData.lean:3: image constant 0x5ab0e0 (= facts data ccCard)",
        "CertiFFI/Programs/CcPlant/Facts.lean: program-facts module names image ['" + "ab" * 32 + "']",
        "CertiFFI/Programs/CcPlant/Data.lean: generated program-facts data does not name an image pinned",
        P + "P2Bad.lean: generated p2facts data does not name exactly one image pinned",
        P + "P2Late.lean:9: image constant 0x5ab0a0 ",
        # D2562: a marker exempts nothing, also not one that names a pinned image; only the exact replay of a generator does
        P + "P2Good.lean: generated marker without verified output", P + "P2Good.lean:5: image constant 0x5ab0a0 ",
        P + "P2Bad.lean:5: image constant 0x5ab0a0 ",
        "D-CCPLANT: image address 0x5ab0c0 (= facts ",
        "D-CCPLANT: @facts:CcPlant.nope is not a def of a program-facts module",
        "tools/facts/ccplant.tsv:3: row 'ccSmall",
        "value does not parse as kind COUNT",
        "tools/facts/signer2.tsv: no SHA-kind imageSha256 row",
        "ABI row filterArch = 0x5ab0c0 lies inside the image span",
        "ABI row ccAbiX is not in FACTS_ABI_NAMES",
        P + "Upper.lean:3: image constant 0x5AB0A0 ", P + "Cap.lean:3: image constant 0X5ab0a0 ",
        P + "OfNat.lean:3: image constant 5943456 ",
        P + "A2W/SealWitness.lean:3: image constant 0x5ab0c0 (= facts ",
        "D-CCR2: image address 0x5AB0C0 ", "D-CCR2: image address 0X5ab0c0 ", "D-CCR2: image address 5943488 ",
        "D-CCR2: image address 0x5ab0c0 (= facts ", "D-CCR2: image address 5ab0c0 "]
    lost = [w for w in want if w not in out]
    ok = rc != 0 and "C-const: FAIL" in out and not lost
    print(f"{'PASS' if ok else 'MISS'} cconst: C-const reports each of the {len(want)} plants")
    if not ok:
        FAILS.append(f"cconst/C-const: not reported: {lost}; got:\n{out}")
    quiet = [x for x in ("Comment.lean", "Word.lean", "Small.lean", "ListWord.lean", "ccplant.tsv:2",
                         "@facts:CcPlant.ccSealOff is not", "D-CCWORD", "witness-states", "AbiUse.lean", "row filterDefault", "CcWitnessSynth") if x in out]
    print(f"{'PASS' if not quiet else 'MISS'} cconst: comments, card words, small values, data-list words, good refs not reported")
    if quiet:
        FAILS.append(f"cconst: reported {quiet}:\n{out}")
    t = open(os.path.join(d, "tools", "images.tsv"), encoding="utf-8").read().splitlines()
    t = [t[0]] + [r.split("\t")[0] + "\t" + os.path.join(d, "lean-toolchain") for r in t[1:]]
    write(d, "tools/images.tsv", "\n".join(t) + "\n")
    relock_test(d)
    expect_fail("cconst", d, "C-const", ["lean-toolchain has sha256", "not the pinned"])

if scenario("regen"):
    # The offline replay suite exercises the current recipe and the source lock.
    subprocess.run([sys.executable, "-I", os.path.join(ROOT, "tools", "test_regen.py")],
                   cwd=ROOT, check=True)

if scenario("zombie"):   # D2315: an import of an IsaWitness module deleted at the pinned rev FAILs G-dep
    d = copy("zombie-bad", lib=None)
    write(d, "CertiFFI/Programs/Signer/Function/Card/ZombieImport.lean",
          "module\n\npublic import IsaWitness.Base.Lint\n\nnamespace CertiFFI.Programs.Signer.Function.Card.ZombieImport\n"
          "end CertiFFI.Programs.Signer.Function.Card.ZombieImport\n")
    expect_fail("zombie", d, "G-dep", ["imports IsaWitness.Base.Lint, which has no source at the pinned IsaWitness"])
    d = copy("zombie-osw", lib=None)   # reviewer-2 MED-1: a deleted OSWitness module (OSW store outputs can be stale too)
    write(d, "CertiFFI/Programs/Signer/Function/Card/ZombieImport.lean",
          "module\n\npublic import OSWitness.Contract.AllLaws\n\nnamespace CertiFFI.Programs.Signer.Function.Card.ZombieImport\n"
          "end CertiFFI.Programs.Signer.Function.Card.ZombieImport\n")
    expect_fail("zombie", d, "G-dep", ["imports OSWitness.Contract.AllLaws, which has no source at the pinned OSWitness"])
    d = copy("zombie-ok", lib=None)   # a live isaw module passes
    write(d, "CertiFFI/Programs/Signer/Function/Card/ZombieImport.lean",
          "module\n\npublic import IsaWitness.Cycle.Interface.Outcome\n\n"
          "namespace CertiFFI.Programs.Signer.Function.Card.ZombieImport\nend CertiFFI.Programs.Signer.Function.Card.ZombieImport\n")
    expect_ok("zombie", d, "G-dep")

if scenario("closureb"):   # reviewer-2 LOW (9ae6b178): closure_b's incremental noreturn invalidation == --full-recheck
    cb = os.path.join(ROOT, "tools", "evidence", "s34b", "closure_b.py")
    want = [l.split("\t")[1] for l in open(os.path.join(ROOT, "tools", "facts", "signer.tsv")).read().splitlines()
            if l.startswith("sha\t")][0]
    img = [os.path.expanduser(l.split("\t")[1].replace("@inputs/", "~/.cache/certiffi-inputs/")) for l in open(os.path.join(ROOT, "tools", "images.tsv")).read().splitlines()[1:]
           if l.split("\t")[0] == want]
    if not img or hashlib.sha256(open(img[0], "rb").read()).hexdigest() != want:
        FAILS.append(f"closureb: pinned signer image {want[:8]} not found / hash mismatch via tools/images.tsv")
    else:
        def cbrun(script, *extra):
            return subprocess.run([sys.executable, "-I", owned(script), img[0], "v1_seal", "--resolve-indirect", "--prune-noreturn", *extra],
                                  capture_output=True, text=True, check=True).stdout
        inc, full = cbrun(cb), cbrun(cb, "--full-recheck")
        ok = inc == full
        print(f"{'PASS' if ok else 'MISS'} closureb: incremental == --full-recheck on v1_seal")
        if not ok: FAILS.append("closureb: incremental invalidation output differs from --full-recheck (stale check() cache)")
        # negative control: with the invalidation disabled the cache goes stale and the comparison must see it
        src = open(cb).read()
        # (sve-v 00:22Z) disabling the invalidation alone is NOT a reliable plant: whether a stale entry survives
        # depends on the order check() first meets each function. The plant also warms the cache for the whole tree
        # before the derivation, so every caller of a derived noreturn function (v1_seal on d69f2a75) is stale.
        if src.count("            del CHK[f]\n") != 1 or src.count("\nif PRUNE:") != 1:
            FAILS.append("closureb: control plant sites ('del CHK[f]', 'if PRUNE:') not found exactly once")
        else:
            plant = os.path.join(BASE, "closure_b_plant.py")
            open(plant, "w").write(src.replace("            del CHK[f]\n", "            pass\n").replace(
                "\nif PRUNE:", "\nfor _r in roots:   # PLANT: warm the cache before the derivation\n"
                "    for _f in sorted(closure(_r, False)[0]):\n        if code.get(_f): chk(_f)\nif PRUNE:", 1))
            pl = cbrun(plant)
            caught = pl != cbrun(plant, "--full-recheck") and pl != full
            print(f"{'PASS' if caught else 'MISS'} closureb: control (invalidation disabled + warm cache) differs from --full-recheck")
            if not caught: FAILS.append("closureb: the control with invalidation disabled was not detected")
        # reviewer-2 LOW-1: a derivation that exhausts its round cap must fail loudly (v1_seal needs 2 rounds; cap it at 1)
        if src.count("range(1, 7)") != 1:
            FAILS.append("closureb: round-cap plant site 'range(1, 7)' not found exactly once")
        else:
            capped = os.path.join(BASE, "closure_b_cap1.py")
            open(capped, "w").write(src.replace("range(1, 7)", "range(1, 2)"))
            r = subprocess.run([sys.executable, "-I", capped, img[0], "v1_seal", "--resolve-indirect", "--prune-noreturn"],
                               capture_output=True, text=True)
            loud = r.returncode != 0 and "did not reach a fixpoint" in r.stderr
            print(f"{'PASS' if loud else 'MISS'} closureb: a capped-out derivation (cap 1) exits non-zero")
            if not loud: FAILS.append("closureb: the capped-out derivation did not fail")

if scenario("constraint"):   # C-constraint (Doug D2306/D2307): the deployment-constraint registry gate
    def ccopy(name):   # light copy: C-constraint and G-lock run no Lean
        d = os.path.join(BASE, name)
        own_rmtree(d)
        os.makedirs(d)
        tracked_copy(d); os.makedirs(os.path.join(d, ".lake")); os.symlink(os.path.join(ROOT, ".lake", "packages"), os.path.join(d, ".lake", "packages"))
        return d
    def cedit(d, rel, f):
        p = os.path.join(d, rel)
        t = f(open(p, encoding="utf-8").read())
        open(p, "w", encoding="utf-8").write(t)
    def unrow(d, rel):
        lk = open(os.path.join(d, "tools/lock.tsv"), encoding="utf-8").read().splitlines(True)
        assert sum(l.startswith(f"file\t{rel}\t") for l in lk) == 1, f"relock added no row for {rel}"
        write(d, "tools/lock.tsv", "".join(l for l in lk if not l.startswith(f"file\t{rel}\t")))
    d = ccopy("constraint-clean")
    expect_ok("constraint", d, "C-constraint")
    expect_ok("constraint", d, "G-lock")
    # boss D2473 / reviewer-2: G-lock fails closed on the executed-script closure, today an inventory of all scripts of
    # tools/ and of the owner checks. relock adds the row of a new script by itself, so that it shows in lock.tsv; a
    # lock.tsv from which that row is gone again must be refused, and the refusal names the script.
    # The planted names are built from variables: test-gates.py is itself in the closure, so a quoted literal of a
    # planted path here would put it in the closure via test-gates.py and the plant would not test the edge.
    PH, PS = "planthelper", "plantscript"
    SC = "CertiFFI/Programs/Signer/Checks/card-gen"
    d = ccopy("glock-closure-import")   # a locked generator gains a same-directory import
    cedit(d, f"{SC}/factsderive.py", lambda x: x + f"\nimport {PH}\n")
    write(d, f"{SC}/{PH}.py", "X = 1\n")
    relock_test(d)
    unrow(d, f"{SC}/{PH}.py")
    expect_fail("constraint", d, "G-lock", [f"{SC}/{PH}.py: in the executed-script closure (via tool or owner inventory) but not locked"])
    d = ccopy("glock-closure-path")   # a locked check starts running a new script by path
    q = '"'
    cedit(d, "tools/fetch-inputs.py",
          lambda x: x + f"\n_PLANT = os.path.join({q}plantdir{q}, {q}{PS}.py{q})\n")
    write(d, f"tools/plantdir/{PS}.py", "print(1)\n")
    relock_test(d)
    unrow(d, f"tools/plantdir/{PS}.py")
    expect_fail("constraint", d, "G-lock", [f"tools/plantdir/{PS}.py: in the executed-script closure (via tool or owner inventory) but not locked"])
    PX = "plantshell"   # reviewer-2 MED-1: a locked SHELL script names a new helper unquoted, "$R/tools/..."
    d = ccopy("glock-closure-shell")
    cedit(d, "tools/test-hook-cache.sh",
          lambda x: x + f'\npython3 -I "$R/tools/{PX}.py" || true\n')
    write(d, f"tools/{PX}.py", "print(1)\n")
    relock_test(d)
    unrow(d, f"tools/{PX}.py")
    expect_fail("constraint", d, "G-lock", [f"tools/{PX}.py: in the executed-script closure (via tool or owner inventory) but not locked"])
    d = ccopy("glock-closure-genkind")   # reviewer-2 MED-2: a regen.tsv generator kind the closure does not know
    cedit(d, "tools/regen.tsv", lambda x: x + "newkind\ttools/relock.py\n")
    r = subprocess.run([sys.executable, "-I", os.path.join(d, "tools", "relock.py"), "--root", d], capture_output=True, text=True)
    print(f"{'PASS' if r.returncode else 'MISS'} constraint: relock refuses an unknown generator kind")
    if not r.returncode: FAILS.append("constraint: relock took a generator kind that nothing knows")
    expect_fail("constraint", d, "G-lock", ["tools/regen.tsv: hash differs from lock.tsv", "unregistered manifest in tools/regen.tsv"])
    d = ccopy("constraint-dup")   # a duplicated registry row
    cedit(d, "tools/program-gates.tsv", lambda x: x + x.splitlines(True)[-1])
    rc, out = _gates(d, "G-lock")   # the record as edited, its digest in records.tsv as before
    ok = rc != 0 and "G-lock: FAIL" in out and "program-gates.tsv" in out
    print(f"{'PASS' if ok else 'MISS'} constraint: G-lock fails on an edited record")
    if not ok: FAILS.append(f"constraint: G-lock let an edited record pass:\n{out}")
    # the same with a right lock row: only the old digest in records.tsv is left to refuse it, and G-lock does not read that
    subprocess.run([sys.executable, "-I", os.path.join(d, "tools", "relock.py"), "--root", d], check=True)
    rc, out = _gates(d, "C-constraint")
    ok = rc != 0 and "C-constraint: FAIL" in out and "wrong digest program-gates.tsv" in out
    print(f"{'PASS' if ok else 'MISS'} constraint: C-constraint fails on a record whose digest in records.tsv is old")
    if not ok: FAILS.append(f"constraint: C-constraint let a record with an old digest pass:\n{out}")
    relock_test(d)
    expect_fail("constraint", d, "C-constraint", ["duplicate program-gates.tsv key"])
    d = ccopy("constraint-toothless")
    cedit(d, "tools/program-gates/MEMLOCK/linux.py",
          lambda x: x.replace("    main()\n    except SystemExit:", "    print('VERDICT PASS'); sys.exit(0)\n    except SystemExit:", 1))
    relock_test(d)
    expect_fail("constraint", d, "C-constraint", ["MEMLOCK: plant"])
    d = ccopy("constraint-nochecker")
    os.remove(os.path.join(d, "tools", "deploy_library.py"))
    expect_fail("constraint", d, "C-constraint", ["deploy_library.py"])
    d = ccopy("constraint-cited-unrequired")
    cedit(d, "tools/program-gates.tsv", lambda x: x.replace("cited:D-R1-MLOCK","cited:D-NOPTRACE"))
    relock_test(d)
    expect_fail("constraint", d, "C-constraint", ["MEMLOCK: status cited:D-NOPTRACE must name its row column"])

# Doug D2464 K4 (D2466, runtime-arch decisions 06:28Z/06:29Z): C-imgbind on synthetic tables (images A, B)
if scenario("imgbind"):
    d = os.path.join(BASE, "imgbind")   # light copy (C-imgbind runs no Lean), its own git repository
    own_rmtree(d)
    os.makedirs(d)
    shutil.copytree(os.path.join(ROOT, "tools"), os.path.join(d, "tools"))
    package_link(d)
    for x in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
        shutil.copy(os.path.join(ROOT, x), d)
    os.makedirs(os.path.join(d, "CertiFFI"))
    open(os.path.join(d, "CertiFFI", "Placeholder.lean"), "w").write("-- test-gates imgbind scenario\n")
    _im = [r.split("\t") for r in open(os.path.join(ROOT, "tools", "images.tsv"), encoding="utf-8").read().splitlines()[1:]]
    IA, IAP = next((r[0], r[1]) for r in _im if r[0].startswith("d69f2a75"))   # the claim image: v2
    IB, IBP = next((r[0], r[1]) for r in _im if r[0].startswith("07fea54d"))   # the stale image: v1
    A8, B8 = IA[:8], IB[:8]
    write(d, "tools/images.tsv", f"elf_sha256\tpath\n{IA}\t{IAP}\n{IB}\t{IBP}\n")
    write(d, "tools/programs.tsv", f"program\telf_sha256\tsymbol_prefix\npa\t{IA}\tp_\npb\t{IB}\tp_\n")
    write(d, "tools/evidence/ib/pinb.sh", f"#!/bin/sh\n# runs the image {IB[:16]}\n")
    write(d, "tools/evidence/ib/pina.sh", f"#!/bin/sh\n# runs the image {IA[:16]}\n")
    write(d, "tools/evidence/ib/plain.sh", "#!/bin/sh\n# image-independent\n")
    write(d, "tools/evidence/ib/x/dup.sh", f"#!/bin/sh\n# {IA[:16]}\n")
    write(d, "tools/program-gates/ib/dup.sh", f"#!/bin/sh\n# {IA[:16]}\n")
    sh = lambda rel: hashlib.sha256(open(os.path.join(d, rel), "rb").read()).hexdigest()[:8]
    rows = {   # id -> (evidence, expected: None = no finding, else a needle)
        "D-BADMENT": ("Measured at bbbbbbbb before the move.", "D-BADMENT (premise of cA, image aaaaaaaa): its evidence names image bbbbbbbb"),
        "D-MARKED": ("historical: (v1 bbbbbbbb; boss D2466) the dated records stay. Now on aaaaaaaa.", None),
        "D-NEXTSENT": ("historical: the old run. Then bbbbbbbb again.", "D-NEXTSENT (premise of cA, image aaaaaaaa): its evidence names image bbbbbbbb"),
        "D-PATH": ("records in linuxmap/v1-bbbbbbbb/x.txt", "D-PATH (premise of cA, image aaaaaaaa): its evidence names image bbbbbbbb"),
        "D-PINB": (f"ran tools/evidence/ib/pinb.sh (sha256 {sh('tools/evidence/ib/pinb.sh')}) on aaaaaaaa.",
                   "D-PINB (premise of cA): procedure tools/evidence/ib/pinb.sh pins image bbbbbbbb, not the claim image aaaaaaaa"),
        "D-NOREC": ("ran pina.sh.", f"D-NOREC: evidence names the image-pinning procedure tools/evidence/ib/pina.sh but does not record its sha256 {sh('tools/evidence/ib/pina.sh')} or the image sha aaaaaaaa"),
        "D-REC": (f"ran pina.sh (sha256 {sh('tools/evidence/ib/pina.sh')}) and tools/evidence/ib/pina.sh on aaaaaaaa.", None),
        "D-HISTSCRIPT": ("historical: (v1) ran pinb.sh on the old image.", None),
        "D-AMB": ("ran dup.sh.", "INFO D-AMB: procedure name dup.sh is ambiguous"),
        "D-PLAIN": ("ran plain.sh.", None),
        "D-TOP": ("see D-DEEP.", None),
        "D-DEEP": ("at bbbbbbbb.", "D-DEEP (premise of cA, image aaaaaaaa): its evidence names image bbbbbbbb"),
        "D-SUSP": ("at bbbbbbbb.", "INFO D-SUSP (in no claim's premise set): its evidence names image bbbbbbbb"),
        "D-OUTOK": ("historical: at bbbbbbbb.", None),
    }
    rows = {k: (e.replace("bbbbbbbb", B8).replace("aaaaaaaa", A8), n and n.replace("bbbbbbbb", B8).replace("aaaaaaaa", A8))
            for k, (e, n) in rows.items()}
    # K4 scope extension (reviewer-2 MED-1, runtime-arch 06:32Z/06:43Z): tracked *.lean/*.py/*.sh/docs files
    _sg = importlib.util.spec_from_file_location("tg_gates", os.path.join(d, "tools", "gates.py"))
    _gm = importlib.util.module_from_spec(_sg); _argv = sys.argv; sys.argv = ["gates.py"]
    try:
        _sg.loader.exec_module(_gm)
    finally:
        sys.argv = _argv
    _cur = set(_gm.elf_constants(os.path.expanduser(IAP)))
    LIT = max(k for k in _gm.elf_constants(os.path.expanduser(IBP)) if k >= _gm.CONST_MIN and k not in _cur)
    write(d, "docs/ib.md", f"Measured at {B8} first.\n\nhistorical: (v1 {B8}; boss D2466) the records stay.\n\n"
          f"historical: the old run.\n\nThen at {B8} again.\n")
    write(d, "tools/ib/a.py", f'"""Tool.\n\nhistorical: (v1 {B8}) built for the old image."""\n'
          f"# runs at {B8} now\nIMG = \"{B8}\"\n")
    write(d, "tools/ib/bad.py", f"def broken(:\n    return '{B8}'\n")
    # reviewer-2 06:55Z: the v1 build name and v1-only named constants, same prose/code rules. The plant values are
    # derived from the images here (factsloc, the golden expect table), never written as literals (A6-PINMAP)
    _ex = {}
    exec(open(os.path.join(d, "tools", "card-gen", "golden", "signer_named.py")).read(), _ex)
    _sc, _sp = _gm._stale_named_constants(d, [IB], [IA], {IA: IAP, IB: IBP})
    VA = next(x for x, w in sorted(_sc.items()) if w.startswith("isCanonicalOff of"))    # v1 isCanonical entry
    VB = _ex["expect"]["got.dataSlot"][IB[:8]]                                            # a v1 .got word
    VS = next(e[IB[:8]] for e in _ex["expect"].values() if e[IB[:8]] == e[IA[:8]])       # both images have it
    write(d, "tools/ib/v.py", f'"""Seal at {VA:#x} then.\n\nhistorical: (v1) at 0x{VA:X} and signer-1657-p2.\n"""\n'
          f"X = 0x00{VB:x}\nY = {VS:#x}\n")
    write(d, "docs/ib2.md", "Built as signer-1657-p2 once.\n")
    # runtime-arch R2: a sentence wrapping over consecutive comment lines keeps its marker; a new sentence does not
    write(d, "tools/ib/w.py", f"# historical: (v1) the old card sat\n# at {VA:#x} on that build.\n# The card is at\n"
          f"# {VA:#x} now.\nZ = 1\n")
    write(d, "tools/ib/w.sh", f"#!/bin/sh\n# historical: (v1) the old card sat\n  # at {VA:#x} on that build.\nexit 0\n")
    write(d, "CertiFFI/Ib/W.lean", f"-- historical: (v1) the old card sat\n-- at {VA:#x} on that build.\ndef ibW : Nat := 1\n")
    # runtime-arch R1: a v1 locator value that is also a v2 ELF symbol (v1 __aarch64_ldadd4_acq_rel == v2
    # __aarch64_ldclr8_relax) is not stale-only, even in code
    import importlib.util as _ilu
    _fs = _ilu.spec_from_file_location("tg_factsloc", os.path.join(d, "tools", "card-gen", "factsloc.py"))
    _fl = _ilu.module_from_spec(_fs); _fs.loader.exec_module(_fl)
    VC = _fl.resolve(_fl.Img(os.path.expanduser(IBP)), ("sym", "__aarch64_ldadd4_acq_rel"))
    _ce = _gm.elf_constants(os.path.expanduser(IAP))
    write(d, "tools/ib/coll.py", f"T = [{VC:#x}]\n")
    write(d, "tools/ib/b.sh", f"#!/bin/sh\n# historical: (v1 {B8}) old.\n# runs {B8}\nIMG={B8}\n")
    write(d, "tools/ib/c.sh", f"#!/bin/sh\n# runs at {B8}\nIMG={B8}\n")      # allowlisted unrun: code spared, prose not
    write(d, "tools/ib/g.py", f'"""Spec at {B8}."""\n# fixed at {B8}\nIMG = "{B8}"\n')   # golden: whole file
    write(d, "tools/ib/run1.sh", f"#!/bin/sh\nIMG={B8}\n")                    # allowlisted unrun, but gates.py names it
    append(d, "tools/gates.py", "\n# test-gates imgbind plant: tools/ib/run1.sh\n")
    write(d, "tools/ib/run2.sh", f"#!/bin/sh\nIMG={B8}\n")                    # allowlisted unrun, but run.py names it
    append(d, "tools/evidence/check/run.py", "\n# test-gates imgbind plant: tools/ib/run2.sh\n")
    write(d, "CertiFFI/Ib/L.lean", f"-- historical: (v1 {B8}) the old image.\n-- at {B8} now\n"
          f"def ibS : String := \"{B8}\"\ndef ibLit : Nat := {LIT:#x}\n")
    write(d, "CertiFFI/Ib/LitOk.lean", f"def ibLitOk : Nat := {LIT:#x}\n")    # allowlisted, golden
    write(d, "tools/imgbind-allow.tsv", "path\treason\tguard\ntools/ib/c.sh\tnot run by any gate\tunrun\n"
          "tools/ib/run1.sh\tclaims unrun\tunrun\ntools/ib/run2.sh\tclaims unrun\tunrun\nCertiFFI/Ib/LitOk.lean\tgolden v1 table\tgolden\n"
          "tools/ib/gone.sh\tdeleted\tunrun\nCertiFFI/Ib/Nc.lean\tnot cited\tnoclosure\n"
          "tools/ib/a.py\t\tgolden\n" "tools/ib/g.py\tgolden v1 spec\tgolden\n")
    write(d, "CertiFFI/Ib/Nc.lean", "def ibNc : Nat := 1\n")
    write(d, "tools/premises.tsv", "id\tkind\tconstant\tstatement\towner\tevidence\tverdict\tlevel\n" + "".join(
        f"{k}\tdeployment-premise\t-\tthe {k} premise.\ttest\t{e}\tok\tos-deployment\n" for k, (e, _) in rows.items()))
    direct = ",".join(k for k in rows if k not in ("D-DEEP", "D-SUSP", "D-OUTOK"))
    write(d, "tools/claims.tsv", "theorem\tstatement\tprogram\tpremises\tnote\tstatus\twitness\tunexercised\n"
          f"X.cA\tShape\tpa\t{direct}\ttest\tPROVED\t-\t-\nX.cS\tShape\tpa\tD-SUSP\ttest\tSUSPENDED\t-\t-\n"
          "X.cU\tShape\tnope\t-\ttest\tOPEN\t-\t-\n")
    subprocess.run(["git", "init", "-q", d], check=True)
    subprocess.run(["git", "-C", d, "add", "-A"], check=True)
    def iexpect(what, ok, detail):
        print(f"{'PASS' if ok else 'MISS'} imgbind: {what}")
        if not ok:
            FAILS.append(f"imgbind: {what}:\n{detail}")
    rc, out = gates(d, "C-imgbind")
    _need = [f"docs/ib.md:1: names the stale image {B8} with no 'historical:'",
             f"docs/ib.md:7: names the stale image {B8} with no 'historical:'",
             f"tools/ib/a.py:4: names the stale image {B8} with no 'historical:'",
             f"tools/ib/a.py:5: names the stale image {B8} in code",
             "tools/ib/bad.py: does not parse as Python",
             f"tools/ib/b.sh:3: names the stale image {B8} with no 'historical:'",
             f"tools/ib/b.sh:4: names the stale image {B8} in code",
             f"CertiFFI/Ib/L.lean:2: names the stale image {B8} with no 'historical:'",
             f"CertiFFI/Ib/L.lean:3: names the stale image {B8} in code",
             f"CertiFFI/Ib/L.lean:4: {LIT:#x} is a constant of a stale image",
             "tools/imgbind-allow.tsv: tools/ib/run1.sh is guarded 'unrun' but tools/gates.py",
             "tools/imgbind-allow.tsv: tools/ib/run2.sh is guarded 'unrun' but tools/gates.py or tools/evidence/check/run.py",
             "tools/imgbind-allow.tsv: tools/ib/gone.sh is not a git-tracked",
             "tools/imgbind-allow.tsv: bad row 'tools/ib/a.py",
             "tools/imgbind-allow.tsv: CertiFFI/Ib/Nc.lean: noclosure cannot be checked",
             f"tools/ib/c.sh:2: names the stale image {B8} with no 'historical:'",
             f"tools/ib/v.py:1: names {VA:#x}, a constant only the stale image has (isCanonicalOff of",
             f"tools/ib/v.py:5: names {VB:#x}, a constant only the stale image has (got.dataSlot of",
             "docs/ib2.md:1: names the stale image's build name signer-1657-p2",
             f"tools/ib/w.py:4: names {VA:#x}, a constant only the stale image has"]
    iexpect("C-imgbind file scan: prose without the marker, code, unparsable .py, stale literal, guard plants FAIL",
            all(n in out for n in _need), "missing: " + str([n for n in _need if n not in out]) + "\n" + out[-2500:])
    _spare = ["docs/ib.md:3:", "tools/ib/a.py:1:", "tools/ib/a.py:3:", "tools/ib/b.sh:2:",
              "tools/ib/c.sh:3:", "tools/ib/g.py", "tools/ib/v.py:3:", "tools/ib/v.py:6:", "tools/ib/w.py:2:",
              "tools/ib/w.sh", "CertiFFI/Ib/W.lean", "tools/ib/coll.py", "CertiFFI/Ib/L.lean:1:", "CertiFFI/Ib/LitOk.lean:"]
    iexpect("C-imgbind file scan spares marked prose, allowlisted code/literals and a golden file's prose",
            not [x for x in _spare if re.search(r"^  " + re.escape(x), out, re.M)],
            str([x for x in _spare if re.search(r"^  " + re.escape(x), out, re.M)]) + "\n" + out[-2500:])
    # runtime-arch 07:30Z non-vacuity: every signer_named.py expect value whose v1 differs from v2 is v1-only
    _want = {e[IB[:8]] for e in _ex["expect"].values() if e[IB[:8]] != e[IA[:8]]}
    iexpect("R1 witness: the v1 value that is also a v2 ELF symbol exists and is not stale-only",
            VC in _ce and VC not in _sc, f"{VC:#x} in v2 ELF: {VC in _ce}; flagged: {VC in _sc}")
    iexpect("the stale-only constant set holds every expect value that differs between the images (and none equal)",
            len(_want) >= 9 and _want <= set(_sc) and not _sp
            and not {e[IB[:8]] for e in _ex["expect"].values() if e[IB[:8]] == e[IA[:8]]} & set(_sc),
            f"{len(_sc)} values; missing {sorted(hex(x) for x in _want - set(_sc))}; problems {_sp}")
    rc2, out2 = gates(d, "C-imgbind", "--no-semantic")
    iexpect("C-imgbind under --no-semantic: noclosure is INFO unverified, not a pass and not BAD",
            "INFO tools/imgbind-allow.tsv: CertiFFI/Ib/Nc.lean: noclosure unverified" in out2
            and "Nc.lean: noclosure cannot be checked" not in out2, out2[-1500:])
    iexpect("C-imgbind fails with every planted finding",
           rc != 0 and all(n in out for _, n in rows.values() if n) and "X.cU: program 'nope'" in out, out[-1500:])
    bad = [k for k, (_, n) in rows.items() if n is None and re.search(rf"^  (INFO )?{k}\b", out, re.M)]
    iexpect("C-imgbind reports an unbound row's stale-image mention as INFO only (never BAD)",
            not re.search(r"^  D-SUSP\b", out, re.M), out[-800:])
    iexpect("C-imgbind spares the marked, recorded, historical-script, image-free and non-citable rows",
           not bad, f"flagged: {bad}\n{out[-1500:]}")
    iexpect("C-imgbind reports a procedure named twice (path and bare name) once",
           out.count("D-REC") == 0 and out.count("D-NOREC: evidence names") == 1, out[-800:])

# Doug D2868: C-imgbind skips C-regen-verified generated outputs (regen.tsv), still flags tracked files and
# unverified/stale generated outputs.
if scenario("imgbind-regen"):
    dr = os.path.join(BASE, "imgbind-regen")
    own_rmtree(dr)
    os.makedirs(dr)
    ev = os.path.join(ROOT, "CertiFFI", "Programs", "Signer", "Evidence")
    shutil.copytree(os.path.join(ROOT, "tools"), os.path.join(dr, "tools"))
    package_link(dr)
    for x in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
        shutil.copy(os.path.join(ROOT, x), dr)
    shutil.copytree(ev, os.path.join(dr, "CertiFFI", "Programs", "Signer", "Evidence"))
    shutil.copytree(os.path.join(ROOT, "CertiFFI", "Programs", "Signer", "Inputs", "golden"),
                    os.path.join(dr, "CertiFFI", "Programs", "Signer", "Inputs", "golden"))
    shutil.copytree(os.path.join(ROOT, "CertiFFI", "Programs", "Signer", "Checks"),
                    os.path.join(dr, "CertiFFI", "Programs", "Signer", "Checks"))
    # Pick a stale-only constant via gates.elf_constants (present in stale image, absent in current image)
    _gm = __import__("runpy").run_path(os.path.join(ROOT, "tools", "gates.py"))
    _imgs = _gm["read_images"](ROOT)
    _cur = {r[0]: r[1] for r in _gm["read_programs"](ROOT)}["signer-v2"]
    _old = [h for h in _imgs if h != _cur][0]
    _cur_v = set(_gm["elf_constants"](os.path.expanduser(_imgs[_cur])))
    _old_v = set(_gm["elf_constants"](os.path.expanduser(_imgs[_old])))
    VA = min(v for v in _old_v - _cur_v if v >= (1 << 20))
    gen_rel = "CertiFFI/Programs/Signer/Function/TmpGen.lean"
    trk_rel = "CertiFFI/Programs/Signer/Function/TmpTracked.lean"
    gen_body = f"def gVal : Nat := {VA:#x}\n"
    gen_sha = hashlib.sha256(gen_body.encode()).hexdigest()
    write(dr, trk_rel, f"def tVal : Nat := {VA:#x}\n")
    write(dr, "CertiFFI/Programs/Signer/Checks/generate.py",
          "import pathlib, sys\n"
          f"out = pathlib.Path(sys.argv[-1]) / {gen_rel!r}\n"
          "out.parent.mkdir(parents=True, exist_ok=True)\n"
          f"out.write_text({gen_body!r})\n")
    write(dr, "CertiFFI/Programs/Signer/Inputs/recipe.json", f'{{"outputs": ["{gen_rel}"]}}\n')
    mf = f"generator\tpath\tsha256\nCertiFFI/Programs/Signer/Checks/generate.py\t{gen_rel}\t{gen_sha}\n"
    write(dr, "CertiFFI/Programs/Signer/Inputs/regen.tsv", mf)
    write(dr, "tools/regen.tsv", "sha256\n" + hashlib.sha256(b"Signer\0" + mf.encode()).hexdigest() + "\n")
    write(dr, ".gitignore", gen_rel + "\n")
    write(dr, "inputs.local", "--fx\t/dev/null\n")
    _lp = os.path.join(dr, "tools", "lock.tsv")
    _lkept = [l for l in open(_lp, encoding="utf-8").read().splitlines()
              if l.startswith(("kind\t", "frozen\t")) or os.path.isfile(os.path.join(dr, l.split("\t")[1]))]
    write(dr, "tools/lock.tsv", "\n".join(_lkept) + "\n")
    subprocess.run(["git", "-C", dr, "init", "-q"], check=True)
    subprocess.run(["git", "-C", dr, "add", ".gitignore", "tools", "lakefile.toml", "lake-manifest.json",
                    "lean-toolchain", "CertiFFI/Programs/Signer/Evidence", "CertiFFI/Programs/Signer/Checks",
                    "CertiFFI/Programs/Signer/Inputs", trk_rel], check=True)
    write(dr, gen_rel, gen_body)
    subprocess.run([sys.executable, "-I", os.path.join(dr, "tools", "relock.py"), "--root", dr], check=True)
    env_r = dict(os.environ, CF_REGEN_INPUTS=os.path.join(dr, "inputs.local"))
    def _run_ib():
        r = subprocess.run([sys.executable, "-I", os.path.join(dr, "tools", "gates.py"), "--root", dr,
                            "--only", "C-imgbind", "--release", "--no-semantic"],
                           capture_output=True, text=True, env=env_r)
        return r.returncode, r.stdout + r.stderr
    def rexpect(what, ok, detail):
        print(f"{'PASS' if ok else 'MISS'} imgbind-regen: {what}")
        if not ok:
            FAILS.append(f"imgbind-regen: {what}:\n{detail}")
    _, o_ok = _run_ib()
    rexpect("tracked file with stale-image literal still FAILs; verified regen output is skipped",
            f"{trk_rel}:1:" in o_ok and gen_rel not in o_ok,
            o_ok[-1500:])
    write(dr, gen_rel, gen_body + "-- stale edit\n")
    _, o_bad = _run_ib()
    rexpect("stale/tampered regen output is NOT skipped and FAILs C-imgbind",
            f"{trk_rel}:1:" in o_bad and f"{gen_rel}:1:" in o_bad,
            o_bad[-1500:])
    own_rmtree(dr)

# Doug D2464 K1 C-wkind and K3 C-fidelity (D2466): synthetic claims, ladder, stamps and rulings on a light copy
if scenario("ladder"):
    d = os.path.join(BASE, "ladder")   # light copy (no Lean); the model key reads the real model package
    own_rmtree(d)
    os.makedirs(os.path.join(d, ".lake"))
    shutil.copytree(os.path.join(ROOT, "tools"), os.path.join(d, "tools"))
    package_link(d)
    for x in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
        shutil.copy(os.path.join(ROOT, x), d)
    # a synthetic model package (the closure of ArmFull + Sail.AbstractRealRat, plus a file outside it)
    M = os.path.join(".lake", "packages", "IsaWitness", "model")
    write(d, f"{M}/ArmFull.lean", "import ArmFull.Fn.A\nnoncomputable def initialState : Nat := 0\n")
    write(d, f"{M}/ArmFull/Fn/A.lean", "noncomputable def a : Nat := 1\n")
    write(d, f"{M}/Sail/AbstractRealRat.lean", "def r : Nat := 2\n")
    write(d, f"{M}/Extra.lean", "def e : Nat := 3\n")
    _sg = importlib.util.spec_from_file_location("tg_gates_l", os.path.join(d, "tools", "gates.py"))
    _gm = importlib.util.module_from_spec(_sg); _argv = sys.argv; sys.argv = ["gates.py"]
    try:
        _sg.loader.exec_module(_gm)
    finally:
        sys.argv = _argv
    MK, SK = _gm.model_keys(d)
    _sc = _gm._stripcheck(d)
    _src, _ = _sc.closure(os.path.join(d, M), list(_gm.MODEL_ROOTS))
    _tok = {m: _sc.transform(m, x) for m, x in _src.items()}
    _tok["Sail.AbstractRealRat"] = _tok["Sail.AbstractRealRat"].replace(b"2", b"3")   # one token beyond the keyword
    TK = _sc.chash(_tok)
    CH, CH2 = "c" * 64, "d" * 64
    progs = {r.split("\t")[0]: r.split("\t")[1] for r in open(os.path.join(d, "tools", "programs.tsv"), encoding="utf-8").read().splitlines()[1:] if r}
    SIG = next(k for k in progs if k.startswith("signer"))
    IMG = progs[SIG]
    append(d, "tools/programs.tsv", f"tp\t{'e' * 64}\ttp_\n")
    cl = {   # claim: (program, status, witness, wkind)
        "lOkPend": (SIG, "PROVED", "w", "joint"), "lOkStamp": (SIG, "PROVED", "w", "joint"),
        "lNoRow": (SIG, "PROVED", "w", "joint"), "lImg": (SIG, "PROVED", "w", "recorded"),
        "lModel": (SIG, "PROVED", "w", "recorded"), "lPendExp": (SIG, "PROVED", "w", "recorded"),
        "lPendNo": (SIG, "PROVED", "w", "recorded"), "lFail": (SIG, "PROVED", "w", "recorded"),
        "lUnsigned": (SIG, "PROVED", "w", "recorded"), "lMis": (SIG, "PROVED", "w", "recorded"),
        "lAuditOpen": (SIG, "PROVED", "w", "recorded"), "lAuditNaSig": (SIG, "PROVED", "w", "recorded"),
        "lTpNa": ("tp", "OPEN", "w", "replay"), "lSusp": (SIG, "SUSPENDED", "w", "joint"),
        "lBogus": (SIG, "PROVED", "w", "bogus"), "lNoWit": (SIG, "PROVED", "-", "joint"),
        "lRecNoRow": (SIG, "PROVED", "w", "recorded"),
        "lNoStrip": (SIG, "PROVED", "w", "recorded"), "lTok": (SIG, "PROVED", "w", "recorded"),
    }
    write(d, "tools/claims.tsv", "theorem\tstatement\tprogram\tpremises\tnote\tstatus\twitness\tunexercised\twkind\n" +
          "".join(f"X.{k}\tShape\t{pg}\t-\tplant\t{st}\t{w}\t-\t{wk}\n" for k, (pg, st, w, wk) in cl.items()))
    write(d, "tools/rulings.tsv", "id\tby\tdate\tscope\tnote\texpires\nD9100\tDoug\t2026-12-18\tX\tplant\t2099-12-31\n"
          "D9101\tDoug\t2020-01-01\tX\tplant\t2020-01-02\nD9102\tDoug\t2026-12-18\tX\tplant\n")
    write(d, "tools/fidelity/t0-plant.txt", "T0 plant record\n")
    # boss D2481 (reviewer-2): a stamp is bound to the signer's bus verdict (tools/fidelity/verdicts/<id>.md, the
    # verbatim bus message): the verdict must be from the signer and state the stamp id, its 5 hashes and the sha256
    # of each audit record a ladder row pairs with it.
    write(d, "tools/fidelity/t0-other.txt", "another T0 record\n")
    _h0 = hashlib.sha256(b"T0 plant record\n").hexdigest()
    V = lambda n: f"20261218T1200{n:02d}.000000Z-abcd"
    _recs = []
    def _verd(vid, frm, sids, hs, audit=_h0, word="PASS", rec=True, recsha=None):
        txt = (f"id: {vid}\nfrom: {frm}\nto: role:boss\nsubject: plant\ncreated: 2026-12-18T12:00:00Z\n\n"
               f"SIGNED VERDICT for {', '.join(sids)}: {word}. " + " ".join(hs)
               + (f" audit sha256 {audit}" if audit else "") + "\n")
        write(d, f"tools/fidelity/verdicts/{vid}.md", txt)
        if rec:
            _recs.append(f"{vid}\t{recsha or hashlib.sha256(txt.encode()).hexdigest()}\t{frm}\tsve-c-8557\t2026-12-18\n")
    _verd(V(1), "reviewer-2-b0ef", ["S-OK", "S-FAIL", "S-UNS", "S-NOSTRIP", "S-TOK", "S-TP"],
          [MK, CH, IMG, SK, TK, "e" * 64, "f" * 64])
    _verd(V(2), "runtime-arch-790c", ["S-FORGE"], [MK, CH, IMG, SK, "f" * 64])
    _verd(V(4), "reviewer-2-b0ef", ["S-HASH"], [MK, CH, IMG, SK])          # slices 99999999 not stated
    _verd(V(5), "reviewer-2-b0ef", ["S-AUD"], [MK, CH, IMG, SK, "f" * 64])  # names t0-plant's sha, not t0-other's
    _verd(V(6), "reviewer-2-b0ef", ["S-OKX"], [MK, CH, IMG, SK, "f" * 64])  # names another stamp only
    # reviewer-2 MED-1 / LOW-1 / LOW-2
    _verd(V(7), "reviewer-2-b0ef", ["S-SUP"], [MK, CH, IMG, SK, "f" * 64])      # superseded by V(8)
    _verd(V(8), "reviewer-2-b0ef", ["S-SUP"], [MK, CH, IMG, SK, "f" * 64], word="WITHDRAWN")
    _verd(V(9), "reviewer-2-b0ef", ["S-NOPASS"], [MK, CH, IMG, SK, "f" * 64], word="FAIL")
    _verd(V(10), "reviewer-2-b0ef", ["S-PREFIX"], [MK, CH, IMG[:8], SK, "f" * 64])   # image_sha by prefix only
    _verd(V(11), "reviewer-2-b0ef", ["S-NOREC"], [MK, CH, IMG, SK, "f" * 64], rec=False)
    _verd(V(12), "reviewer-2-b0ef", ["S-RECBAD"], [MK, CH, IMG, SK, "f" * 64], recsha="0" * 64)
    write(d, "tools/fidelity/verdicts.tsv", "id\tsha256\tfrom\tchecked_by\tdate\n" + "".join(_recs))
    _row = lambda sid, vid, sl="f" * 64, who="reviewer-2-b0ef": (
        f"{sid}\t{MK}\t{CH}\t{IMG}\t{SK}\t{sl}\tcov.txt\tPASS\t{who}\t2026-12-18\t{vid}\n")
    write(d, "tools/fidelity/stamps.tsv", "id\tmodel\tchip\timage_sha\treplay_sha\tslices_sha\tcoverage\tresult\tsigned\tdate\tverdict\n"
          + _row("S-OK", V(1))
          + f"S-FAIL\t{MK}\t{CH}\t{IMG}\t{SK}\t{'f' * 64}\tcov.txt\tFAIL\treviewer-2-b0ef\t2026-12-18\t{V(1)}\n"
          + _row("S-UNS", V(1), who="pipeline")
          + f"S-NOSTRIP\t{MK}\t{CH}\t{IMG}\t{MK}\t{'f' * 64}\tcov.txt\tPASS\treviewer-2-b0ef\t2026-12-18\t{V(1)}\n"
          + f"S-TOK\t{MK}\t{CH}\t{IMG}\t{TK}\t{'f' * 64}\tcov.txt\tPASS\treviewer-2-b0ef\t2026-12-18\t{V(1)}\n"
          + f"S-TP\t{MK}\t{CH}\t{'e' * 64}\t{SK}\t{'f' * 64}\tcov.txt\tPASS\treviewer-2-b0ef\t2026-12-18\t{V(1)}\n"
          + _row("S-FORGE", V(2)) + _row("S-NOV", V(3)) + _row("S-HASH", V(4), sl="9" * 64) + _row("S-AUD", V(5))
          + _row("S-BADID", "msg-1") + _row("S-OTHER", V(6)) + _row("S-SUP", V(7)) + _row("S-NOPASS", V(9))
          + _row("S-PREFIX", V(10)) + _row("S-NOREC", V(11)) + _row("S-RECBAD", V(12)))
    T0 = "tools/fidelity/t0-plant.txt"
    lr = {
        "lForge": (IMG, MK, CH, "S-FORGE", "tools/fidelity/t0-plant.txt"),
        "lNoV": (IMG, MK, CH, "S-NOV", "tools/fidelity/t0-plant.txt"),
        "lHash": (IMG, MK, CH, "S-HASH", "tools/fidelity/t0-plant.txt"),
        "lAud": (IMG, MK, CH, "S-AUD", "tools/fidelity/t0-other.txt"),
        "lBadId": (IMG, MK, CH, "S-BADID", "tools/fidelity/t0-plant.txt"),
        "lOther": (IMG, MK, CH, "S-OTHER", "tools/fidelity/t0-plant.txt"),
        "lSup": (IMG, MK, CH, "S-SUP", "tools/fidelity/t0-plant.txt"),
        "lNoPass": (IMG, MK, CH, "S-NOPASS", "tools/fidelity/t0-plant.txt"),
        "lPrefix": (IMG, MK, CH, "S-PREFIX", "tools/fidelity/t0-plant.txt"),
        "lNoRec": (IMG, MK, CH, "S-NOREC", "tools/fidelity/t0-plant.txt"),
        "lRecBad": (IMG, MK, CH, "S-RECBAD", "tools/fidelity/t0-plant.txt"),   # claim: (image, model, chip, stamp, audit)
        "lOkPend": (IMG, MK, CH, "PENDING:D9100", "OPEN"), "lOkStamp": (IMG, MK, CH, "S-OK", T0),
        "lImg": ("e" * 64, MK, CH, "S-OK", T0), "lModel": (IMG, "0" * 64, CH, "S-OK", T0),
        "lPendExp": (IMG, MK, CH, "PENDING:D9101", "OPEN"), "lPendNo": (IMG, MK, CH, "PENDING:D9999", "OPEN"),
        "lFail": (IMG, MK, CH, "S-FAIL", T0), "lUnsigned": (IMG, MK, CH, "S-UNS", T0), "lMis": (IMG, MK, CH2, "S-OK", T0),
        "lAuditOpen": (IMG, MK, CH, "S-OK", "OPEN"), "lAuditNaSig": (IMG, MK, CH, "S-OK", "n/a"),
        "lTpNa": ("e" * 64, MK, CH, "S-TP", "n/a"), "lSusp": (IMG, MK, CH, "S-OK", T0),
        "lBogus": (IMG, MK, CH, "S-OK", T0), "lNoWit": (IMG, MK, CH, "S-OK", T0),
        "lGhost": (IMG, MK, CH, "S-OK", T0), "lDash": (IMG, MK, CH, "-", T0), "lNoExp": (IMG, MK, CH, "PENDING:D9102", "OPEN"),
        "lNoStrip": (IMG, MK, CH, "S-NOSTRIP", T0), "lTok": (IMG, MK, CH, "S-TOK", T0),
    }
    for _k in ("lForge", "lNoV", "lHash", "lAud", "lBadId", "lOther", "lSup", "lNoPass", "lPrefix", "lNoRec", "lRecBad"):
        cl[_k] = (SIG, "PROVED", "w", "recorded")
        append(d, "tools/claims.tsv", f"X.{_k}\tShape\t{SIG}\t-\tplant\tPROVED\tw\t-\trecorded\n")
    cl["lDash"] = (SIG, "PROVED", "w", "recorded")
    append(d, "tools/claims.tsv", f"X.lDash\tShape\t{SIG}\t-\tplant\tPROVED\tw\t-\trecorded\n")
    cl["lNoExp"] = (SIG, "PROVED", "w", "recorded")
    append(d, "tools/claims.tsv", f"X.lNoExp\tShape\t{SIG}\t-\tplant\tPROVED\tw\t-\trecorded\n")
    write(d, "tools/ladder.tsv", "claim\timage_sha\tmodel\tchip\tstamp\taudit\tnote\n" +
          "".join(f"X.{k}\t{a}\t{b}\t{c}\t{e}\t{f}\tplant\n" for k, (a, b, c, e, f) in lr.items()))
    def lexpect(what, ok, detail):
        print(f"{'PASS' if ok else 'MISS'} ladder: {what}")
        if not ok:
            FAILS.append(f"ladder: {what}:\n{detail}")
    rc, out = gates(d, "C-fidelity")
    need = ["X.lNoRow: no tools/ladder.tsv row", f"X.lImg: ladder image_sha {'e' * 16} is not programs.tsv[{SIG}]",
            "X.lModel: ladder model 0000000000000000 is not the current model key",
            # Doug D2485: no PENDING class; a claim with no valid stamp FAILs, whatever the ruling says
            "X.lOkPend: stamp PENDING:D9100: there is no PENDING class (Doug D2485)",
            "X.lPendExp: stamp PENDING:D9101: there is no PENDING class", "X.lPendNo: stamp PENDING:D9999: there is no PENDING class",
            "X.lNoExp: stamp PENDING:D9102: there is no PENDING class", "X.lDash: stamp - is not a tools/fidelity/stamps.tsv id",
            "X.lFail: stamp S-FAIL has result FAIL", "X.lUnsigned: stamp S-UNS is signed 'pipeline', not by reviewer-2",
            "X.lMis: stamp S-OK is for another (model, chip, image) than the ladder row",
            "X.lAuditOpen: audit OPEN: a signer claim needs its T0 record",
            "X.lAuditNaSig: audit n/a, but a signer claim needs its T0 record",
            "tools/ladder.tsv: X.lSusp is not a citable or OPEN claims.tsv row",
            "tools/ladder.tsv: X.lGhost is not a citable or OPEN claims.tsv row",
            "X.lRecNoRow: no tools/ladder.tsv row",
            "X.lNoStrip: stamp S-NOSTRIP's replay tree",
            "X.lForge: stamp S-FORGE: verdict 20261218T120002.000000Z-abcd is from 'runtime-arch-790c', not the signer 'reviewer-2-b0ef'",
            "X.lNoV: stamp S-NOV: no tools/fidelity/verdicts/20261218T120003.000000Z-abcd.md",
            "X.lHash: stamp S-HASH: verdict 20261218T120004.000000Z-abcd does not state its full slices_sha 99999999",
            "X.lAud: stamp S-AUD: verdict 20261218T120005.000000Z-abcd does not name the sha256 of the audit record tools/fidelity/t0-other.txt",
            "X.lBadId: stamp S-BADID: verdict 'msg-1' is not a bus message id",
            "X.lOther: stamp S-OTHER: verdict 20261218T120006.000000Z-abcd does not name the stamp",
            "X.lSup: stamp S-SUP: verdict 20261218T120007.000000Z-abcd is superseded: reviewer-2-b0ef's later verdict 20261218T120008.000000Z-abcd",
            "X.lNoPass: stamp S-NOPASS: verdict 20261218T120009.000000Z-abcd does not say PASS",
            f"X.lPrefix: stamp S-PREFIX: verdict 20261218T120010.000000Z-abcd does not state its full image_sha {IMG[:8]}",
            "X.lNoRec: stamp S-NOREC: verdict 20261218T120011.000000Z-abcd has no tools/fidelity/verdicts.tsv row",
            "X.lRecBad: stamp S-RECBAD: tools/fidelity/verdicts.tsv row 20261218T120012.000000Z-abcd does not match the copy",
            "X.lUnsigned: stamp S-UNS: verdict 20261218T120001.000000Z-abcd is from 'reviewer-2-b0ef', not the signer 'pipeline'", "X.lTok: stamp S-TOK's replay tree"]
    lexpect("C-fidelity fails each planted ladder/stamp/ruling/audit defect",
            rc != 0 and all(n in out for n in need), "missing: " + str([n for n in need if n not in out]) + "\n" + out[-2500:])
    clean = [k for k in ("lOkStamp", "lTpNa", "lBogus", "lNoWit") if re.search(rf"^  X\.{k}\b", out, re.M)]
    lexpect("C-fidelity passes a PASS reviewer-2 stamp with a T0 record, a non-signer n/a, and rows K1 judges",
            not clean, f"{clean}\n{out[-2500:]}")
    # This deliberately inconsistent synthetic ladder tests K1 independently
    # of release checks. The full gates must also refuse the unbound fixture.
    rc, out = gates(d, "C-wkind")
    lexpect("joint unbound to deployment rejected", rc != 0 and "X.lOkStamp: wkind joint needs" in out, out[-1000:])
    messages = _gm.witness_kinds(d, _gm.ladder_records(d)[1])
    rc, out = int(bool(messages)), "".join("  " + x + "\n" for x in messages)
    need = ["X.lBogus: wkind 'bogus' is not joint, recorded or replay", "X.lNoWit: wkind joint but the claim names no witness",
            "X.lNoRow: wkind joint needs a current tools/ladder.tsv row",
            "X.lOkPend: wkind joint needs a current tools/ladder.tsv row"]
    lexpect("C-wkind fails an unknown kind, a kind without a witness, and joint without a current ladder row",
            rc != 0 and all(n in out for n in need), "missing: " + str([n for n in need if n not in out]) + "\n" + out[-2500:])
    spared = [k for k in ("lOkStamp", "lRecNoRow", "lImg", "lSusp", "lTpNa") if re.search(rf"^  X\.{k}\b", out, re.M)]
    lexpect("C-wkind spares joint with a current (stamped) row, recorded/replay rows and a SUSPENDED joint claim",
            not spared, f"{spared}\n{out[-2500:]}")
    # boss D2498 / D2503: tools/witness-tiers.tsv. The plant package is a git repo whose HEAD (the manifest pin) is
    # a SQUASH of a side branch: a T3 row on the squash (main) commit counts; one on the branch tip (not an ancestor)
    # or on a later commit the pin lacks FAILs; T3 at TBI0=0, a non-Doug ruling, a bad tier, bad bit, short hash, missing package and duplicate FAIL
    _pk = os.path.join(d, ".lake", "packages", "IsaWitness")
    _gp = lambda *x: subprocess.run(["git", "-C", _pk, "-c", "user.name=t", "-c", "user.email=t@x", *x],
                                    capture_output=True, text=True, check=True).stdout.strip()
    _gp("init", "-q", "-b", "main"); _gp("add", "-A"); _gp("commit", "-qm", "w0")
    _gp("checkout", "-q", "-b", "side"); write(d, ".lake/packages/IsaWitness/Wit.lean", "-- branch witness\n")
    _gp("add", "-A"); _gp("commit", "-qm", "branch tip"); _wb = _gp("rev-parse", "HEAD")
    _gp("checkout", "-q", "main"); _gp("merge", "-q", "--squash", "side"); _gp("commit", "-qm", "squash")
    _w1 = _gp("rev-parse", "HEAD")
    write(d, ".lake/packages/IsaWitness/W2.lean", "-- later witness\n"); _gp("add", "-A"); _gp("commit", "-qm", "w2")
    _w2 = _gp("rev-parse", "HEAD"); _gp("checkout", "-q", _w1)
    _man = json.load(open(os.path.join(d, "lake-manifest.json")))
    for _x in _man["packages"]:
        if _x["name"] == "IsaWitness":
            _x["rev"] = _w1
    write(d, "lake-manifest.json", json.dumps(_man, indent=1))
    append(d, "tools/rulings.tsv", "D9200\tDoug\t2026-12-18\tW\tplant\t-\nD9201\tboss\t2026-12-18\tW\tplant\t-\n")
    _tr = lambda c, wc, tb, ti, r, pkg="IsaWitness": f"S\t{c}\t{pkg}\t{wc}\t{tb}\t{ti}\t{r}\tplant\n"
    write(d, "tools/witness-tiers.tsv", "summary\twitness_const\tpackage\twitness_commit\ttbi0\ttier\truling\tnote\n"
          + _tr("W.counts", _w1[:12], "1", "T3", "D9200") + _tr("W.later", _w2[:12], "1", "T3", "D9200")
          + _tr("W.tbi0", _w1[:12], "0", "T3", "D9200") + _tr("W.boss", _w1[:12], "1", "T3", "D9201")
          + _tr("W.tier", _w1[:12], "1", "T9", "D9200") + _tr("W.counts", _w1[:12], "1", "T3", "D9200")
          + _tr("W.old", _w1[:12], "0", "nonrealistic", "D9200") + _tr("W.branch", _wb[:12], "1", "T3", "D9200")
          + _tr("W.badBit", _w1[:12], "2", "nonrealistic", "D9200")
          + _tr("W.badHash", _w1[:8], "1", "T3", "D9200")
          + _tr("W.noPin", _w1[:12], "1", "T3", "D9200", "MissingPackage"))
    rc, out = gates(d, "C-wkind")
    need = [f"tools/witness-tiers.tsv: W.later: witness_commit {_w2[:12]} is not in the pinned IsaWitness {_w1[:12]} history",
            f"tools/witness-tiers.tsv: W.branch: witness_commit {_wb[:12]} is not in the pinned IsaWitness {_w1[:12]} history",
            "(a branch tip squashed into main is not an ancestor",

            "tools/witness-tiers.tsv: W.badBit: tbi0 '2' is not 0 or 1",
            f"tools/witness-tiers.tsv: W.badHash: witness_commit '{_w1[:8]}' is not a commit hash",
            "tools/witness-tiers.tsv: W.noPin: package MissingPackage is not in lake-manifest.json",
            "tools/witness-tiers.tsv: W.tbi0: tier T3 needs a TBI0=1 witness state",
            "tools/witness-tiers.tsv: W.boss: ruling D9201 is not a tools/rulings.tsv row by Doug",
            "tools/witness-tiers.tsv: W.tier: tier 'T9' is not T3 or nonrealistic",
            "tools/witness-tiers.tsv: W.counts: listed twice"]
    _ok = [k for k in ("W.counts:", "W.old:") if re.search(rf"^  (INFO )?tools/witness-tiers.tsv: {re.escape(k)} (?!listed twice)", out, re.M)]
    lexpect("C-wkind (D2498/D2503) validates tools/witness-tiers.tsv: a T3 row on the pinned squash commit and a "
            "TBI0=0 nonrealistic row count; a squashed branch tip, an unpinned later commit, T3 at TBI0=0, a non-Doug "
            "ruling, a bad tier, bad bit, short hash, missing package and duplicate FAIL",
            rc != 0 and all(n in out for n in need) and not _ok, "missing: " + str([n for n in need if n not in out])
            + f" spurious: {_ok}\n" + out[-2500:])
    _sg2 = importlib.util.spec_from_file_location("tg_gates_wt", os.path.join(d, "tools", "gates.py"))
    _gm2 = importlib.util.module_from_spec(_sg2); _argv = sys.argv; sys.argv = ["gates.py"]
    try:
        _sg2.loader.exec_module(_gm2)
    finally:
        sys.argv = _argv
    _cnt = _gm2.witness_tiers(d)[1]
    lexpect("witness_tiers counts exactly the pinned valid rows", _cnt == {"W.counts": "T3", "W.old": "nonrealistic"}, str(_cnt))
    # runtime-arch 07:30Z: stamps and ladder rows are read from the tree, so they are lock-listed: the planted
    # (unrelocked) stamps.tsv and ladder.tsv of this scenario fail G-lock
    rc, out = gates(d, "G-lock")
    lexpect("G-lock fails a tools/fidelity/stamps.tsv or tools/ladder.tsv edit without a relock",
            rc != 0 and "tools/fidelity/stamps.tsv: hash differs from lock.tsv" in out
            and "tools/ladder.tsv: hash differs from lock.tsv" in out, out[-1500:])
    # runtime-arch 07:09Z plant (b): a file of the model package outside the closure does not move the key;
    # one inside it does
    append(d, f"{M}/Extra.lean", "def e2 : Nat := 4\n")
    _gm._MODELKEY.clear()
    k1 = _gm.model_key(d)
    append(d, f"{M}/ArmFull/Fn/A.lean", "def a2 : Nat := 5\n")
    _gm._MODELKEY.clear()
    k2 = _gm.model_key(d)
    lexpect("the model key ignores a file outside the closure and moves on a closure edit",
            k1 == MK and k2 != MK, f"{MK[:16]} {k1[:16]} {k2[:16]}")

# D2466 K6 (Doug D2464, provisional; design runtime-arch): C-cover (coverage half) maps every (claim, premise, conjunct) of
# _common.trust_refs to a tools/conjuncts.tsv row whose source is CHK/LIVE, a vocab lemma, or OPEN/ATTESTED (INFO)
if scenario("bridge"):
    from pathlib import Path

    def bexpect(what, ok, detail):
        print(f"{'PASS' if ok else 'MISS'} bridge: {what}")
        if not ok:
            FAILS.append(f"bridge: {what}:\n{detail}")

    # mkconjuncts writes a flat tools/ table. Run it in a private tree and
    # compare its output with the registered owner table.
    d = Path(BASE) / "bridge"
    shutil.copytree(Path(ROOT) / "tools", d / "tools")
    for manifest in Path(ROOT).glob("CertiFFI/Programs/*/Evidence/records.tsv"):
        for name in ("Evidence", "Checks"):
            src = manifest.parents[1] / name
            if src.is_dir():
                shutil.copytree(src, d / src.relative_to(ROOT))
    package_link(d)
    shutil.copy(Path(ROOT) / "lean-toolchain", d)
    subprocess.run([sys.executable, "-I", d / "tools/mkconjuncts.py"], check=True)
    t = d / "CertiFFI/Programs/Signer/Evidence"
    table = t / "conjuncts.tsv"
    generated = d / "tools/conjuncts.tsv"
    rc, out = gates(ROOT, "C-cover", "--no-semantic")
    bexpect("C-cover passes the real table and mkconjuncts agrees",
            "C-cover: OK" in out and generated.read_bytes() == table.read_bytes(), out[-1500:])
    generated.unlink()  # no shadow of the owner table in the fixture
    # D2776: the old heads are gone. Exercise the parser, classifier and
    # diagnostics on compact synthetic bundles in the private tree.
    SG, LC = "X.component", "X.launched"
    with (t / "claims.tsv").open("a") as f:
        for claim, premise in [(SG, "D-TRUSTV"), (LC, "D-TRUSTVL")]:
            f.write(f"{claim}\tShape\tsigner-v2\t{premise}\tfixture\tPROVED\tw\t-\tjoint\n")
    with (t / "premises.tsv").open("a") as f:
        f.write("D-TRUSTV\tdeployment-premise\t-\tR-3 D-TRUSTVL\ttest\tD-NOPTRACE\ttest\tretiring\n")
        f.write("D-TRUSTVL\tdeployment-premise\t-\tR-3 D-NOPERF D-VDSO D-VHE D-RSEQ\ttest\t"
                "D-SIGNERLAUNCH D-SEALRES D-EXTDEBUG\ttest\tretiring\n")
    T = table.read_text().splitlines()[0] + "\n"
    T += f"{SG}\tD-TRUSTV\tD-TRUSTVL\tOPEN:D-TRUSTVL\n"
    for ref, source in [("D-NOPERF", "M-MEMCOVER"), ("R-3", "lemma:IsaWitness.Std.Cycle.NoSuchLemma"),
                        ("D-VDSO", "maybe"), ("D-VHE", "D-VHE"), ("D-VHE", "D-VHE"),
                        ("D-RSEQ", "UNCLASSIFIED"), ("D-SEALRES", "OPEN:D-SEALRES"),
                        ("D-EXTDEBUG", "ATTESTED:D-EXTDEBUG")]:
        T += f"{LC}\tD-TRUSTVL\t{ref}\t{source}\n"
    T += "X.cNone\tD-TRUSTV\tD-VHE\tD-VHE\n"
    table.write_text(T)
    subprocess.run([sys.executable, "-I", d / "tools/owner-draft.py", d, "--write"],
                   check=True, stdout=subprocess.DEVNULL)
    # Only the owner index changed among lock inputs in this private fixture.
    lock = d / "tools/lock.tsv"
    rows = [line.split("\t") for line in lock.read_text().splitlines()]
    for row in rows:
        if row[1] == "tools/owner-index.tsv":
            row[2] = hashlib.sha256((d / row[1]).read_bytes()).hexdigest()
    lock.write_text("".join("\t".join(row) + "\n" for row in rows))
    rc, out = gates(d, "C-cover", "--no-semantic")
    need = [f"{SG}: conjunct R-3 of premise D-TRUSTV has no tools/conjuncts.tsv row",
            f"{SG}: conjunct D-NOPTRACE of premise D-TRUSTV has no tools/conjuncts.tsv row",
            f"{LC}: conjunct D-NOPERF (premise D-TRUSTVL): source M-MEMCOVER has no CHK/LIVE evidence",
            f"{LC}: conjunct R-3 (premise D-TRUSTVL): lemma IsaWitness.Std.Cycle.NoSuchLemma is not a Lean name",
            f"{LC}: conjunct D-VDSO (premise D-TRUSTVL): source 'maybe' is no premises.tsv id",
            f"{LC}: conjunct D-RSEQ (premise D-TRUSTVL): source 'UNCLASSIFIED' is no premises.tsv id",
            f"tools/conjuncts.tsv: {LC} / D-TRUSTVL / D-VHE listed twice",
            "tools/conjuncts.tsv: X.cNone / D-TRUSTV / D-VHE is no conjunct of a citable or OPEN claim (stale row)"]
    bexpect("C-cover fails an unmapped or newly cited conjunct, a source without CHK/LIVE evidence, an invented "
            "lemma, a bad or unclassified source, a duplicate and a stale row",
            "C-cover: FAIL" in out and all(n in out for n in need), "missing: " + str([n for n in need if n not in out]) + "\n" + out[-2500:])
    bexpect("C-cover reports a claim-cited bundle inside another bundle as INFO bundle-in-bundle",
            f"INFO {SG}: conjunct D-TRUSTVL of premise D-TRUSTV is itself a premise a claim cites (bundle-in-bundle)" in out,
            out[-1500:])
    bexpect("C-cover reports a retired id still mentioned in a live bundle as INFO stale mention",
            f"INFO {LC}: premise D-TRUSTVL still mentions the retired id D-SIGNERLAUNCH (stale mention)" in out, out[-1500:])
    # Count the launched claim's planted rows independently, including split premises.
    sources = [line.split("\t")[3] for line in T.splitlines() if line.startswith(LC + "\t")]
    opened = sum(src.startswith("OPEN:") for src in sources)
    attested = sum(src.startswith("ATTESTED:") for src in sources)
    summary = [line.strip() for line in out.splitlines()
               if line.strip().startswith(f"INFO {LC}: ") and " conjuncts: " in line]
    suffix = f", {opened} OPEN, {attested} ATTESTED (OPEN and ATTESTED are not checked)"
    bexpect("C-cover counts OPEN and ATTESTED as INFO, never as checked",
            opened > 0 and attested > 0 and len(summary) == 1 and summary[0].endswith(suffix),
            f"expected launched summary ending in {suffix!r}\n{out[-1500:]}")


# Doug D2589: C-bridge is a coverage report under gates.py --release: it prints the table and never fails
if scenario("cbridge"):
    d = os.path.join(BASE, "cbridge")   # light copy: tools/ and the sources (gates.py needs a source tree)
    own_rmtree(d)
    os.makedirs(d)
    for x in ("tools", "CertiFFI"):
        shutil.copytree(os.path.join(ROOT, x), os.path.join(d, x))
    CV = os.path.join("tools", "programs", "signer-v2", "coverage.tsv")
    cv = open(os.path.join(d, CV), encoding="utf-8").read().split("\n")
    for k, l in enumerate(cv):     # weaken every direct tie: a report, never a failure
        c = l.split("\t")
        if len(c) > 3 and c[3] == "direct-covered":
            c[3] = "support-only"; cv[k] = "\t".join(c)
    write(d, CV, "\n".join(cv))
    rc, out = gates(d, "C-bridge")
    ok = rc == 0 and "C-bridge: OK" in out and "INFO signer-v2" in out and "targets:" in out
    print(f"{'PASS' if ok else 'MISS'} cbridge: C-bridge prints the coverage table and does not fail on weakening")
    if not ok: FAILS.append(f"cbridge: expected an OK report; got:\n{out[-1500:]}")
    rc2, out2 = subprocess.run([sys.executable, "-I", os.path.join(d, "tools", "gates.py"), "--root", d, "--only",
                                "C-bridge"], capture_output=True, text=True).returncode, ""
    print(f"{'PASS' if rc2 != 0 else 'MISS'} cbridge: C-bridge is not a land check (needs --release)")
    if rc2 == 0: FAILS.append("cbridge: gates.py --only C-bridge without --release should be refused")


# Doug D2440: G-lock fails when a lock.tsv row the land base has disappears while its file still exists (a rebase
# resolved with --theirs dropped tools/lockmerge.py's row unnoticed); a row removed together with its file is fine
if scenario("glockdrop"):
    d = os.path.join(BASE, "glockdrop")   # light copy (G-lock runs no Lean), its own git repository = the base
    own_rmtree(d)
    os.makedirs(d)
    tracked_copy(d)
    gd = lambda *a: subprocess.run(["git", "-C", d, *a], capture_output=True, text=True,
                                   env=dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@x",
                                            GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@x"))
    gd("init", "-q", "-b", "master"); gd("add", "-A"); gd("commit", "-q", "-m", "base")
    base = gd("rev-parse", "HEAD").stdout.strip()
    expect_ok("glockdrop", d, "G-lock", "--base", base)   # control: the base itself
    GONE = "tools/test-hook-cache.sh"   # locked, but no lock root and in no closure: such a file may leave the tree
    lp = os.path.join(d, "tools", "lock.tsv"); lgood = open(lp, encoding="utf-8").read()
    write(d, "tools/lock.tsv", "".join(l for l in lgood.splitlines(True) if f"\t{GONE}\t" not in l))
    expect_fail("glockdrop", d, "G-lock", [f"{GONE}: locked at the base but its lock.tsv row is gone"],
                "--base", base)
    os.remove(os.path.join(d, GONE))   # the file goes with its row: fine
    expect_ok("glockdrop", d, "G-lock", "--base", base)
    # a lock ROOT may not leave the tree, not even together with its row
    root_file = "tools/lockmerge.py"; keep = open(os.path.join(d, root_file), encoding="utf-8").read()
    lnow = open(lp, encoding="utf-8").read()
    write(d, "tools/lock.tsv", "".join(l for l in lnow.splitlines(True) if f"\t{root_file}\t" not in l))
    os.remove(os.path.join(d, root_file))
    expect_fail("glockdrop", d, "G-lock", [f"{root_file}: must be locked", f"{root_file}: missing lock root"], "--base", base)
    write(d, root_file, keep); write(d, "tools/lock.tsv", lnow)
    # reviewer-2 LOW-1: a root that is not its own git top level cannot run the check; with an explicit --base (the
    # hook path) that is a violation, not a vacuous pass
    shutil.rmtree(os.path.join(d, ".git"))   # now a plain dir inside the enclosing repository
    expect_fail("glockdrop", d, "G-lock", ["removed-row check (Doug D2440) cannot run: --base"], "--base", base)

if scenario("crelease"):
    # Doug D2467 (sve-v V3): C-release, consumer tag pinning. A light copy (no Lean) with the IsaWitness package
    # pointed at a throwaway repository whose annotated tags carry release_cut.py's exact message lines.
    d = os.path.join(BASE, "crelease")
    own_rmtree(d)
    os.makedirs(d)
    # C-release reads no Lean source; one folder of them stays, because gates.py refuses a tree without any
    nolean = lambda dp, fs: [f for f in fs if f.endswith(".lean") and not dp.endswith("Signer/Function/Evidence/Release/Export/Waypoint")]
    for x in ("CertiFFI", "tools"):
        shutil.copytree(os.path.join(ROOT, x), os.path.join(d, x), ignore=nolean)
    for x in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
        shutil.copy(os.path.join(ROOT, x), d)
    env = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@x", GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@x")
    package_link(d)
    osw = next(l for l in open(os.path.join(d,"tools/release.tsv")) if l.startswith("OSWitness\t"))
    os.remove(os.path.join(d,"tools/release.tsv"))
    isr = os.path.join(BASE, "isaw-tags")
    gi = lambda *a: subprocess.run(["git", "-C", isr, *a], capture_output=True, text=True, env=env).stdout.strip()
    os.makedirs(isr)
    # release_cut.py's tag message (launch-1, IsaWitness 2ac48d626): "rev: <40hex>", "osw_qual: PASS:<log>", ...
    msg = lambda r, o="PASS:/q/osw.log", p="PASS:/q/phasec.log": f"Release\n\nrev: {r}\nosw_qual: {o}\nphasec_qual: {p}\n"
    tag = lambda t, r, m: gi("tag", "-a", "-m", m, t, r)
    gi("init", "-q", "-b", "main"); gi("commit", "-q", "--allow-empty", "-m", "r1"); r1 = gi("rev-parse", "HEAD")
    gi("commit", "-q", "--allow-empty", "-m", "r2"); r2 = gi("rev-parse", "HEAD")
    gi("commit", "-q", "--allow-empty", "-m", "r3"); r3 = gi("rev-parse", "HEAD")
    tag("v0.1", r1, msg(r1)); tag("v0.2", r2, msg(r2, p="FAIL:/q/phasec.log"))
    mf0, lf0 = (open(os.path.join(d, x), encoding="utf-8").read() for x in ("lake-manifest.json", "lakefile.toml"))
    pk = [q for q in json.loads(mf0)["packages"] if q["name"] == "IsaWitness"][0]
    old, url = pk["rev"], pk["url"]
    def pin(rev, lrev=None):
        write(d, "lake-manifest.json", mf0.replace(old, rev).replace(f'"url": "{url}"', f'"url": "{isr}"'))
        write(d, "lakefile.toml", lf0.replace(old, lrev or rev))
    rel = lambda *rows: write(d, "tools/release.tsv", "package\ttag\trev\n" + "".join("\t".join(r) + "\n" for r in rows) + osw)
    lock0 = "".join(l for l in open(os.path.join(d, "tools", "lock.tsv"), encoding="utf-8")
                    if not l.startswith("file\ttools/release.tsv\t"))
    write(d, "tools/lock.tsv", lock0 + "file\ttools/release.tsv\t" + "0" * 64 + "\n")   # C-release reads the row only
    # (0) no table at all: refused, because the tree has deployment anchors. (An older step let a tree from
    # before the anchors pass; no such tree exists any more.)
    expect_fail("crelease", d, "C-release", ["missing tools/release.tsv for deployment anchors"])
    # (1) pinned to v0.1, qualified in release_cut.py's own PASS:<log> format (reviewer-2 M1): OK
    pin(r1); rel(("IsaWitness", "v0.1", r1))
    rc, out = gates(d, "C-release")
    good = rc == 0 and f"INFO IsaWitness pinned to release v0.1 = {r1[:11]}" in out
    print(f"{'PASS' if good else 'MISS'} crelease: a pin to a qualified immutable annotated tag passes")
    if not good: FAILS.append(f"crelease: expected OK on v0.1; got:\n{out}")
    # (2) Doug D4616: a commit whose tag does not exist yet passes, and the line says that no qualification is shown
    pin(r3); rel(("IsaWitness", "v0.3", r3))
    rc, out = gates(d, "C-release")
    good = rc == 0 and f"INFO IsaWitness is pinned to commit {r3[:11]}. This copy of the package has no tag v0.3. That is no error, but without the tag this check can't show that the release passed its tests" in out
    print(f"{'PASS' if good else 'MISS'} crelease: a pin to an exact commit without a tag passes and says so")
    if not good: FAILS.append(f"crelease: expected OK without a tag; got:\n{out}")
    # (2b) without a tag the commit still has to be the same everywhere
    pin(r2); rel(("IsaWitness", "v0.3", r3))
    expect_fail("crelease", d, "C-release", [f"lake-manifest.json rev {r2[:11]} is not the v0.3 rev {r3[:11]}"])
    pin(r3, lrev=r2)
    expect_fail("crelease", d, "C-release", [f"lakefile.toml [[require]] rev ['{r2}'] is not the v0.3 rev {r3[:11]}"])
    # (2c) "no tag" must be git's own answer: a repository that cannot be read is refused
    pin(r3); os.rename(isr, isr + ".away")
    expect_fail("crelease", d, "C-release", ["tag v0.3", "cannot be read"])
    # a folder without a repository of its own, inside another repository: git must not ask the outer one
    os.makedirs(isr)
    expect_fail("crelease", d, "C-release", ["tag v0.3", "cannot be read"])
    os.rmdir(isr); os.rename(isr + ".away", isr)
    # a damaged and an empty tag file
    bad = os.path.join(isr, ".git", "refs", "tags", "v0.3")
    for text in ("damaged\n", ""):
        open(bad, "w").write(text)
        expect_fail("crelease", d, "C-release", ["tag v0.3", "cannot be read"])
    os.remove(bad)
    # (3) the row names a tag that peels to another rev
    rel(("IsaWitness", "v0.1", r3))
    expect_fail("crelease", d, "C-release", [f"tag v0.1 in {isr} peels to {r1[:11]}, not {r3[:11]}"])
    # (4) the manifest is not at the row's rev
    pin(r2); rel(("IsaWitness", "v0.1", r1))
    expect_fail("crelease", d, "C-release", [f"lake-manifest.json rev {r2[:11]} is not the v0.1 rev {r1[:11]}"])
    # (5) the lakefile is not at the row's rev
    pin(r1, lrev=r2)
    expect_fail("crelease", d, "C-release", [f"lakefile.toml [[require]] rev ['{r2}'] is not the v0.1 rev {r1[:11]}"])
    # (6) a tagged release whose qualification failed (phasec_qual FAIL:<log>)
    pin(r2); rel(("IsaWitness", "v0.2", r2))
    expect_fail("crelease", d, "C-release", ["IsaWitness: tag v0.2 is not qualified", "'phasec_qual': ['FAIL']"])
    # (7) reviewer-2 M2: a LIGHTWEIGHT tag cannot stand in for a release
    gi("tag", "v0.3", r3); pin(r3); rel(("IsaWitness", "v0.3", r3))
    expect_fail("crelease", d, "C-release", ["IsaWitness: tag v0.3 is not an annotated tag (commit)"])
    # (8) an annotated tag with no qualification lines at all (cut outside release_cut.py)
    tag("v0.4", r3, "just a tag\n"); rel(("IsaWitness", "v0.4", r3))
    expect_fail("crelease", d, "C-release", ["IsaWitness: tag v0.4 message rev line(s) [] are not exactly"])
    # (9) the tag message's rev line names another commit; a second PASS line does not count twice
    tag("v0.5", r3, msg(r1)); rel(("IsaWitness", "v0.5", r3))
    expect_fail("crelease", d, "C-release", [f"tag v0.5 message rev line(s) ['{r1[:11]}'] are not exactly [{r3[:11]}]"])
    tag("v0.6", r3, msg(r3) + "osw_qual: PASS:/q/again.log\n"); rel(("IsaWitness", "v0.6", r3))
    expect_fail("crelease", d, "C-release", ["tag v0.6 is not qualified", "'osw_qual': ['PASS', 'PASS']"])
    # (10) release.tsv without an IsaWitness row
    pin(r1); rel()
    expect_fail("crelease", d, "C-release", ["tools/release.tsv has no IsaWitness row"])
    # (11) a bad header / a malformed tag
    write(d, "tools/release.tsv", "pkg\ttag\trev\nIsaWitness\tv0.1\t" + r1 + "\n")
    expect_fail("crelease", d, "C-release", ["tools/release.tsv: header must be package<TAB>tag<TAB>rev"])
    rel(("IsaWitness", "release-1", r1))
    expect_fail("crelease", d, "C-release", ["tag must be vN.M[.P] and rev 40 hex"])
    # (12) release.tsv present but not locked: a later land could drop it unseen
    rel(("IsaWitness", "v0.1", r1)); write(d, "tools/lock.tsv", lock0)
    expect_fail("crelease", d, "C-release", ["tools/release.tsv is not locked"])


# Doug D2588: the C-time repin wall limits (D2451) and the solo re-time (D2452) are retired with the gate;
# C-time only reports (see the misc scenario).


# boss D2426 (rule 4): tools/lock.tsv merge driver (tools/lockmerge.py). Two branches that relock disjoint locked
# files merge cleanly and the merged lock equals a relock of the merged tree (G-lock OK); both rehashing the same
# file is a conflict in lock.tsv (the lander relocks).
if scenario("lockmerge"):
    d = os.path.join(BASE, "lockmerge"); own_rmtree(d); os.makedirs(d)
    lk = [l.split("\t") for l in open(os.path.join(ROOT, "tools", "lock.tsv"), encoding="utf-8").read().splitlines()[1:]]
    tracked_copy(d)
    g = lambda *a: subprocess.run(["git", "-C", d, *a], capture_output=True, text=True,
                                  env=dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@x", GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@x"))
    g("init", "-q", "-b", "master")
    g("config", "merge.phasec-lock.driver", f"{sys.executable} tools/lockmerge.py %O %A %B")
    g("add", "-A"); g("commit", "-q", "-m", "base")
    files = plantable_tables(lk)
    relock = lambda: subprocess.run([sys.executable, "-I", os.path.join(d, "tools", "relock.py"), "--root", d], check=True)
    def side(br, f, line):
        g("checkout", "-q", "-b", br, "master"); append(d, f, line); relock(); g("commit", "-q", "-am", br)
    side("a", files[0], "# lockmerge plant a\n"); side("b", files[1], "# lockmerge plant b\n")
    # control: without the driver configured, git's text merge of the same two relocks conflicts (adjacent rows)
    g("checkout", "-q", "-b", "b0", "b"); g("config", "--unset", "merge.phasec-lock.driver")
    r0 = g("merge", "--no-edit", "-q", "a"); g("merge", "--abort")
    ok0 = r0.returncode != 0 and "Merge conflict in tools/lock.tsv" in r0.stdout + r0.stderr
    print(f"{'PASS' if ok0 else 'MISS'} lockmerge: control: the text merge of the same relocks conflicts")
    if not ok0: FAILS.append(f"lockmerge control: expected a text-merge conflict; rc {r0.returncode}: {r0.stdout}{r0.stderr}")
    g("checkout", "-q", "b"); g("config", "merge.phasec-lock.driver", f"{sys.executable} tools/lockmerge.py %O %A %B")
    r = g("merge", "--no-edit", "-q", "a")
    merged = open(os.path.join(d, "tools", "lock.tsv"), encoding="utf-8").read()
    relock(); manual = open(os.path.join(d, "tools", "lock.tsv"), encoding="utf-8").read()
    rc, out = gates(d, "G-lock")
    ok = r.returncode == 0 and merged == manual and rc == 0 and "G-lock: OK" in out   # byte-identical (LOW-1)
    print(f"{'PASS' if ok else 'MISS'} lockmerge: disjoint relocks merge cleanly; lock = relock of the merged tree; G-lock OK")
    if not ok: FAILS.append(f"lockmerge disjoint: merge rc {r.returncode} {r.stdout}{r.stderr}; same={merged == manual}; G-lock rc {rc}: {out}")
    g("checkout", "-q", "-b", "c", "master"); append(d, files[0], "# lockmerge plant c\n"); relock(); g("commit", "-q", "-am", "c")
    r = g("merge", "--no-edit", "-q", "a")
    o = r.stdout + r.stderr
    ok = r.returncode != 0 and "Merge conflict in tools/lock.tsv" in o and f"lockmerge: CONFLICT {files[0]}" in o
    print(f"{'PASS' if ok else 'MISS'} lockmerge: both sides rehash one file -> lock.tsv conflict (relock needed)")
    if not ok: FAILS.append(f"lockmerge same-file: expected a lock.tsv conflict; merge rc {r.returncode}: {o}")
    # sve-v (stack6v3): that conflict leaves one row per path and no markers, so the lander's relock (after resolving
    # the locked file itself) gives a lock G-lock accepts; without the relock G-lock still fails
    lk = open(os.path.join(d, "tools", "lock.tsv"), encoding="utf-8").read()
    paths = [(l.split("\t") + [l])[1] for l in lk.splitlines()[1:] if l.strip()]   # a marker line has no tab
    ok = "<<<<<<<" not in lk and ">>>>>>>" not in lk and len(paths) == len(set(paths)) and files[0] in paths
    print(f"{'PASS' if ok else 'MISS'} lockmerge: the both-rehashed conflict leaves one row, no markers")
    if not ok: FAILS.append(f"lockmerge same-file rows: markers or duplicate rows in the merged lock:\n{lk[-600:]}")
    g("checkout", "--theirs", "--", files[0])
    rc0, _ = gates(d, "G-lock")
    relock()
    rc1, out1 = gates(d, "G-lock")
    ok = rc0 != 0 and rc1 == 0
    print(f"{'PASS' if ok else 'MISS'} lockmerge: G-lock fails before the lander's relock and passes after it")
    if not ok: FAILS.append(f"lockmerge same-file relock: G-lock rc before {rc0}, after {rc1}: {out1}")
    g("merge", "--abort")
    # reviewer-2 LOW-2: a duplicated lock row is not silently de-duplicated: the driver refuses (exit 1)
    lm = os.path.join(d, "tools", "lockmerge.py"); good = open(os.path.join(d, "tools", "lock.tsv"), encoding="utf-8").read()
    write(d, "dup.tsv", good + good.splitlines(True)[1])
    rd = subprocess.run([sys.executable, "-I", lm, os.path.join(d, "dup.tsv"), os.path.join(d, "tools", "lock.tsv"),
                         os.path.join(d, "tools", "lock.tsv")], capture_output=True, text=True)
    ok = rd.returncode == 1 and "duplicate row" in rd.stderr and open(os.path.join(d, "tools", "lock.tsv"), encoding="utf-8").read() == good
    print(f"{'PASS' if ok else 'MISS'} lockmerge: a duplicated row makes the driver refuse, lock untouched")
    if not ok: FAILS.append(f"lockmerge dup: rc {rd.returncode}: {rd.stderr}")
    # reviewer-2 MED-1: ours holds a duplicated row and theirs adds a row: the refusal must leave git's text merge with
    # markers (theirs' row inside them), not ours unmarked (git does not text-merge after a failing driver)
    gl = good.splitlines(True); newrow = "file\tlockmerge-plant-theirs\t" + "0" * 64 + "\n"
    write(d, "o.tsv", good); write(d, "a.tsv", good + gl[1]); write(d, "b.tsv", good + newrow)
    rd = subprocess.run([sys.executable, "-I", lm] + [os.path.join(d, x) for x in ("o.tsv", "a.tsv", "b.tsv")],
                        capture_output=True, text=True, cwd=d)
    res = open(os.path.join(d, "a.tsv"), encoding="utf-8").read()
    inside = res.split("<<<<<<<", 1)[-1].split(">>>>>>>", 1)[0] if "<<<<<<<" in res else ""
    ok = rd.returncode == 1 and "refused" in rd.stderr and newrow in inside
    print(f"{'PASS' if ok else 'MISS'} lockmerge: a refusal leaves git's text merge with markers, theirs' row inside")
    if not ok: FAILS.append(f"lockmerge refusal markers: rc {rd.returncode}: {rd.stderr}\n{res[-400:]}")

# Doug D2452 (boss): tools/landcheck, the cheap pre-land stamp, and the hook's stamp check (landcheck_ok). A scratch
# repo of the locked tree; checks limited to G-lock,C-layer (--checks) so each run is a few seconds: the gates are
# tested above, this tests the merge, the stamp and its verification.
if scenario("landcheck"):
    d = os.path.join(BASE, "landcheck"); own_rmtree(d); os.makedirs(d)
    r0 = os.path.join(d, "repo"); os.makedirs(r0)
    lk = [l.split("\t") for l in open(os.path.join(ROOT, "tools", "lock.tsv"), encoding="utf-8").read().splitlines()[1:]]
    tracked_copy(r0)
    env = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@x", GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@x")
    g = lambda *a: subprocess.run(["git", "-C", r0, *a], capture_output=True, text=True, env=env)
    g("init", "-q", "-b", "master"); g("add", "-A"); g("commit", "-q", "-m", "base")
    common = subprocess.run(["git", "-C", ROOT, "rev-parse", "--path-format=absolute", "--git-common-dir"],
                            capture_output=True, text=True).stdout.strip()
    if os.path.exists(os.path.join(common, "phasec-pkgreg.sha256")):   # the packages' store registry pin (read only)
        shutil.copy(os.path.join(common, "phasec-pkgreg.sha256"), os.path.join(r0, ".git", "phasec-pkgreg.sha256"))
    stamps, lc = os.path.join(d, "stamps"), os.path.join(r0, "tools", "landcheck")
    relock = lambda: subprocess.run([sys.executable, "-I", os.path.join(r0, "tools", "relock.py"), "--root", r0], check=True)
    f0, f1 = plantable_tables(lk)
    g("config", "merge.phasec-lock.driver", f"{sys.executable} tools/lockmerge.py %O %A %B")
    def branch(name, line, lock=True, frm="master", f=None):
        g("checkout", "-q", "-b", name, frm); append(r0, f or f0, line)
        if lock: relock()
        g("commit", "-q", "-am", name); h = g("rev-parse", "HEAD").stdout.strip(); g("checkout", "-q", "master"); return h
    def check(cand, *extra):
        r = subprocess.run([sys.executable, "-I", lc, cand, "--repo", r0, "--stamp-dir", stamps, "--work-dir", d,
                            "--checks", "G-lock,C-layer", *extra], capture_output=True, text=True, cwd=d)
        h = g("rev-parse", cand).stdout.strip()
        try:
            st = json.load(open(os.path.join(stamps, h + ".json"), encoding="utf-8"))
        except (OSError, ValueError):
            st = {}
        return r, st, h
    verify = lambda h: subprocess.run([sys.executable, "-I", lc, "--verify", h, "--repo", r0, "--stamp-dir", stamps],
                                      capture_output=True, text=True)
    def expect(name, ok, detail):
        print(f"{'PASS' if ok else 'MISS'} landcheck: {name}")
        if not ok: FAILS.append(f"landcheck {name}: {detail}")
    good = branch("good", "# landcheck plant good\n")
    r, st, h = check("good")
    expect("a relocked branch: PASS stamp (merged = commit, ff, checker = its lock)",
           r.returncode == 0 and st.get("result") == "PASS" and st.get("merged") == h and st.get("ff") is True
           and st.get("checks", {}).get("G-lock") == "OK", f"rc {r.returncode} {r.stdout[-400:]}{r.stderr[-400:]} {st}")
    vr = verify(h)
    expect("a subset stamp (--checks) never verifies", vr.returncode != 0 and "subset" in vr.stdout, vr.stdout)
    st2 = dict(st, subset=False)
    write(stamps, h + ".json", json.dumps(st2))
    vr = verify(h)
    expect("a full PASS stamp verifies", vr.returncode == 0, vr.stdout)
    write(stamps, h + ".json", json.dumps(dict(st2, checker="0" * 64)))
    vr = verify(h)
    expect("a stamp whose checker is not the commit's lock is refused", vr.returncode != 0 and "checker" in vr.stdout, vr.stdout)
    write(stamps, h + ".json", json.dumps(st2))
    bad = branch("bad", "# landcheck plant bad (no relock)\n", lock=False)
    r, st, hb = check("bad")
    expect("a locked file changed without relock: FAIL stamp, G-lock named",
           r.returncode != 0 and st.get("result") == "FAIL" and str(st.get("checks", {}).get("G-lock", "")).startswith("FAIL"),
           f"rc {r.returncode} {st}")
    vr = verify(hb)
    expect("a FAIL stamp is refused", vr.returncode != 0 and "result" in vr.stdout, vr.stdout)
    write(stamps, hb + ".json", json.dumps(dict(st2)))        # good's stamp copied under bad's name
    vr = verify(hb)
    expect("another commit's PASS stamp is refused", vr.returncode != 0 and "commit" in vr.stdout, vr.stdout)
    g("checkout", "-q", "master"); append(r0, f1, "# landcheck plant master moved\n"); relock(); g("commit", "-q", "-am", "m2")
    r, st, hc = check("good")
    expect("a candidate that no longer descends from master: checked via --no-ff, stamp ff false, not landable",
           st.get("ff") is False and st.get("merged") not in (None, hc) and verify(hc).returncode != 0, f"rc {r.returncode} {st}")
    conf = branch("conf", "# landcheck plant conflicting\n", frm="master~1", f=f1)   # same spot as master's m2
    r, st, _ = check("conf")
    expect("a merge conflict with master: FAIL stamp at merge",
           r.returncode != 0 and st.get("checks", {}).get("merge") == "FAIL" and st.get("result") == "FAIL", f"{st}")
    r, st, _ = check("master", "--built", os.path.join(d, "nowhere"))
    expect("--built that is not the merged commit: FAIL", r.returncode != 0 and any("--built" in e for e in st.get("errors", [])), f"{st}")
    # sve-v (stack 7): run from inside the --built tree (cwd = the tree, scratch under it) the scratch dir is not
    # dirt; a real stray file still is. The built tree here is a clean worktree at master (no build: G-lock,C-layer)
    bt = os.path.join(d, "bt"); g("worktree", "add", "-q", "--detach", bt, "master")
    for wdargs in ([], ["--work-dir", os.path.join(bt, ".lake")], ["--work-dir", os.path.join(d, "outside")]):
        rr = subprocess.run([sys.executable, "-I", lc, "master", "--repo", r0, "--stamp-dir", stamps, "--built", ".",
                             "--checks", "G-lock,C-layer", *wdargs], capture_output=True, text=True, cwd=bt)
        expect(f"--built . from inside the built tree {'(work dir ' + os.path.basename(wdargs[1]) + ')' if wdargs else '(default work dir)'}: PASS, semantic ran",
               rr.returncode == 0 and "semantic ran" in rr.stdout, rr.stdout[-300:] + rr.stderr[-300:])
    rr = subprocess.run([sys.executable, "-I", lc, "master", "--repo", r0, "--stamp-dir", stamps, "--built", ".",
                         "--work-dir", bt, "--checks", "G-lock,C-layer"], capture_output=True, text=True, cwd=bt)
    expect("--built with --work-dir the built tree's root (not .lake/): refused",
           rr.returncode != 0 and "not under its .lake" in rr.stdout + rr.stderr, rr.stdout[-300:] + rr.stderr[-300:])
    write(bt, "stray.txt", "x")
    rr = subprocess.run([sys.executable, "-I", lc, "master", "--repo", r0, "--stamp-dir", stamps, "--built", ".",
                         "--checks", "G-lock,C-layer"], capture_output=True, text=True, cwd=bt)
    expect("--built tree with a stray file: still dirty, FAIL", rr.returncode != 0 and "(dirty)" in rr.stderr,
           rr.stdout[-300:] + rr.stderr[-300:])
    os.remove(os.path.join(bt, "stray.txt"))
    # reviewer-2 M1: a tracked subdirectory as the work dir, with a dirty tracked file in it, must not pass
    sub = os.path.dirname(f0); append(bt, f0, "# landcheck plant: uncommitted edit\n")
    rr = subprocess.run([sys.executable, "-I", lc, "master", "--repo", r0, "--stamp-dir", stamps, "--built", ".",
                         "--work-dir", sub, "--checks", "G-lock,C-layer"], capture_output=True, text=True, cwd=bt)
    expect("--built with --work-dir a tracked subdir (dirty file in it): refused",
           rr.returncode != 0 and "not under its .lake" in rr.stdout + rr.stderr, rr.stdout[-300:] + rr.stderr[-300:])
    g("worktree", "remove", "--force", bt)
    # the hook's stamp check (tools/reference-transaction.sh landcheck_ok), sourced as test-hook-store does
    fn = subprocess.run(["sed", "-n", "/^landcheck_ok()/,/^}/p", os.path.join(ROOT, "tools", "reference-transaction.sh")],
                        capture_output=True, text=True).stdout
    hook = lambda c: subprocess.run(["bash", "-c", fn + '\nlandcheck_ok "$1" "$2"', "x", c, os.path.join(r0, ".git")],
                                    capture_output=True, text=True, cwd=r0, env=dict(env, PHASEC_LANDCHECK_DIR=stamps))
    write(stamps, h + ".json", json.dumps(st2))               # good's full stamp again (the non-ff run replaced it)
    hr = hook(h)
    expect("hook landcheck_ok admits a valid PASS stamp", hr.returncode == 0 and "PASS" in hr.stdout, hr.stdout + hr.stderr)
    hr = hook(hb)
    expect("hook landcheck_ok refuses a wrong stamp", hr.returncode != 0, hr.stdout + hr.stderr)
    g("checkout", "-q", "-b", "nolc", "master"); g("rm", "-q", "tools/landcheck"); g("commit", "-q", "-m", "nolc")
    hn = g("rev-parse", "HEAD").stdout.strip(); g("checkout", "-q", "master")
    write(stamps, hn + ".json", json.dumps(dict(st2, commit=hn, merged=hn)))
    hr = hook(hn)
    expect("hook landcheck_ok refuses a commit without tools/landcheck (an empty script would exit 0)",
           hr.returncode != 0 and "no tools/landcheck" in hr.stdout, hr.stdout + hr.stderr)

own_rmtree(BASE)   # this process's scratch dir only
for f in FAILS:
    print("FAILED " + f)
print(f"test-gates: {'OK' if not FAILS else str(len(FAILS)) + ' failures'}")
sys.exit(1 if FAILS else 0)
