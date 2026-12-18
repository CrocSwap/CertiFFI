#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""phasec admission checks (PHASE-C-ARCH §3; Doug D1700, D1715; lane 4, sve-c).

Every check ENFORCES (D527: a check either enforces or does not exist). There are no allowlists:
every count starts at 0. Fail-closed: a check that cannot decide fails the land.
Run by the land hook (tools/reference-transaction.sh) on the exact new commit:
    python3 tools/gates.py --root <worktree>
Exit 0 iff every check passes. Output: one line per check, `NAME: OK|FAIL n <seconds> s`, then the
violations, then `total`.

Written new for phasec. The archive's certpass_check.py (certiffi-audit pipeline-d1519) and OSWitness
tools/gates.py were read as references only.

C-card replaces the interim C-card0 quarantine (lands with ProgramCardV1 / B2; boss D527).
"""
import argparse, ast, datetime, json, os, re, shutil, subprocess, sys, time

# ---------------------------------------------------------------- the source tree

LIB = "CertiFFI"
DEPS = ("IsaWitness", "OSWitness")          # the only packages CertiFFI may require (§2)
# Package roots that no CertiFFI module may import whole (C-importall).
DEP_ROOTS = ("IsaWitness", "OSWitness", "ArmFull", "ArmCert", "Sail")

IMPORT_RE = re.compile(r"^(?P<pub>public\s+)?(?P<meta>meta\s+)?import\s+(?P<all>all\s+)?(?P<mod>[A-Za-z_][\w.'«»]*)\s*$")


def strip_comments(text):
    """Remove `--` line comments and (nested) `/- -/` block comments, keeping line numbers."""
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        if text.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth and text.startswith("-/", i):
            depth -= 1; i += 2; continue
        c = text[i]
        if depth:
            if c == "\n": out.append(c)
            i += 1; continue
        if text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
            continue
        if c == '"':                       # skip string literals (a `--` inside one is not a comment)
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append(text[i:j + 1]); i = j + 1; continue
        out.append(c); i += 1
    return "".join(out)


class Module:
    def __init__(self, rel, raw):
        self.rel = rel
        self.name = rel[:-5].replace(os.sep, ".")
        self.raw = raw
        self.src = strip_comments(raw)
        self.imports = []                  # (line, module, public, all)
        self.header_ok = True
        body_started = False
        for ln, line in enumerate(self.src.splitlines(), 1):
            s = line.strip()
            if not s or s == "module" or s.startswith("prelude"):
                continue
            m = IMPORT_RE.match(s)
            if m and not body_started:
                self.imports.append((ln, m["mod"], bool(m["pub"]), bool(m["all"])))
            elif m:
                self.header_ok = False     # an import after the header: Lean rejects it; so do we
            else:
                body_started = True
        self.body = "\n".join(l for l in self.src.splitlines()
                              if l.strip() and not IMPORT_RE.match(l.strip()) and l.strip() != "module")

    @property
    def parts(self):
        return self.name.split(".")


def parse(root):
    mods = []
    base = os.path.join(root, LIB)
    if not os.path.isdir(base):
        return mods
    for d, _, fs in os.walk(base):
        for f in sorted(fs):
            if f.endswith(".lean"):
                rel = os.path.relpath(os.path.join(d, f), root)
                with open(os.path.join(root, rel), encoding="utf-8") as h:
                    mods.append(Module(rel, h.read()))
    return sorted(mods, key=lambda m: m.rel)


# ---------------------------------------------------------------- lake metadata

def read_toml(path):
    try:
        import tomllib
    except ImportError:                    # Python < 3.11: fail closed
        raise RuntimeError("tomllib unavailable (Python >= 3.11 required)")
    with open(path, "rb") as f:
        return tomllib.load(f)


def read_json(path):
    import json
    with open(path, encoding="utf-8") as f:
        return json.load(f)


HEX40 = re.compile(r"^[0-9a-f]{40}$")


def g_dep(root, mods):
    """G-dep (carried): CertiFFI requires exactly IsaWitness and OSWitness (§2; OSWitness may still be
    absent), each from a git source pinned to a full 40-hex commit. lake-manifest.json lists each
    required package at that same rev. Every other manifest package is a dependency of a required
    package, at the rev that package's own manifest pins, or a path package inside a required
    package. No Mathlib, no other package. lakefile.lean is refused (only lakefile.toml is read)."""
    v = []
    if os.path.exists(os.path.join(root, "lakefile.lean")):
        v.append("lakefile.lean present (only lakefile.toml is allowed)")
    try:
        lf = read_toml(os.path.join(root, "lakefile.toml"))
        man = read_json(os.path.join(root, "lake-manifest.json"))
    except Exception as e:
        return v + [f"cannot read lake metadata: {e}"]
    reqs = {}
    for r in lf.get("require", []):
        n = r.get("name")
        if n not in DEPS:
            v.append(f"require {n!r}: CertiFFI may require only {', '.join(DEPS)}")
            continue
        if n in reqs:
            v.append(f"require {n!r} twice")
        if "git" not in r or not HEX40.match(str(r.get("rev", ""))):
            v.append(f"require {n!r}: must be git with a full 40-hex rev")
        reqs[n] = r.get("rev")
    if "IsaWitness" not in reqs:
        v.append("require IsaWitness missing")
    pk = {p.get("name"): p for p in man.get("packages", [])}
    for n, rev in reqs.items():
        p = pk.get(n)
        if p is None:
            v.append(f"manifest: required package {n!r} missing")
        elif p.get("type") != "git" or p.get("rev") != rev:
            v.append(f"manifest: {n!r} at {p.get('rev')} ({p.get('type')}), lakefile pins {rev}")
    # transitive packages: pinned by a required package's own manifest, or a path inside a required
    # package. A package CertiFFI requires directly must have the same rev in every dependency's
    # manifest (one IsaWitness for OSWitness and CertiFFI).
    owners = {}
    for n in reqs:
        sub = os.path.join(root, ".lake", "packages", n, "lake-manifest.json")
        if os.path.exists(sub):
            for p in read_json(sub).get("packages", []):
                owners.setdefault(p.get("name"), []).append((n, p))
    for n, lst in owners.items():
        if n in reqs:
            for owner, q in lst:
                if q.get("type") != "git" or q.get("rev") != reqs[n]:
                    v.append(f"manifest of {owner}: {n} at {q.get('rev')}, CertiFFI pins {reqs[n]}")
    pkroot = os.path.normpath(os.path.join(root, ".lake", "packages"))
    for n, p in pk.items():
        if n in reqs:
            continue
        if n not in owners:
            v.append(f"manifest: package {n!r} is not required by CertiFFI or by a required package")
            continue
        if p.get("type") == "git":
            for owner, q in owners[n]:
                if p.get("rev") != q.get("rev"):
                    v.append(f"manifest: {n!r} at {p.get('rev')}, {owner} pins {q.get('rev')}")
        elif p.get("type") == "path":
            d = os.path.normpath(os.path.join(root, p.get("dir", "")))
            if not any(d.startswith(os.path.join(pkroot, r) + os.sep) for r in reqs):
                v.append(f"manifest: path package {n!r} at {p.get('dir')} is outside every required package")
        else:
            v.append(f"manifest: package {n!r} has type {p.get('type')!r}")
    return v + zombie_imports(root, mods, reqs)


def zombie_imports(root, mods, reqs):
    """D2315 (Doug; burn-3 15:17Z; reviewer-2 15:28Z): every import of a module of a required package (IsaWitness.*,
    OSWitness.*) names a module whose .lean exists, under that package's library root (<Name>.lean, <Name>/), at the package's
    pinned 40-hex rev. A sealed store can carry the outputs of deleted modules (Lake never removes outputs: 1216
    such modules in isaw-pkg-142c67db0e7), and an import of one would resolve against its stale olean where a cold
    build fails. Read from the git objects of the package checkout at the pin; fails closed when the rev is missing,
    not 40-hex, or unreadable."""
    v = []
    for name in DEPS:
        users = [(m, ln, imp) for m in mods for ln, imp, _, _ in m.imports
                 if imp == name or imp.startswith(name + ".")]
        if not users:
            continue
        rev = reqs.get(name)
        if not rev or not HEX40.match(str(rev)):
            v.append(f"zombie-import check: {len(users)} import(s) of {name} but no 40-hex pinned rev ({rev!r})")
            continue
        pkg = os.path.join(root, ".lake", "packages", name)
        r = subprocess.run(["git", "-C", pkg, "ls-tree", "-r", "--name-only", rev, "--", name + "/", name + ".lean"],
                           capture_output=True, text=True)
        if r.returncode:
            v.append(f"zombie-import check: cannot list {name} at {rev[:12]} ({r.stderr.strip()[:100]})")
            continue
        have = {f[:-len(".lean")].replace("/", ".") for f in r.stdout.splitlines() if f.endswith(".lean")}
        v += [f"{m.rel}:{ln}: imports {imp}, which has no source at the pinned {name} {rev[:12]} "
              f"(a deleted module; only a stale olean could satisfy it)"
              for m, ln, imp in users if imp not in have]
    return v


# ---------------------------------------------------------------- C-layer

# Lane ranks, bottom to top (§3 C-layer). A module's lane is the first path component (after
# CertiFFI.Generic or CertiFFI.Programs.<prog>) that names one; a module in no ranked lane (shared
# Generic libraries such as Cycle or Abi) is at the bottom, rank 0.
LANE_RANK = {"Card": 0, "Function": 1, "Join": 2, "Program": 3}


def lane_rank(name):
    for c in name.split("."):
        if c in LANE_RANK:
            return LANE_RANK[c]
    return 0


def lakefile_mentions_certiffi(path):
    try:
        with open(path, encoding="utf-8") as f:
            return re.search(r"\bCertiFFI\b", f.read()) is not None
    except OSError:
        return False


def c_layer(root, mods):
    """C-layer (graph): no import edge points upward (Card < Function < Join < Program), and neither
    IsaWitness nor OSWitness (nor any package under .lake/packages) requires CertiFFI. Also: every
    module's imports are in its header."""
    v = []
    local = {m.name for m in mods}
    for m in mods:
        if not m.header_ok:
            v.append(f"{m.rel}: import after the module header")
        r = lane_rank(m.name)
        for ln, imp, _, _ in m.imports:
            if imp in local and lane_rank(imp) > r:
                v.append(f"{m.rel}:{ln}: upward import {imp} (lane rank {lane_rank(imp)} > {r})")
    pkgs = os.path.join(root, ".lake", "packages")
    if os.path.isdir(pkgs):
        for d, ds, fs in os.walk(pkgs):
            ds[:] = [x for x in ds if x not in (".lake", ".git")]
            for f in fs:
                if f in ("lakefile.toml", "lakefile.lean") and lakefile_mentions_certiffi(os.path.join(d, f)):
                    v.append(f"{os.path.relpath(os.path.join(d, f), root)}: a dependency names CertiFFI")
    return v


# ---------------------------------------------------------------- C-importall

def dep_source(root, mod):
    """The source file of a dependency module, searched in the required packages (and their path
    packages); None if not found."""
    rel = mod.replace(".", os.sep) + ".lean"
    pk = os.path.join(root, ".lake", "packages")
    if not os.path.isdir(pk):
        return None
    for p in sorted(os.listdir(pk)):
        for base in (os.path.join(pk, p), os.path.join(pk, p, "model")):
            f = os.path.join(base, rel)
            if os.path.exists(f):
                return f
    return None


def is_aggregate(src):
    """A module with imports and no declarations of its own."""
    s = strip_comments(src)
    body = [l for l in s.splitlines() if l.strip() and l.strip() != "module" and not IMPORT_RE.match(l.strip())]
    has_imports = any(IMPORT_RE.match(l.strip()) for l in s.splitlines())
    return has_imports and not body


def c_importall(root, mods):
    """C-importall (graph): no `import all`; no import of a whole-library root (IsaWitness,
    OSWitness, the model roots, CertiFFI, CertiFFI.Generic, CertiFFI.Programs, a program root
    CertiFFI.Programs.<p>, or a lane root CertiFFI.Generic.<lane>); no import of an aggregate module
    (imports only, no declarations), local or in a dependency. A local module that is itself an
    aggregate fails too. A dependency module whose source cannot be found fails (fail-closed)."""
    v = []
    local = {m.name: m for m in mods}
    for m in mods:
        if is_aggregate(m.raw):
            v.append(f"{m.rel}: aggregate module (imports only)")
        for ln, imp, _, al in m.imports:
            p = imp.split(".")
            if al:
                v.append(f"{m.rel}:{ln}: `import all {imp}`")
            if imp in DEP_ROOTS or imp == LIB or imp in (f"{LIB}.Generic", f"{LIB}.Programs") \
                    or (p[:2] == [LIB, "Programs"] and len(p) == 3) or (p[:2] == [LIB, "Generic"] and len(p) == 3):
                v.append(f"{m.rel}:{ln}: import of a library root {imp}")
                continue
            if imp in local:
                continue                   # a local aggregate is reported on its own file
            if p[0] in ("Init", "Lean", "Std", "Lake"):
                continue                   # the toolchain
            f = dep_source(root, imp)
            if f is None:
                v.append(f"{m.rel}:{ln}: cannot find the source of {imp}")
                continue
            with open(f, encoding="utf-8") as h:
                if is_aggregate(h.read()):
                    v.append(f"{m.rel}:{ln}: import of an aggregate module {imp}")
    return v


# ---------------------------------------------------------------- C-generic (graph + literal)

def read_programs(root):
    """tools/programs.tsv: program, elf_sha256, symbol_prefix (header line first)."""
    rows = []
    with open(os.path.join(root, "tools", "programs.tsv"), encoding="utf-8") as f:
        lines = [l.rstrip("\n") for l in f if l.strip()]
    for l in lines[1:]:
        c = l.split("\t")
        if len(c) != 3 or not re.fullmatch(r"[0-9a-f]{64}", c[1]) or not c[2]:
            raise ValueError(f"programs.tsv: bad row {l!r}")
        rows.append(c)
    return rows


def c_generic_graph(root, mods):
    """C-generic, graph and literal parts (the semantic part runs with the other semantic checks):
    no CertiFFI.Generic module imports CertiFFI.Programs.*, and no Generic source (comments
    included) contains a registered program's ELF digest (full, or its first 8 hex digits) or symbol
    prefix (tools/programs.tsv)."""
    try:
        progs = read_programs(root)
    except Exception as e:
        return [f"cannot read tools/programs.tsv: {e}"]
    v = []
    for m in mods:
        if m.parts[:2] != [LIB, "Generic"]:
            continue
        for ln, imp, _, _ in m.imports:
            if imp.split(".")[:2] == [LIB, "Programs"]:
                v.append(f"{m.rel}:{ln}: Generic imports {imp}")
        low = m.raw.lower()
        for prog, digest, prefix in progs:
            for lit in (digest, digest[:8]):
                i = low.find(lit)
                if i >= 0:
                    v.append(f"{m.rel}:{m.raw.count(chr(10), 0, i) + 1}: digest of {prog}")
                    break
            i = m.raw.find(prefix)
            if i >= 0:
                v.append(f"{m.rel}:{m.raw.count(chr(10), 0, i) + 1}: symbol prefix {prefix} of {prog}")
    return v



def c_regress(root, mods):
    """C-regress (D2177 STEP A acceptance, reviewer-2): every Lean regression file listed in
    tools/regressions.tsv (path relative to root, under tools/; note) elaborates against the built
    tree (`lake env lean -DwarningAsError=true`, nothing written under root). A listed file that is
    missing, outside tools/, or not a .lean file fails; an empty registry passes."""
    import subprocess
    path = os.path.join(root, "tools", "regressions.tsv")
    if not os.path.exists(path):
        return []
    try:
        rows = read_tsv(path, 2)
    except Exception as e:
        return [f"cannot read tools/regressions.tsv: {e}"]
    lake = shutil.which("lake") or os.path.expanduser("~/.elan/bin/lake")
    v = []
    for rel, _ in rows:
        f = os.path.realpath(os.path.join(root, rel))
        if not (f.startswith(os.path.join(os.path.realpath(root), "tools") + os.sep)
                and f.endswith(".lean")):
            v.append(f"tools/regressions.tsv: {rel}: not a .lean file under tools/")
            continue
        if not os.path.isfile(f):
            v.append(f"tools/regressions.tsv: {rel}: missing")
            continue
        if ARGS.no_semantic:   # Doug D2452: elaboration needs the built tree; the registry checks above still run
            v.append(f"INFO {rel}: elaboration not run (--no-semantic: tools/landcheck without a built tree; "
                     "the land hook runs it)")
            continue
        try:
            r = subprocess.run([lake, "env", "lean", "-DwarningAsError=true", f], cwd=root,
                               capture_output=True, text=True, timeout=120)
        except subprocess.TimeoutExpired:
            v.append(f"{rel}: regression run timed out (120 s)")
            continue
        if r.returncode != 0:
            errs = [l for l in (r.stdout + r.stderr).splitlines() if "error" in l] or ["(no output)"]
            v.append(f"{rel}: regression fails: {errs[0][:300]}")
    return v


# ---------------------------------------------------------------- semantic checks (one Lean run)

STD3 = ("propext", "Classical.choice", "Quot.sound")
_SEM = {}


def semantic(root, mods):
    """Run tools/semantic.lean.in once over every built CertiFFI module; return
    (lines, error or None). Every local module must have its .olean (build first)."""
    key = root
    if key in _SEM:
        return _SEM[key]
    if ARGS.no_semantic:   # Doug D2452 landcheck without a built tree: an INFO line, never a pass (the hook runs it)
        _SEM[key] = ([], "INFO semantic part not run (--no-semantic: tools/landcheck without a built tree; "
                         "the land hook runs it)")
        return _SEM[key]
    import shutil, subprocess, tempfile
    olean = lambda m: os.path.join(root, ".lake", "build", "lib", "lean", *m.split(".")) + ".olean"
    missing = [m.name for m in mods if not os.path.exists(olean(m.name))]
    if missing:
        _SEM[key] = ([], "no .olean for " + ", ".join(missing) + " (build first)")
        return _SEM[key]
    with open(os.path.join(root, "tools", "semantic.lean.in"), encoding="utf-8") as f:
        body = f.read()
    # Doug D2143: every check of the run in one #phasec_all block, G-exec first: the later checks
    # read the dependency map its closure walk builds (tools/semantic.lean.in); checks and order unchanged
    body += "\n#phasec_all\n#phasec_semantic\n"
    try:
        claims, premises, heads = read_claims(root)
    except Exception as e:
        _SEM[key] = ([], f"cannot read the claim registry: {e}")
        return _SEM[key]
    q = lambda xs: ", ".join('"' + x + '"' for x in xs)
    status = claim_status(root)
    body += "".join(f"\n#phasec_claim {thm} {shape} [{q(premises)}] [{q(heads)}] [{q(pl)}] \"{status[thm]}\"\n"
                    for thm, shape, pl in claims)
    witness = claim_witness(root)   # Doug D2084: each named witness against its generated type
    unex = claim_unexercised(root)
    expired = expired_claims(WITNESS_EXEMPT_IDS, run_date())   # Doug D2301: NOT CITABLE, as SUSPENDED
    # every citable status (PROVED, PROVED:<stub>; review-citable LOW) becomes NOT CITABLE; OPEN is not citable anyway
    eff = {c: ("SUSPENDED" if c in expired and status[c] not in ("OPEN", "SUSPENDED") else status[c]) for c in status}
    body += "".join(f"\n#phasec_witness {thm} {witness[thm]} \"{eff[thm]}\" [{q(unex[thm])}] [{q(WITNESS_EXEMPT_GUARDS)}]"
                    f" [{q(['|'.join(e) for e in WITNESS_EXEMPT_IDS.get(thm, ())])}]\n"
                    for thm, _, _ in claims if witness[thm] != "-")
    try:   # statement theorems (burn-3 MED-1): listed, never inferred from a name
        stmts = [r[0] for r in read_tsv(os.path.join(root, "tools", "card-statements.tsv"), 2)]
        if any(not re.fullmatch(r"[A-Za-z_][\w.']*", s) for s in stmts):
            raise ValueError("bad name in tools/card-statements.tsv")
    except Exception as e:
        _SEM[key] = ([], f"cannot read tools/card-statements.tsv: {e}")
        return _SEM[key]
    body += "\n#phasec_claim_cover [" + ", ".join(c for c, _, _ in claims) + "] [" + \
        ", ".join(sorted({s for _, s, _ in claims} | {c for c, _, _ in claims if status[c] == "OPEN"})) + \
        "] [" + ", ".join(stmts) + "]\n"
    try:
        cardm, defm = read_card_interface(root)
        defm, nocite = local_defs(defm)
        oswm = [r[0] for r in read_tsv(os.path.join(root, "tools", "oswitness-interface.tsv"), 2)]
        oswc = read_osw_constants(root)
        cardc = read_card_constants(root)
    except Exception as e:
        _SEM[key] = ([], f"cannot read the interface lists: {e}")
        return _SEM[key]
    body += f"\n#phasec_card {CARD_VOCAB_DEPTH} [{', '.join(cardm)}] [{', '.join(oswm)}] [{', '.join(defm)}]" \
            f" [{', '.join(c for c, _ in oswc)}] [{', '.join(m for _, m in oswc)}]" \
            f" [{', '.join(c for c, _ in cardc)}] [{', '.join(m for _, m in cardc)}]\n"
    body += f"\n#phasec_nocite [{', '.join(nocite)}] [{', '.join(c for c, _, _ in claims)}]\n"
    body += f"\n#phasec_premise_proved [{q(heads)}]\n"
    opened = [c for c, _, _ in claims if status[c] == "OPEN"]
    if opened:   # Doug D2052 (reviewer-3): an OPEN stub is not proved yet and is not citable
        body += f"\n#phasec_open [{', '.join(opened)}]\n"
    suspended = [c for c, _, _ in claims if eff[c] == "SUSPENDED"]
    if suspended:   # boss 08:45Z: NOT CITABLE until Doug re-rules
        body += f"\n#phasec_suspended [{', '.join(suspended)}]\n"
    body += "\n#phasec_all_end\n"
    lake = shutil.which("lake") or os.path.expanduser("~/.elan/bin/lake")
    with tempfile.TemporaryDirectory(prefix="phasec-sem-") as td:   # nothing is written under root
        gen = os.path.join(td, "PhasecSemantic.lean")
        with open(gen, "w", encoding="utf-8") as f:
            f.write("import Lean\n" + "".join(f"import {m.name}\n" for m in mods) +
                    "".join(f"import {m}\n" for m in dict.fromkeys(cardm + defm + [m for _, m in cardc])) + body)
        try:
            r = subprocess.run([lake, "env", "lean", gen], cwd=root, capture_output=True, text=True,
                               timeout=170)
        except subprocess.TimeoutExpired:
            _SEM[key] = ([], "semantic run timed out (170 s)")
            return _SEM[key]
    out = (r.stdout + r.stderr).splitlines()
    done = [l for l in out if "SEM DONE" in l]
    err = None if (r.returncode == 0 and done) else \
        "semantic run did not complete: " + " | ".join(l for l in out[-3:])
    if err is None and not any("SEM COVER DONE" in l for l in out):
        err = "C-claim reverse check did not complete"
    if err is None and not any("SEM CARD DONE" in l for l in out):
        err = "C-card check did not complete"
    if err is None and not any("SEM NOCITE DONE" in l for l in out):
        err = "C-card no-cite check did not complete"
    if err is None and any(s == "OPEN" for s in claim_status(root).values()) and \
            not any("SEM OPEN DONE" in l for l in out):
        err = "C-claim OPEN-stub check did not complete"
    if err is None and (any(s == "SUSPENDED" for s in claim_status(root).values())
                        or expired_claims(WITNESS_EXEMPT_IDS, run_date())) and \
            not any("SEM SUSPENDED DONE" in l for l in out):
        err = "C-claim SUSPENDED no-cite check did not complete"
    if err is None and not any("SEM PROVED DONE" in l for l in out):
        err = "C-claim proved-premise check did not complete"
    if err is None:
        for thm, _, _ in claims:
            if not any(f"SEM CLAIM DONE {thm} " in l for l in out):
                err = f"C-claim check of {thm} did not complete"
            elif witness[thm] != "-" and not any(f"SEM WITNESS DONE {thm} " in l for l in out):
                err = f"C-claim witness check of {thm} did not complete"
    _SEM[key] = ([l.split("SEM ", 1)[1] for l in out if "SEM " in l and "DONE" not in l], err)
    return _SEM[key]


def sem_bad(root, mods, check):
    lines, err = semantic(root, mods)
    if err:
        return [err]
    tag = check + " BAD "
    return [l[len(tag):] for l in lines if l.startswith(tag)]


def c_generic(root, mods):
    """C-generic: the graph and literal parts (c_generic_graph), then the semantic part: no Generic
    constant's type or value mentions a constant defined in a Programs module."""
    return c_generic_graph(root, mods) + sem_bad(root, mods, "C-generic")


def program_lane(name):
    """(program, lane) of a CertiFFI.Programs.<p>.<lane>... module, else None."""
    p = name.split(".")
    if p[:2] != [LIB, "Programs"] or len(p) < 4:
        return None
    return (p[2], p[3])


def c_thin(root, mods):
    """C-thin. Graph: an import from one Programs lane into ANOTHER (another program, or another lane
    of the same program) targets a module with an `Interface` component. CertiFFI.Generic.* may be
    imported from anywhere (sve-v 2026-12-16). Semantic: an Interface module declares no theorem,
    instance, opaque or axiom."""
    v = []
    local = {m.name for m in mods}
    for m in mods:
        a = program_lane(m.name)
        if a is None:
            continue
        for ln, imp, _, _ in m.imports:
            b = program_lane(imp)
            if imp in local and b is not None and b != a and "Interface" not in imp.split("."):
                v.append(f"{m.rel}:{ln}: cross-lane import {imp} is not an Interface module")
    return v + sem_bad(root, mods, "C-thin")


def c_split(root, mods):
    """C-split: a Defs/Interface module declares no proof-carrying (Prop-typed) constant; a Proofs
    module declares no non-private def, abbrev, opaque, inductive or structure."""
    return sem_bad(root, mods, "C-split")


def read_tsv(path, ncols):
    with open(path, encoding="utf-8") as f:
        lines = [l.rstrip("\n") for l in f if l.strip()]
    out = []
    for l in lines[1:]:
        c = l.split("\t")
        if len(c) != ncols or not all(x.strip() for x in c):
            raise ValueError(f"{os.path.basename(path)}: bad row {l!r}")
        out.append(c)
    return out


PROGRAM_PREMISE_COLS = 10   # D2461 P5/P6 (tools/program-premises/gen.py): premises.tsv's 8 columns + tie, relation


def program_premises(root):
    """D2461 P7 (boss D2473): the generated program premise sets, {id: (program, row)}.
    tools/program-premises/sets.tsv (program, elf_sha256, facts, family) selects each set; its sha must be the
    program's pin in tools/programs.tsv. tools/programs/<program>/premises.tsv has PROGRAM_PREMISE_COLS columns
    (id, kind, constant, statement, owner, evidence, verdict, level, tie, relation); every row's level is
    'program' (a deployment fact never sits in a program set: note rule L4) and its kind a PREMISE_KINDS kind
    other than v1deploy-param. An id in two sets is refused. No sets.tsv: no sets (the pre-D2461 layout).
    gen.py --check (byte equality with a regeneration) stays the generator's own check."""
    t = os.path.join(root, "tools")
    sp = os.path.join(t, "program-premises", "sets.tsv")
    if not os.path.isfile(sp):
        return {}
    pins = {r[0]: r[1] for r in read_tsv(os.path.join(t, "programs.tsv"), 3)}
    out = {}
    for prog, sha, _facts, _family in read_tsv(sp, 4):
        if pins.get(prog) != sha:
            raise ValueError(f"program-premises/sets.tsv: {prog} {sha[:8]} is not its tools/programs.tsv pin")
        for r in read_tsv(os.path.join(t, "programs", prog, "premises.tsv"), PROGRAM_PREMISE_COLS):
            pid, kind, level = r[0], r[1], r[7]
            if kind not in PREMISE_KINDS or kind == "v1deploy-param":
                raise ValueError(f"programs/{prog}/premises.tsv: {pid}: kind {kind!r} is not a program premise kind")
            if level != "program":
                raise ValueError(f"programs/{prog}/premises.tsv: {pid}: level {level!r} in a program set (must be 'program')")
            if pid in out:
                raise ValueError(f"programs/{prog}/premises.tsv: {pid} is also in the {out[pid][0]} set")
            out[pid] = (prog, r)
    return out


CARD_KINDS = ("card", "defs")


def read_card_constants(root):
    """tools/card-constants.tsv (boss 19:33Z, Doug's per-definition precedent): constant, module, note.
    A per-definition card interface row: the IsaWitness constant seeds the card vocabulary V and is
    citable, and its module may be imported by a CertiFFI.Generic.Card module; the module's other
    declarations are not admitted (unlike a module row of tools/card-interface.tsv). C-card checks in
    Lean that the constant is declared in that module."""
    rows = read_tsv(os.path.join(root, "tools", "card-constants.tsv"), 3)
    for c, m, _ in rows:
        if not (re.fullmatch(r"[A-Za-z_][\w'.!?]*", c) and re.fullmatch(r"[A-Za-z_]\w*(\.[A-Za-z_]\w*)*", m)
                and m.split(".")[0] in ISA_ROOTS):
            raise ValueError(f"card-constants.tsv: bad row {c!r} {m!r}")
    return [(c, m) for c, m, _ in rows]


def read_osw_constants(root):
    """tools/oswitness-constants.tsv (Doug 17:56Z): constant, module, note. A per-definition OSWitness
    interface row: the constant seeds the OSWitness vocabulary O and is citable, and its module may be
    imported; the module's other declarations are not admitted (unlike a module row of
    tools/oswitness-interface.tsv). C-card checks in Lean that the constant is declared in that module."""
    rows = read_tsv(os.path.join(root, "tools", "oswitness-constants.tsv"), 3)
    for c, m, _ in rows:
        if not (re.fullmatch(r"OSWitness(\.[A-Za-z_][\w']*)+", c) and re.fullmatch(r"OSWitness(\.[A-Za-z_]\w*)+", m)):
            raise ValueError(f"oswitness-constants.tsv: bad row {c!r} {m!r}")
    return [(c, m) for c, m, _ in rows]


def read_card_interface(root):
    """tools/card-interface.tsv: module, kind, note. kind `card`: a card module (its theorems are
    citable). kind `defs` (boss C-card (A)): a module there for its vocabulary; none of its theorems is
    citable, and it declares no axiom or opaque (C-card G4). Returns (card modules, defs modules), all of them (card first) in file order.
    A CertiFFI module may be listed only as `defs` (boss 11:2xZ, card_v1 held): a no-cite module,
    checked by `#phasec_nocite`, never part of the IsaWitness vocabulary (see `local_defs`)."""
    rows = read_tsv(os.path.join(root, "tools", "card-interface.tsv"), 3)
    for r in rows:
        if r[1] not in CARD_KINDS:
            raise ValueError(f"card-interface.tsv: kind {r[1]!r} of {r[0]} is not one of {CARD_KINDS}")
        if r[0].split(".")[0] == "CertiFFI" and r[1] != "defs":
            raise ValueError(f"card-interface.tsv: CertiFFI module {r[0]} may only be kind defs (no-cite)")
    return [r[0] for r in rows if r[1] == "card"], [r[0] for r in rows if r[1] == "defs"]


def local_defs(defm):
    """Split the defs modules into (package modules, CertiFFI no-cite modules)."""
    loc = [m for m in defm if m.split(".")[0] == "CertiFFI"]
    return [m for m in defm if m not in loc], loc


NAME_RE = re.compile(r"^[A-Za-z_][\w'.]*$")


# SUSPENDED (boss 08:45Z, D-OVERNIGHT): a proved claim whose by-ruling exemptions await Doug's
# re-ruling for changed content: every check runs as for PROVED, a ruled clause whose hash moved is
# printed as debt (the recorded ruling hash is kept), and the claim is NOT CITABLE (#phasec_suspended)
CLAIM_STATUS = ("PROVED", "OPEN", "PROVED:<stub>", "SUSPENDED")   # Doug D2049 (claim stub lands first), D2052
CLAIM_STATUS_RE = r"PROVED|OPEN|SUSPENDED|PROVED:[A-Za-z_][\w.']*"
# Doug D2084 (enforcing): every claim row names its non-vacuity witness. The step requirement (the
# witness runs at least one card-window step) is designed as a later switch and is OFF: when it is
# turned on, #phasec_witness also requires the witness to be stated through a step-executing
# witness predicate (to be fixed with the realistic witness); until then the check is the
# joint-satisfiability type below.
WITNESS_STEP = False
# Doug D2099/D2157: a witness may leave unexercised only clauses guarded by one of these (a 0-step
# witness does not reach the card window's steps). The guard is necessary, not sufficient: such a
# clause is also ruled by id (WITNESS_EXEMPT_IDS, with its content hash, D2171) or proved vacuous at
# claim level (`id@L`, D2157). Every other guarded clause is exercised.
WITNESS_EXEMPT_GUARDS = ("CertiFFI.Generic.Card.LessThanBit.InWindow",)
# Doug-listed exemptions BY CLAUSE ID for one claim (reviewer-2 (b'): never by clause shape), each with
# its ruling, expiry and the content hash of the clause it was given for (Doug D2171; C-claim prints the
# current hash when it differs: a changed clause needs a re-issued ruling):
# {claim theorem: ((clause id, ruling, until, clause hash), ...)}; `until` is a hard expiry date
# YYYY-MM-DD (Doug D2266): past it C-claim fails, and only a new ruling id moves it. An id here may be
# exempted for that claim even without an exemptable guard; the INFO label names the ruling, and
# C-claim prints a WARN line (debt, reviewer-2) for every entry while it exists. Empty until Doug rules.
WITNESS_EXEMPT_IDS = {   # Doug D2106 + D2157: the two A2 witnesses only; each entry lapses on its date (D2266), or is removed when the executed witness B lands
    "CertiFFI.Programs.Signer.Runtime.card_v1C'_signer": (
        ('hTV→∃k0∃ys∃ks.1.2.2.2.2.1', 'per-step clause unexercised (0 executed steps), by ruling D2484 (top-byte alias fixes, see tools/rulings.tsv)',
         '2026-12-24', '7e918fb09deeae15'),
        ('concl→∃k0∃ys∃ks.1.2.2.2.2.1', 'per-step clause unexercised (0 executed steps), by ruling D2484 (top-byte alias fixes, see tools/rulings.tsv)',
         '2026-12-24', '777cf4ebb23b3c2a'),
        ('hTV→∃k0∃ys∃ks.2→.2.2', 'per-step clause unexercised (0 executed steps), by ruling D2484 (top-byte alias fixes, see tools/rulings.tsv)',
         '2026-12-24', '8e2ee30eeed477a5'),
        ('concl→∃k0∃ys∃ks.2→→.2', 'per-step clause unexercised (0 executed steps), by ruling D2484 (top-byte alias fixes, see tools/rulings.tsv)',
         '2026-12-24', '027c59ac7e333e97'),),
    "CertiFFI.Programs.Signer.Runtime.card_v1C_launched_closed": (
        ('hTV→∃k0∃ys∃ks.1.2.2.2.2.1', 'per-step clause unexercised (0 executed steps), by ruling D2484 (top-byte alias fixes, see tools/rulings.tsv)',
         '2026-12-24', 'ede6a080dc54ea19'),
        ('concl→∃k0∃ys∃ks.1.2.2.2.2.1', 'per-step clause unexercised (0 executed steps), by ruling D2484 (top-byte alias fixes, see tools/rulings.tsv)',
         '2026-12-24', '4744939cade9d30b'),
        ('hTV→∃k0∃ys∃ks.2.2→.2.2', 'per-step clause unexercised (0 executed steps), by ruling D2484 (top-byte alias fixes, see tools/rulings.tsv)',
         '2026-12-24', 'e56fc00f669a3046'),
        ('concl→∃k0∃ys∃ks.2.2→→.2', 'per-step clause unexercised (0 executed steps), by ruling D2484 (top-byte alias fixes, see tools/rulings.tsv)',
         '2026-12-24', '4e757d9fea7b28b6'),),
}
# end WITNESS_EXEMPT_IDS (test-gates plants anchor here)
PREMISE_LEVELS = ("model", "chip", "os-deployment", "program", "retiring")   # D2461 P1 (D2473)
PREMISE_KINDS = ("v1deploy-param", "model-premise", "deployment-premise", "runtime-premise",
                 "firmware-premise")


def read_claims(root):
    """tools/claims.tsv: theorem, statement (the head constant of its conclusion), program, premises
    (comma list: exactly the premises its hypotheses use: Trust, ExecSingleThread, Executes and
    premises.tsv ids; `-` for none), note, status (Doug D2049 claim-first): PROVED (the theorem
    column names a theorem) or OPEN (it names the claim stub: a Prop definition whose value is the
    concrete statement; C-claim checks that statement as it checks a theorem's type), witness
    (Doug D2084): the theorem witnessing that the claim's hypotheses are jointly satisfiable with
    every guarded clause exercised, `-` for none (a C-claim failure); unexercised (D2084 spec v2):
    comma list of the guarded-clause ids the witness does not exercise, `-` for none. The expected
    type is generated from the claim (#phasec_witness).
    tools/premises.tsv: id, kind, constant, statement, owner, evidence, verdict, level.
      level (D2461 P1, boss D2473): model | chip | os-deployment | program | retiring (PREMISE_LEVELS).
      kind v1deploy-param: id is a v1Deploy PROPOSITION parameter name, constant OSWitness.Deploy.v1Deploy;
      kind model-premise:  a premise about the model (Doug), constant its Lean statement or `-`;
      kind deployment-premise: a premise about the deployment (Doug), constant as for model-premise;
      kind runtime-premise: a premise about the language runtime (Doug; S4.1), handled exactly as
        deployment-premise.
      kind firmware-premise: a vendor/firmware-attested premise (Doug D2041; EL3 / secure-firmware
        configuration the deployment cannot observe from EL1/EL0), handled exactly as deployment-premise.
    A constant other than `-` may head a hypothesis of a registered claim (C-claim rule (1)), so it
    must state exactly the premise, not a larger predicate containing it.
    Both hash-locked by G-lock. Returns (claims as (theorem, statement, premise ids), v1Deploy
    parameter names, ["Constant=id", ...] for model/deployment premises)."""
    claims = read_tsv(os.path.join(root, "tools", "claims.tsv"), 8)
    prem = read_tsv(os.path.join(root, "tools", "premises.tsv"), 8)
    for thm, shape, _, pl, _, st, wit, unex in claims:
        if wit != "-" and not NAME_RE.match(wit):
            raise ValueError(f"claims.tsv: {thm}: bad witness {wit!r}")
        if unex != "-" and any(not x or '"' in x or "\\" in x for x in unex.split(",")):
            raise ValueError(f"claims.tsv: {thm}: bad unexercised column {unex!r}")
        if not re.fullmatch(CLAIM_STATUS_RE, st):
            raise ValueError(f"claims.tsv: {thm}: status {st!r} not in {CLAIM_STATUS}")
        if any(not re.fullmatch(r"[A-Za-z0-9_.-]+", x) for x in pl.split(",")):
            raise ValueError(f"claims.tsv: {thm}: bad premises column {pl!r}")
        if not NAME_RE.match(thm) or not NAME_RE.match(shape):
            raise ValueError(f"claims.tsv: bad name in {thm!r} / {shape!r}")
    params, heads = [], []
    for pid, kind, const, *_, level in prem:
        if kind not in PREMISE_KINDS:
            raise ValueError(f"premises.tsv: {pid}: kind {kind!r} not in {PREMISE_KINDS}")
        if level not in PREMISE_LEVELS:
            raise ValueError(f"premises.tsv: {pid}: level {level!r} not in {PREMISE_LEVELS}")
        if kind == "v1deploy-param":
            if not re.fullmatch(r"[A-Za-z_]\w*", pid) or const != "OSWitness.Deploy.v1Deploy":
                raise ValueError(f"premises.tsv: bad v1deploy-param row {pid!r} ({const})")
            params.append(pid)
        elif const != "-":
            if not NAME_RE.match(const):
                raise ValueError(f"premises.tsv: {pid}: bad constant {const!r}")
            heads.append(f"{const}={pid}")
    # D2461 P7: the program sets' rows are premises too. During the migration an id may still be in
    # premises.tsv (until P8 retires it there); then kind, constant and verdict must agree (reviewer-2 LOW-1:
    # P8 must not silently swap a verdict), and it counts once. Statement/evidence text may differ (split halves).
    have = {r[0]: r for r in prem}
    for pid, (prog, r) in program_premises(root).items():
        if pid in have:
            if have[pid][1:3] != r[1:3]:
                raise ValueError(f"programs/{prog}/premises.tsv: {pid}: kind/constant {r[1:3]} differ from premises.tsv's {have[pid][1:3]}")
            if have[pid][6] != r[6]:
                raise ValueError(f"programs/{prog}/premises.tsv: {pid}: verdict {r[6]!r} differs from premises.tsv's {have[pid][6]!r}")
            continue
        if r[2] != "-":
            if not NAME_RE.match(r[2]):
                raise ValueError(f"programs/{prog}/premises.tsv: {pid}: bad constant {r[2]!r}")
            heads.append(f"{r[2]}={pid}")
    return [(c[0], c[1], [x for x in c[3].split(",") if x != "-"]) for c in claims], params, heads


def claim_status(root):
    """{theorem: status} from tools/claims.tsv (read_claims validates it)."""
    return {c[0]: c[5] for c in read_tsv(os.path.join(root, "tools", "claims.tsv"), 8)}


def claim_witness(root):
    """{theorem: witness} from tools/claims.tsv (`-`: none)."""
    return {c[0]: c[6] for c in read_tsv(os.path.join(root, "tools", "claims.tsv"), 8)}


def claim_unexercised(root):
    """{theorem: [guarded-clause ids; `id@L`: L proves it vacuous at claim level, Doug D2157]} from
    tools/claims.tsv (D2084 spec v2; `-`: none)."""
    return {c[0]: [x for x in c[7].split(",") if x != "-"]
            for c in read_tsv(os.path.join(root, "tools", "claims.tsv"), 8)}


def ruling_ids(r):
    """The Doug/boss ruling ids a WITNESS_EXEMPT_IDS ruling field names (`D2106`, `D2157b`, ...)."""
    return frozenset(re.findall(r"\bD\d+[a-z]?\b", r))


def land_base(root):
    """(WITNESS_EXEMPT_IDS, {claim: status}) at the land base: --base (the hook passes its old master
    tip, so a racing land cannot move it), else refs/heads/master (a lander's own run)."""
    base = ARGS.base or "refs/heads/master"
    def show(path):
        r = subprocess.run(["git", "-C", root, "show", f"{base}:{path}"], capture_output=True, text=True)
        if r.returncode != 0:
            raise ValueError(f"cannot read {base}:{path}: {r.stderr.strip()[:160]}")
        return r.stdout
    table = None
    for node in ast.parse(show("tools/gates.py")).body:
        if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == "WITNESS_EXEMPT_IDS"
                                                for t in node.targets):
            table = ast.literal_eval(node.value)
        elif table is not None and isinstance(node, ast.Expr) and isinstance(node.value, ast.Call) and \
                ast.unparse(node.value.func) == "WITNESS_EXEMPT_IDS.update" and len(node.value.args) == 1:
            table.update(ast.literal_eval(node.value.args[0]))   # a literal update (the test plants)
    if not isinstance(table, dict):
        raise ValueError(f"{base}:tools/gates.py has no literal WITNESS_EXEMPT_IDS")
    st = {c[0]: c[5] for c in (l.split("\t") for l in show("tools/claims.tsv").splitlines()[1:]) if len(c) == 8}
    try:   # reviewer-2 LOW: the rulings registry AT THE BASE (a commit cannot register the ruling it cites)
        reg = {}
        for l in show("tools/rulings.tsv").splitlines()[1:]:
            c = l.split("\t")
            if len(c) in (5, 6) and re.fullmatch(r"D\d+[a-z]?", c[0]):
                # (scope, expires): Doug D2266 adds the ruling's hard expiry date (6th column)
                reg[c[0]] = (frozenset(x for x in c[3].split(",") if x), c[5] if len(c) == 6 else None)
    except ValueError:
        reg = None   # no registry at the base: every new ruling id is BAD below
    return base, table, st, reg


def parse_date(s):
    """`YYYY-MM-DD` as a date, else None (Doug D2266: an exemption's `until` is a hard date)."""
    if not isinstance(s, str) or not re.fullmatch(r"\d{4}-\d{2}-\d{2}", s):
        return None
    try:
        return datetime.date.fromisoformat(s)
    except ValueError:
        return None


def expiry_bad(table, today):
    """Doug D2266: every WITNESS_EXEMPT_IDS entry's `until` is a hard expiry date YYYY-MM-DD (a missing or
    malformed one FAILs). Past it the entry lapses (Doug D2301: expired_claims, the claim NOT CITABLE)."""
    bad = []
    for t, es in sorted(table.items()):
        for e in es:
            if len(e) < 3:   # reviewer-2 LOW (D2266): a short entry has no date: BAD, not skipped
                bad.append(f"{t}: WITNESS_EXEMPT_IDS entry {e!r} has no until date (Doug D2266)")
                continue
            d = parse_date(e[2])
            if d is None:
                bad.append(f"{t}: ruled id {e[0]}: until {e[2]!r} is not a hard expiry date YYYY-MM-DD (Doug D2266)")
    return bad


def run_date():
    """The run's date: UTC today, or a later --today (a test may only move the clock forward, so it can
    never un-expire an entry)."""
    today = datetime.datetime.now(datetime.timezone.utc).date()
    return max(today, parse_date(ARGS.today) or today) if getattr(ARGS, "today", None) else today


def expiry_note(entries):
    """Doug D2301 (reviewer-2 LOW-1 (b)): the text a claims.tsv note must carry for a claim with dated
    exemptions, the earliest date (any one expired entry makes the claim NOT CITABLE), so the file alone
    says when the claim stops being citable; None without a dated entry."""
    ds = [parse_date(e[2]) for e in entries if len(e) >= 3 and parse_date(e[2]) is not None]
    return f"NOT CITABLE after {min(ds)} (D2301)" if ds else None


def expired_claims(table, today):
    """Doug D2301: {claim: [(id, until)]} for the entries past their hard date. Past it an entry stops
    exempting: its claim is NOT CITABLE (passed to the semantic run as SUSPENDED: its citers FAIL, its
    ruled hashes are debt), while C-claim stays green for everything else. Only a new Doug ruling renews."""
    out = {}
    for t, es in sorted(table.items()):
        for e in es:
            if len(e) >= 3 and parse_date(e[2]) is not None and today > parse_date(e[2]):
                out.setdefault(t, []).append((e[0], e[2]))
    return out


def ruling_guard(root, status):
    """reviewer-2 LOW (process guard, 2026-12-17): a ruling binds the hash it was given for, so against
    the land base: (1) a changed hash of a ruled (claim, id) needs a NEW ruling id in its ruling field
    (registered at the base in tools/rulings.tsv, its scope naming the claim; an unregistered new id is BAD),
    or a 5th field `<base hash>@<evidence>`: `@CertiFFI.Programs.<P>.Facts` (a rename to generated facts
    names; C-claim checks the unfolded hash) or `@function` (the gate's hash function changed: the
    CertiFFI sources, lakefile and manifest equal the base's); (2) a SUSPENDED claim (boss 08:45Z)
    leaves SUSPENDED only with a new ruling id on each of its entries. No base = BAD (fail-closed)."""
    try:
        base, table, bst, reg = land_base(root)
    except Exception as e:
        return [f"C-claim ruling guard: cannot read the land base ({e}); fail-closed"]
    bad, same_src = [], None
    for t, es in sorted(WITNESS_EXEMPT_IDS.items()):
        old = {be[0]: be for be in table.get(t, ()) if len(be) >= 4}
        for e in es:
            # every entry (a new one too) cites a Doug ruling id registered at the land base with this
            # claim in scope; free text alone is not a ruling (reviewer-2 LOW 4, D2266)
            if reg is not None and len(e) >= 2 and not any(t in reg.get(i, ((), None))[0] for i in ruling_ids(e[1])):
                bad.append(f"{t}: ruled id {e[0]}: ruling field {e[1]!r} names no ruling id registered in the land "
                           f"base's tools/rulings.tsv with {t} in scope (D2266: only a registered Doug ruling exempts)")
            # every entry (a new one too): each ruling it cites has a registered expiry, and the entry's
            # date is within it (Doug D2266; reviewer-2 LOW 3)
            if reg is not None and len(e) >= 3 and parse_date(e[2]) is not None:
                for i in sorted(ruling_ids(e[1])):
                    x = reg.get(i, ((), None))[1]
                    if parse_date(x) is None:
                        bad.append(f"{t}: ruled id {e[0]}: ruling {i} has no registered expiry date at the land "
                                   f"base (tools/rulings.tsv expires column; Doug D2266)")
                    elif parse_date(e[2]) > parse_date(x):
                        bad.append(f"{t}: ruled id {e[0]}: date {e[2]} is past ruling {i}'s expiry {x} "
                                   f"(tools/rulings.tsv at the land base; Doug D2266)")
            be = old.get(e[0])
            if be is None or len(e) < 4:
                continue   # a new entry is a new ruling (review); the format check covers its shape
            new_ids = ruling_ids(e[1]) - ruling_ids(be[1])
            unreg = sorted(i for i in new_ids if reg is None or t not in reg.get(i, ((), None))[0])
            if unreg:
                bad.append(f"{t}: ruled id {e[0]}: ruling id(s) {', '.join(unreg)} not in the land base's "
                           f"tools/rulings.tsv with {t} in scope (reviewer-2 guard: register the ruling first)")
            fresh = bool(new_ids) and not unreg
            if e[3] != be[3] and not fresh:
                prev, _, ev = (e[4] if len(e) == 5 else "").partition("@")
                if prev != be[3]:
                    bad.append(f"{t}: ruled id {e[0]}: hash {be[3]} at the land base is now {e[3]} with the same "
                               f"ruling ({e[1]}) and no re-issue evidence <{be[3]}@...> (reviewer-2 guard: a new "
                               "ruling id, or a 5th field)")
                elif ev == "function":
                    if same_src is None:   # commit to commit (no index: stale stat info misreports), and
                        # the checked-out tree clean on the same paths
                        src = ["--", "CertiFFI", "lakefile.toml", "lake-manifest.json"]
                        same_src = subprocess.run(["git", "-C", root, "diff", "--quiet", base, "HEAD", *src]
                                                  ).returncode == 0 and not subprocess.run(
                            ["git", "-C", root, "status", "--porcelain", "--untracked-files=no", *src],
                            capture_output=True, text=True).stdout.strip()
                    if not same_src:
                        bad.append(f"{t}: ruled id {e[0]}: re-issue '@function' but the CertiFFI sources, lakefile "
                                   f"or manifest differ from the land base (a content change needs a new ruling)")
            # Doug D2266: an entry's expiry date moves only under a new ruling id (a rename or function
            # re-issue never moves it); a legacy condition (not a date) may get its first date (narrows)
            if e[2] != be[2] and not fresh and parse_date(be[2]) is not None:
                bad.append(f"{t}: ruled id {e[0]}: expiry date {be[2]} at the land base is now {e[2]} under the same "
                           f"ruling ({e[1]}): only a new Doug ruling id moves the date (D2266)")
            if bst.get(t) == "SUSPENDED" and status.get(t) != "SUSPENDED" and not fresh:
                bad.append(f"{t}: SUSPENDED at the land base, now {status.get(t)}, with the same ruling ({e[1]}) "
                           f"on {e[0]}: only a new ruling lifts a suspension (reviewer-2 guard)")
    return bad


def c_claim(root, mods):
    """C-claim (burn-3 A3): every registered end-to-end theorem (tools/claims.tsv) has as hypotheses
    only the named trusted premises (Trust, ExecSingleThread, the run admission Executes), v1Deploy
    PROPOSITION parameters with a premises.tsv row, and proof-free data; its conclusion's head is
    the registered statement, defined in CertiFFI.Generic.Card or OSWitness; its closure outside the
    Lean toolchain has no opaque, unsafe, @[extern] or @[implemented_by] constant
    (tools/semantic.lean.in). S4.2 (burn-3, runtime-premises §Swap): a premises.tsv constant that a
    theorem anywhere in the environment proves exactly (type `P`, or `∀ xs, P xs` for a parametric
    `P`) while its row remains is BAD: the row misreports the trust (delete it).
    OPEN rows (Doug D2049): the named constant is a Prop definition (the claim stub) and its value
    gets every check above; each OPEN row is printed (INFO), and its stub is a statement head of the
    reverse check, so a theorem proving the stub must be registered. A PROVED row may name a theorem
    stated as the stub (`theorem t : Stub`): its statement is checked through the stub's value, so
    the proof cannot drift from the stub.
    D2052 (reviewer-3): an OPEN stub is stated at the concrete instance (no type-parameter
    hypothesis); every premise its row names has a tools/premises.tsv row (or is Trust,
    ExecSingleThread, Executes); no theorem proves it yet (T absent: flip the row instead); no CertiFFI
    constant cites it (not citable by cards or claims while OPEN). A row `PROVED:<stub>` names a
    theorem whose statement must be definitionally equal (isDefEq, its own heartbeat budget) to the
    stub's value (the flip check), and the theorem's statement then gets every check above.
    Doug D2084 (enforcing), spec v2 (reviewer-2 W1-W5, PASS with C1-C3): every row names a witness
    theorem (`-` is BAD) whose type is definitionally equal (isDefEq, its own heartbeat budget; out
    of budget is BAD) to the type generated from the claim's statement (the stub's value for OPEN):
    `∃ xs, (H₁ ∧ … ∧ Hₙ) ∧ (Ex c₁ ∧ … ∧ Ex cₘ)` (tools/semantic.lean.in #phasec_witness): the xᵢ its
    binders that are not propositions or that a later binder or the conclusion mentions, the Hⱼ its
    other proposition binders, the cᵢ the generated guarded clauses of the hypotheses and the
    conclusion that the row's unexercised column does not exempt, Ex c a clause exercised in the
    same view; a root clause may not be exempted, every exempted id must be a clause id, and an
    exempted clause must be guarded by one of WITNESS_EXEMPT_GUARDS (Doug D2099: InWindow). The guard
    is necessary, not sufficient (reviewer-2 LOW): the clause must also be (a) proved vacuous at claim
    level (`id@L`, Doug D2157) or (b) ruled by id in WITNESS_EXEMPT_IDS with the clause's current
    content hash (Doug D2157/D2171). The witness's axioms are propext, Classical.choice, Quot.sound
    only. The INFO label lists the
    exercised count, the unexercised ids and the opaque (∨/↔) positions."""
    bad = sem_bad(root, mods, "C-claim")
    try:
        rows = read_tsv(os.path.join(root, "tools", "claims.tsv"), 8)
        pids = {r[0] for r in read_tsv(os.path.join(root, "tools", "premises.tsv"), 8)} | set(program_premises(root))
    except Exception:
        rows, pids = [], set()
    named = {"Trust", "ExecSingleThread", "Executes"} | pids
    bad += [f"{r[0]}: no non-vacuity witness (Doug D2084: name the witness theorem in the claims.tsv witness column)"
            for r in rows if r[6] == "-"]
    bad += [f"INFO WARN by-ruling witness exemption (debt): {t}: {i} ({r}; until {u})"
            for t, es in sorted(WITNESS_EXEMPT_IDS.items()) for i, r, u, *_ in (e for e in es if len(e) >= 3)]
    bad += [f"{t}: WITNESS_EXEMPT_IDS entry {e} is not (id, ruling, until, clause hash[, previous hash@facts namespace]) (Doug D2171)"
            for t, es in sorted(WITNESS_EXEMPT_IDS.items()) for e in es
            if len(e) not in (4, 5) or not re.fullmatch(r"[0-9a-f]{16}", e[3])
            or (len(e) == 5 and not re.fullmatch(r"[0-9a-f]{16}@(CertiFFI\.Programs\.\w+\.Facts|function)", e[4]))]
    bad += expiry_bad(WITNESS_EXEMPT_IDS, run_date())
    bad += [f"INFO WARN EXPIRED claim {t}: NOT CITABLE (Doug D2301): its exemption(s) "
            f"{', '.join(f'{i} (until {u})' for i, u in xs)} lapsed after its date (run date {run_date()}); the unexercised clauses count as "
            "unwitnessed; only a new Doug ruling renews" for t, xs in expired_claims(WITNESS_EXEMPT_IDS, run_date()).items()]
    bad += ruling_guard(root, {r[0]: r[5] for r in rows})
    for r in rows:   # Doug D2301 (reviewer-2 LOW-1 (b)): claims.tsv states the exemption expiry, checked
        want, have = expiry_note(WITNESS_EXEMPT_IDS.get(r[0], ())), re.findall(r"NOT CITABLE after \S+ \(D2301\)", r[4])
        if want is not None and have != [want]:
            bad.append(f"{r[0]}: tools/claims.tsv note must carry '{want}' exactly once (Doug D2301: the earliest "
                       f"until of its WITNESS_EXEMPT_IDS entries; found {have})")
        elif want is None and have:
            bad.append(f"{r[0]}: tools/claims.tsv note says {have} but the claim has no dated exemption (stale; D2301)")
    unex = {r[0]: [x for x in r[7].split(",") if x != "-"] for r in rows}
    for t, es in sorted(WITNESS_EXEMPT_IDS.items()):   # review-ct HIGH-3: table rows are live
        if t not in unex:
            bad.append(f"WITNESS_EXEMPT_IDS names {t}, which is not a claims.tsv row (stale ruling entry)")
            continue
        bad += [f"{t}: WITNESS_EXEMPT_IDS id {i} is not in its unexercised column (stale ruling entry)"
                for i, *_ in es if i not in [x.split("@")[0] for x in unex[t]]]
    for thm, _, _, pl, _, st, _, _ in rows:
        if st == "OPEN":
            bad += [f"{thm}: OPEN row names premise {p}, which has no tools/premises.tsv row"
                    for p in pl.split(",") if p != "-" and p not in named]
    return bad + [f"INFO OPEN claim {r[0]}" for r in sorted(rows) if r[5] == "OPEN"] + \
        [f"INFO WARN SUSPENDED claim {r[0]}: NOT CITABLE until Doug re-rules its by-ruling exemptions (boss 08:45Z)"
         for r in sorted(rows) if r[5] == "SUSPENDED"]


def g_exec(root, mods):
    """G-exec (carried): every axiom in the closure of the CertiFFI constants is one of propext,
    Classical.choice, Quot.sound (sorryAx included in the refusal)."""
    return sem_bad(root, mods, "G-exec")



# ---------------------------------------------------------------- C-card (PHASE-C-ARCH §3; replaces C-card0)

ISA_ROOTS = ("IsaWitness", "ArmFull", "ArmCert", "Sail")
# levels of card-statement bodies in the card vocabulary (burn-3 C-card condition 4). Changing it is a
# change of this locked file (a relock); a deeper name a card needs is exported by ProgramCardV1.
CARD_VOCAB_DEPTH = 1
CARD_LANE = ["CertiFFI", "Generic", "Card"]


def c_card(root, mods):
    """C-card (PHASE-C-ARCH §3, burn-3 A1; sve-c design, sve-v GO). Each program's claim reaches
    IsaWitness only through the card interface.
    G1 (graph pre-filter): an IsaWitness-package import (IsaWitness, ArmFull, ArmCert, Sail) only in
       a CertiFFI.Generic.Card module, and only of a module of the hash-locked tools/card-interface.tsv
       (ProgramCardV1, the Cycle statement stubs and the Export modules the card cites). An
       OSWitness import only of a module of tools/oswitness-interface.tsv.
    G2 (semantic, tools/semantic.lean.in #phasec_card): every constant referenced by any CertiFFI
       constant's type or value (aux included) that is defined in IsaWitness is in the card
       vocabulary V (or the OSWitness interface vocabulary O), and if it is a theorem it is
       exported by a card module, a projection of a structure in the vocabulary, or a theorem Lean
       generates for a vocabulary member (eq_N/eq_def/eq_unfold, injEq, ext_iff, ...); instances
       join only for Decidable/BEq/Inhabited/Repr/SizeOf-style classes; an OSWitness
       constant likewise against O. So CertiFFI may name the vocabulary its statements need, but
       cites IsaWitness facts only from the card.
    G4 (boss C-card (A), 07:58Z): a `defs` module of card-interface.tsv (listed for its
       vocabulary) widens what a card may USE, never what it may CITE: its constants are in V, but
       none of its theorems is in the citable set D, so citing one fails as above. It declares no
       axiom or opaque (burn-3). Every card-interface module (card and defs) is imported into the
       semantic run, so V and D are a function of card-interface.tsv and the store, not of which
       modules the cards happen to import (sve-c 09:40Z).
    G5 (boss 11:2xZ, card_v1 held): a CertiFFI module may be listed only as `defs`. It is a no-cite
       module (tools/semantic.lean.in #phasec_nocite): no CertiFFI constant outside it may use a
       theorem it declares (Lean-generated equation/structural lemmas of its defs exempt), and a
       registered claim declared in it fails C-claim. It never enters V (the IsaWitness vocabulary).
    G3: the vocabulary counts and digests equal the hash-locked tools/card-vocab.tsv, so a repin
       or a new interface import that changes the vocabulary is a visible relock (boss). On a
       difference C-card prints (INFO) the names that entered and left V/O against the locked
       name list tools/card-vocab-names.tsv (boss 12:48Z: the relock review checks the delta);
       when the counts and digests agree, that name list must equal the run's (it stays current).
       `--write-vocab` writes both files from the run (the relock; boss OKs it at the land).
    Kernel reduction (decide, rfl) unfolds definitions without naming them: the check governs the
    facts and names cited, not computation."""
    v = []
    try:
        cardm, defm = read_card_interface(root)
        card = set(cardm) | set(defm) | {m for _, m in read_card_constants(root)}   # per-definition rows (boss 19:33Z)
        osw = {r[0] for r in read_tsv(os.path.join(root, "tools", "oswitness-interface.tsv"), 2)}
        osw |= {m for _, m in read_osw_constants(root)}   # per-definition rows (Doug 17:56Z)
        lock = {r[0]: (r[1], r[2]) for r in read_tsv(os.path.join(root, "tools", "card-vocab.tsv"), 3)}
    except Exception as e:
        return [f"cannot read the C-card lists: {e}"]
    for m in mods:
        for ln, imp, _, _ in m.imports:
            root_ = imp.split(".")[0]
            if root_ == "OSWitness" and imp not in osw:
                v.append(f"{m.rel}:{ln}: import {imp} is not an OSWitness interface module (tools/oswitness-interface.tsv)")
            if root_ in ISA_ROOTS:
                if m.parts[:3] != CARD_LANE:
                    v.append(f"{m.rel}:{ln}: import {imp}: only CertiFFI.Generic.Card modules may import IsaWitness")
                elif imp not in card:
                    v.append(f"{m.rel}:{ln}: import {imp} is not a card interface module (tools/card-interface.tsv)")
    v += sem_bad(root, mods, "C-card")
    lines, err = semantic(root, mods)
    if err is None:
        got = {}
        for l in lines:
            if l.startswith("CARD VOCAB "):
                tag, n, h = l.split()[2:5]
                got[tag] = (n, h)
        for tag in ("V", "O"):
            if got.get(tag) != lock.get(tag):
                v.append(f"card vocabulary {tag}: {got.get(tag)} differs from tools/card-vocab.tsv {lock.get(tag)} (relock: boss)")
        v += vocab_delta(root, all(got.get(t) == lock.get(t) for t in ("V", "O")))
    return v


VOCAB_NAMES = os.path.join("tools", "card-vocab-names.tsv")
VOCAB_RUN = os.path.join(".lake", "probe", "card-vocab-names.tsv")   # written by the semantic run
VOCAB_SHOW = 60


def read_vocab_names(p):
    with open(p, encoding="utf-8") as f:
        return {tuple(l.rstrip("\n").split("\t", 1)) for l in f if l.strip()}


def vocab_delta(root, locked_ok):
    """The V/O names that entered and left against tools/card-vocab-names.tsv (INFO lines; the
    full list goes to .lake/probe/card-vocab-delta.txt). When card-vocab.tsv agrees with the run,
    a name list that differs from the run's is a violation (the locked list is stale)."""
    cur, base = os.path.join(root, VOCAB_RUN), os.path.join(root, VOCAB_NAMES)
    if not os.path.exists(cur):
        return ["INFO card vocabulary delta: the semantic run wrote no name list"]
    if not os.path.exists(base):
        return [f"{VOCAB_NAMES}: missing (gates.py --write-vocab writes it)"]
    c, b = read_vocab_names(cur), read_vocab_names(base)
    if locked_ok:
        return [] if c == b else [f"{VOCAB_NAMES}: differs from the run's V/O names while tools/card-vocab.tsv "
                                  f"agrees (+{len(c - b)} -{len(b - c)}; gates.py --write-vocab)"]
    out, full = [], []
    for tag in ("V", "O"):
        ent = sorted(n for t, n in c - b if t == tag)
        lft = sorted(n for t, n in b - c if t == tag)
        if not (ent or lft):
            continue
        out.append(f"INFO card vocabulary {tag} delta vs {VOCAB_NAMES}: +{len(ent)} -{len(lft)}")
        for sign, ns in (("+", ent), ("-", lft)):
            out += [f"INFO   {tag} {sign} {n}" for n in ns[:VOCAB_SHOW]]
            if len(ns) > VOCAB_SHOW:
                out.append(f"INFO   {tag} {sign} ... {len(ns) - VOCAB_SHOW} more (.lake/probe/card-vocab-delta.txt)")
            full += [f"{tag}\t{sign}\t{n}" for n in ns]
    with open(os.path.join(root, ".lake", "probe", "card-vocab-delta.txt"), "w", encoding="utf-8") as f:
        f.write("".join(x + "\n" for x in full))
    return out


def write_vocab(root, mods):
    """--write-vocab: tools/card-vocab.tsv and tools/card-vocab-names.tsv from the semantic run."""
    lines, err = semantic(root, mods)
    if err is not None:
        sys.exit(f"--write-vocab: semantic run failed: {err}")
    got = {l.split()[2]: l.split()[3:5] for l in lines if l.startswith("CARD VOCAB ")}
    with open(os.path.join(root, "tools", "card-vocab.tsv"), "w", encoding="utf-8") as f:
        f.write("tag\tcount\thash\n" + "".join(f"{t}\t{got[t][0]}\t{got[t][1]}\n" for t in ("V", "O")))
    shutil.copyfile(os.path.join(root, VOCAB_RUN), os.path.join(root, VOCAB_NAMES))
    print(f"wrote tools/card-vocab.tsv (V {got['V'][0]}, O {got['O'][0]}) and {VOCAB_NAMES}; relock tools/lock.tsv")

# ---------------------------------------------------------------- C-time (H7)

BUILT_RE = re.compile(r"^[^\[]*\[\d+/\d+\]\s+Built\s+(\S+)\s+\(([^)]*)\)\s*$")


def parse_duration(s):
    """`512ms`, `1.0s`, `1m 5s` (Lake's formats) -> seconds; None if not understood."""
    s = s.strip()
    m = re.fullmatch(r"(\d+(?:\.\d+)?)ms", s)
    if m: return float(m[1]) / 1000
    m = re.fullmatch(r"(\d+(?:\.\d+)?)s", s)
    if m: return float(m[1])
    m = re.fullmatch(r"(\d+)m\s*(?:(\d+(?:\.\d+)?)s)?", s)
    if m: return 60 * int(m[1]) + float(m[2] or 0)
    return None


ARGS = argparse.Namespace(build_log=None, build_wall=None, base=None, today=None, no_semantic=False)


def c_time(root, mods):
    """C-time (H7): parsed from the HOOK's build log (--build-log, --build-wall, given by
    tools/reference-transaction.sh; the lander's log is not trusted): every module built in this
    land took at most 60 s, and the whole incremental build at most 240 s. Every ` Built ` line of the
    log must parse (burn-3 r1: a format change would otherwise pass silently). Without a hook log the
    check fails (fail-closed); run it through the hook. A `Built` line whose time cannot be parsed
    fails. Doug D2451: on a REPIN land (`repin_land`: against the land base only the IsaWitness and
    OSWitness pins moved) the wall limit is the hook build cap, 600 s, instead of 240 s (a repin
    rebuilds every importer of the changed oleans); the 60 s per-module limit is the same for every land.
    Doug D2452: a module over 60 s in the hook build is re-timed alone on a reserved land core (`solo_retime`)
    and fails only if its solo time is still over 60 s (or no valid re-time); both times are printed."""
    if not ARGS.build_log or ARGS.build_wall is None:
        return ["no hook build log (C-time runs only inside the land hook)"]
    v, n, slow, info = [], 0, [], []
    with open(ARGS.build_log, encoding="utf-8", errors="replace") as f:
        for line in f:
            m = BUILT_RE.match(line.rstrip("\n"))
            if not m:
                continue
            n += 1
            d = parse_duration(m[2])
            if d is None:
                v.append(f"cannot parse the build time of {m[1]}: {m[2]!r}")
            elif d > 60.0:
                slow.append((m[1], d))
    with open(ARGS.build_log, encoding="utf-8", errors="replace") as f:
        raw = f.read().count(" Built ")
    if raw != n:
        v.append(f"{raw} `Built` lines in the hook log but {n} parsed (Lake's format changed?)")
    for mod, d in slow:   # Doug D2452: judge a module over 60 s in the hook build by its solo time
        solo, note = solo_retime(root, mod)
        if solo is not None and solo <= 60.0:
            info.append(f"INFO {mod}: {d:.1f} s in the build, {solo:.1f} s solo ({note}): within 60 s (Doug D2452)")
        else:
            v.append(f"{mod} built in {d:.1f} s (limit 60 s); solo re-time: "
                     + (f"{solo:.1f} s ({note})" if solo is not None else note) + " (Doug D2452)")
    repin, why = repin_land(root)
    wall = REPIN_WALL if repin else 240.0
    if ARGS.build_wall > wall:
        v.append(f"incremental build took {ARGS.build_wall:.1f} s (limit {wall:.0f} s{', repin land' if repin else ''})")
    return [f"INFO {n} modules built, {ARGS.build_wall:.1f} s wall",
            f"INFO {'repin land' if repin else 'not a repin land'} ({why}): wall limit {wall:.0f} s (Doug D2451)"] + info + v


SOLO_CORES = (0, 1)        # the reserved land cores (D2447: the enforcer keeps everything else off them)
SOLO_FOREIGN_MAX = 0.05    # D2447 contention guard: a re-time with more foreign CPU on its core is discarded
SOLO_TRIES = 3


def _core_ticks(core):
    """(busy, total) jiffies of one CPU from /proc/stat (busy = all but idle and iowait)."""
    with open("/proc/stat") as f:
        for line in f:
            x = line.split()
            if x and x[0] == f"cpu{core}":
                t = list(map(int, x[1:]))
                return sum(t) - t[3] - t[4], sum(t)
    return 0, 1


def solo_retime(root, mod):
    """Doug D2452 (as IsaWitness C4, D740): rebuild `mod` alone, pinned to the idlest reserved land core, with the
    hook's thread setting (LEAN_NUM_THREADS=4), after removing its trace so lake recompiles it. (seconds, note), the
    seconds from lake's own `Built <mod> (t)` line (no such line, e.g. a cache restore: no valid re-time);
    (None, why) if no valid re-time. A run OVER 60 s whose core carried more than 5%
    foreign CPU (core busy time minus this run's own CPU time, over its wall time; D2447) is discarded and tried
    again, up to 3 times; a run within 60 s stands even if contended (foreign load can only slow it, and on a
    sub-second rebuild a couple of kernel ticks already exceed 5%). Only the module's own outputs are rewritten
    (same sources, same deps)."""
    import resource
    trace = os.path.join(root, ".lake", "build", "lib", "lean", *mod.split(".")) + ".trace"
    if not os.path.isfile(trace):
        return None, f"no trace {os.path.relpath(trace, root)} to re-time from"
    lake = shutil.which("lake") or os.path.expanduser("~/.elan/bin/lake")
    env = dict(os.environ, LEAN_NUM_THREADS="4")
    last = "no attempt"
    for attempt in range(1, SOLO_TRIES + 1):
        a = {c: _core_ticks(c) for c in SOLO_CORES}
        time.sleep(1.0)
        b = {c: _core_ticks(c) for c in SOLO_CORES}
        core = min(SOLO_CORES, key=lambda c: ((b[c][0] - a[c][0]) / max(b[c][1] - a[c][1], 1), c))
        try:
            os.remove(trace)
        except FileNotFoundError:
            pass
        hz = os.sysconf("SC_CLK_TCK")
        ru0 = resource.getrusage(resource.RUSAGE_CHILDREN); c0 = _core_ticks(core); t0 = time.monotonic()
        r = subprocess.run([lake, "build", mod], cwd=root, env=env, capture_output=True, text=True,
                           preexec_fn=lambda c=core: os.sched_setaffinity(0, {c}))
        wall = time.monotonic() - t0; c1 = _core_ticks(core); ru1 = resource.getrusage(resource.RUSAGE_CHILDREN)
        if r.returncode != 0:
            return None, f"lake build {mod} on core {core} failed (rc {r.returncode})"
        own = (ru1.ru_utime - ru0.ru_utime) + (ru1.ru_stime - ru0.ru_stime)
        foreign = max(0.0, (c1[0] - c0[0]) / hz - own) / max(wall, 1e-6)
        got = [parse_duration(m[2]) for m in (BUILT_RE.match(l) for l in r.stdout.splitlines()) if m and m[1] == mod]
        if not got or got[0] is None:   # reviewer-2 LOW-1: a restore (artifact cache) is not a recompile; never use wall
            return None, f"no recompile observed for {mod} on core {core} (no parseable Built line)"
        solo = got[0]
        last = f"core {core}, foreign CPU {100 * foreign:.0f}%, attempt {attempt}"
        if solo <= 60.0 or foreign <= SOLO_FOREIGN_MAX:   # foreign load only slows a run: a contended pass stands
            return solo, last
        last = f"discarded: {last} > {100 * SOLO_FOREIGN_MAX:.0f}% (D2447)"
    return None, last


REPIN_WALL = 600.0                  # Doug D2451: the hook build cap (D2449)
REPIN_PKGS = ("IsaWitness", "OSWitness")


def repin_land(root):
    """(True, why) iff, against the land base (--base, the hook's old master; else refs/heads/master), the only
    upstream change is the IsaWitness pin (with the OSWitness pin that moves with it): lean-toolchain is unchanged,
    lake-manifest.json differs only in the rev/inputRev of IsaWitness/OSWitness and IsaWitness's rev moved, and
    lakefile.toml differs only in the `rev = "<sha>"` lines of those two requires. Anything unreadable is not a
    repin (fail-closed: the 240 s limit). Only in a tree that is its own git top level (as G-lock's base read)."""
    base = ARGS.base or "refs/heads/master"
    top = subprocess.run(["git", "-C", root, "rev-parse", "--show-toplevel"], capture_output=True, text=True)
    if top.returncode != 0 or os.path.realpath(top.stdout.strip()) != os.path.realpath(root):
        return False, "root is not its own git top level"

    def at_base(rel):
        r = subprocess.run(["git", "-C", root, "show", f"{base}:{rel}"], capture_output=True, text=True)
        return r.stdout if r.returncode == 0 else None

    def here(rel):
        try:
            return open(os.path.join(root, rel), encoding="utf-8").read()
        except OSError:
            return None
    got = {rel: (at_base(rel), here(rel)) for rel in ("lean-toolchain", "lake-manifest.json", "lakefile.toml")}
    for rel, (b, h) in got.items():
        if b is None or h is None:
            return False, f"cannot read {rel} at the base or in the tree"
    if got["lean-toolchain"][0] != got["lean-toolchain"][1]:
        return False, "lean-toolchain changed"
    try:
        mb, mh = (json.loads(x) for x in got["lake-manifest.json"])
    except ValueError:
        return False, "lake-manifest.json does not parse"

    def masked(m):
        m = json.loads(json.dumps(m))
        for pk in m.get("packages", []):
            if pk.get("name") in REPIN_PKGS:
                pk.pop("rev", None); pk.pop("inputRev", None)
        return m
    if masked(mb) != masked(mh):
        return False, "lake-manifest.json changed beyond the IsaWitness/OSWitness revs"
    rev = lambda m: {pk.get("name"): pk.get("rev") for pk in m.get("packages", [])}.get("IsaWitness")
    if rev(mb) is None or rev(mb) == rev(mh):
        return False, "the IsaWitness pin did not move"
    lb, lh = (x.splitlines() for x in got["lakefile.toml"])
    if len(lb) != len(lh):
        return False, "lakefile.toml changed beyond rev lines"
    req = None
    for a, b in zip(lb, lh):
        if a.strip() == "[[require]]":
            req = ""
        elif a.startswith("[") :
            req = None
        m = re.match(r'\s*name\s*=\s*"([^"]+)"\s*$', a)
        if m and req == "":
            req = m[1]
        if a != b and not (req in REPIN_PKGS and re.fullmatch(r'rev = "[0-9a-f]{40}"', a.strip())
                           and re.fullmatch(r'rev = "[0-9a-f]{40}"', b.strip())):
            return False, "lakefile.toml changed beyond the IsaWitness/OSWitness rev lines"
    m = re.search(r'\[\[require\]\]\s*\nname\s*=\s*"IsaWitness"[^\[]*?\nrev\s*=\s*"([0-9a-f]{40})"', got["lakefile.toml"][1])
    if not m or m[1] != rev(mh):
        return False, "lakefile.toml's IsaWitness rev is not the manifest's"
    # boss D2453 (reviewer-2 tightening): a PURE repin. Besides the manifest and lakefile, only tools/lock.tsv and
    # non-.lean files under tools/ may change; any other path (a .lean anywhere, docs, ...) gets 240 s.
    paths = evidence_diff(root)   # the land's own git diff against its base (+ untracked tools/)
    if paths is None:
        return False, "the land's changed paths cannot be read"
    other = sorted(q for q in paths if q not in ("lake-manifest.json", "lakefile.toml", "tools/lock.tsv")
                   and not (q.startswith("tools/") and not q.endswith(".lean")))
    if other:
        return False, f"not a pure repin: {len(other)} other path(s) changed, e.g. {other[0]}"
    return True, f"IsaWitness {rev(mb)[:11]} -> {rev(mh)[:11]}, nothing else upstream, pure repin"



# ---------------------------------------------------------------- G-ledger

def g_ledger(root, mods):
    """G-ledger (carried): every public user-facing constant of a deployment-facing module (a
    CertiFFI.Programs.<p>.* module with a `Deploy` component) has a row in tools/ledger.tsv
    (clause, kernel, mechanism, evidence, verdict, justification), and every row names such a
    constant (no stale rows). Read from the semantic run."""
    lines, err = semantic(root, mods)
    if err:
        return [err]
    have = {l[len("LEDGER "):].strip() for l in lines if l.startswith("LEDGER ")}
    try:
        rows = read_tsv(os.path.join(root, "tools", "ledger.tsv"), 6)
    except Exception as e:
        return [f"cannot read tools/ledger.tsv: {e}"]
    clauses = [r[0] for r in rows]
    v = [f"{c}: no ledger row in tools/ledger.tsv" for c in sorted(have - set(clauses))]
    v += [f"tools/ledger.tsv: row {c} names no public Deploy constant" for c in clauses if c not in have]
    v += [f"tools/ledger.tsv: duplicate row {c}" for c in sorted({c for c in clauses if clauses.count(c) > 1})]
    return v


# ---------------------------------------------------------------- G-lock

def sha256_file(path):
    import hashlib
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def g_lock(root, mods):
    """G-lock (carried): tools/lock.tsv rows are `file<TAB>path<TAB>sha256` (the file must exist with
    that hash) or `frozen<TAB>prefix<TAB>-` (every file under that prefix must have a file row).
    The lock covers the check code, the registries and name lists, and the frozen Card lane once it
    is reviewed. lock.tsv itself is pinned OUTSIDE the repo by the land hook (burn-3 F1:
    $GIT_COMMON_DIR/phasec-lock.sha256, written only by the integrator on boss approval), so a commit
    cannot change a check and relock it. tools/ledger.tsv is not locked: its rows are drafts that
    G-ledger requires and burn-3 rules on."""
    try:
        with open(os.path.join(root, "tools", "lock.tsv"), encoding="utf-8") as f:
            rows = [l.rstrip("\n").split("\t") for l in f if l.strip()][1:]
    except OSError as e:
        return [f"cannot read tools/lock.tsv: {e}"]
    v, files, frozen = [], set(), []
    for r in rows:
        if len(r) != 3 or r[0] not in ("file", "frozen"):
            v.append(f"lock.tsv: bad row {r!r}"); continue
        if r[0] == "frozen":
            frozen.append(r[1]); continue
        files.add(r[1])
        f = os.path.join(root, r[1])
        if not os.path.isfile(f):
            v.append(f"{r[1]}: locked but missing")
        elif sha256_file(f) != r[2]:
            v.append(f"{r[1]}: hash differs from lock.tsv")
    for pre in frozen:
        base = os.path.join(root, pre)
        for d, _, fs in os.walk(base):
            for x in fs:
                rel = os.path.relpath(os.path.join(d, x), root)
                if rel not in files:
                    v.append(f"{rel}: under frozen {pre} but not locked")
    for must in LOCKED_TOOLS:
        if must not in files:
            v.append(f"{must}: must be locked")
    # boss D2473 / reviewer-2: fail closed on the executed-script closure, so a check, generator or script a gate
    # runs (or a helper it imports) cannot be added or changed without a lock row.
    closure, problems = lock_closure(root)
    v += problems
    for f, via in sorted(closure.items()):
        if f not in files:
            v.append(f"{f}: in the executed-script closure (via {via}) but not locked")
    # Doug D2440: a locked row disappears only with its file. Against the land base's lock.tsv (--base, the hook's
    # old master; else refs/heads/master), a base `file` row whose path still exists must still be a `file` row.
    # Only in a tree that is its own git top level (a copy inside another repository would read that one's base).
    base = ARGS.base or "refs/heads/master"
    top = subprocess.run(["git", "-C", root, "rev-parse", "--show-toplevel"], capture_output=True, text=True)
    if top.returncode == 0 and os.path.realpath(top.stdout.strip()) == os.path.realpath(root):
        r = subprocess.run(["git", "-C", root, "show", f"{base}:tools/lock.tsv"], capture_output=True, text=True)
        if r.returncode != 0:
            v.append(f"cannot read {base}:tools/lock.tsv (Doug D2440 removed-row check): {r.stderr.strip()[:160]}")
        else:
            for l in r.stdout.splitlines()[1:]:
                c = l.split("\t")
                if len(c) == 3 and c[0] == "file" and c[1] not in files and os.path.lexists(os.path.join(root, c[1])):
                    v.append(f"{c[1]}: locked at the base but its lock.tsv row is gone while the file exists "
                             f"(Doug D2440: a row is removed only with its file)")
    elif ARGS.base:   # reviewer-2 LOW-1: the hook path (an explicit base) must not pass vacuously
        v.append(f"removed-row check (Doug D2440) cannot run: --base {ARGS.base} given but {root} is not a git top level")
    else:
        print("G-lock: removed-row check (Doug D2440) skipped: root is not its own git top level", file=sys.stderr)
    return v


# A path token anywhere in the text: quoted or not, inside "$R/...", "$(dirname "$0")/...", an f-string or a comment
# (reviewer-2 MED-1: shell names scripts unquoted). Over-includes on purpose: a script named only in prose is required.
CLOSURE_LIT_RE = re.compile(r"(?<![A-Za-z0-9_.\-/])([A-Za-z0-9_.\-/]+\.(?:py|sh))(?![A-Za-z0-9_])")
REGEN_GENERATORS = {"programfacts": "tools/card-gen/programfacts.py", "p2facts": "tools/card-gen/p2facts.py",
                    "sealdata": "tools/card-gen/sealdata.py",
                    "signer-image": "tools/evidence/cc-image/gen-signer-image.py",
                    "witness-state": "tools/gen_witness_state.py"}   # + cardgen <tools/cardgen/script>; keep in step
                                                                     # with c_regen (an unknown kind is a G-lock FAIL)
CLOSURE_IMP_RE = re.compile(r"^\s*(?:from|import)\s+([A-Za-z_0-9]+)", re.M)


def lock_closure(root):
    """The executed-script closure (boss D2473 LOW; reviewer-2 fail-closed follow-up): ({path: why}, problems).
    Roots: tools/gates.py, tools/landcheck, the LOCKED_TOOLS scripts, every script under tools/evidence/check/ and
    tools/constraints/ (C-evidence, C-constraint), and each tools/regen.tsv row's generator plus its tools/ arguments
    (C-regen). Closed under (a) same-directory imports and (b) any .py/.sh path token in the text, quoted or not
    (CLOSURE_LIT_RE; matched as a path suffix, so os.path.join pieces and "$R/tools/..." count). (b) errs on the
    side of locking: a script named only in a comment or message is required too. Problems (fail closed): a
    regen.tsv generator kind this function does not know, and a root that does not exist. Not followed: a script
    path computed at run time (f-string or concatenation with no literal piece). Card-gen dev tools that no gate
    runs stay unlocked (tools/card-gen/README.md)."""
    tools = os.path.join(root, "tools")
    scripts = set()
    for d, ds, fs in os.walk(tools):
        ds[:] = [x for x in ds if x != "__pycache__"]
        scripts.update(os.path.relpath(os.path.join(d, x), root) for x in fs if x.endswith((".py", ".sh")))
    rts = {"tools/gates.py": "root", "tools/landcheck": "root"}
    rts.update({t: "root" for t in LOCKED_TOOLS if t.endswith((".py", ".sh"))})
    rts.update({s: "root" for s in scripts if s.startswith(("tools/evidence/check/", "tools/constraints/"))})
    problems = []
    try:
        rows = open(os.path.join(root, REGEN_TSV), encoding="utf-8").read().splitlines()[1:]
    except OSError as e:
        rows, problems = [], [f"{REGEN_TSV}: cannot read ({e}): its generators cannot be closed over"]
    for l in rows:
        c = l.split("\t")
        if not c[0].strip():
            continue
        if c[0] in REGEN_GENERATORS:
            rts[REGEN_GENERATORS[c[0]]] = REGEN_TSV
        elif c[0] == "cardgen" and len(c) > 1:
            rts[f"tools/cardgen/{c[1]}"] = REGEN_TSV
        else:   # reviewer-2 MED-2: a new generator kind must not escape the lock
            problems.append(f"{REGEN_TSV}: generator kind {c[0]!r} is unknown to the G-lock closure "
                            f"(add it to gates.py REGEN_GENERATORS)")
        for a in c[1:]:
            if a.startswith("tools/") and a.endswith((".py", ".sh")):
                rts[a] = REGEN_TSV
    why, todo = dict(rts), list(rts)
    seen = set()
    while todo:
        f = todo.pop()
        if f in seen:
            continue
        if not os.path.isfile(os.path.join(root, f)):
            if why.get(f) in ("root", REGEN_TSV):   # reviewer-2 MED-2: a missing root is reported, not skipped
                problems.append(f"{f}: a G-lock closure root ({why[f]}) that does not exist")
            seen.add(f)
            continue
        seen.add(f)
        src = open(os.path.join(root, f), encoding="utf-8", errors="replace").read()
        d = os.path.dirname(f)
        nxt = {os.path.join(d, m + ".py") for m in CLOSURE_IMP_RE.findall(src)} & scripts
        for lit in CLOSURE_LIT_RE.findall(src):
            lit = lit.lstrip("./")
            if "tools/" in lit:   # "$R/tools/x.py" scans as "R/tools/x.py": anchor at the repo's tools/ directory
                lit = lit[lit.index("tools/"):]
            if not lit.endswith((".py", ".sh")) or lit in (".py", ".sh"):
                continue
            nxt.update(s for s in scripts if s == lit or s.endswith("/" + lit))
        for g in nxt - seen:
            why.setdefault(g, f)
            todo.append(g)
    return {f: why[f] for f in seen if os.path.isfile(os.path.join(root, f))}, problems


LOCKED_TOOLS = ("tools/gates.py", "tools/semantic.lean.in", "tools/claims.tsv", "tools/premises.tsv",
                "tools/programs.tsv", "tools/card-interface.tsv", "tools/card-statements.tsv", "tools/card-vocab.tsv", "tools/card-vocab-names.tsv", "tools/oswitness-interface.tsv", "tools/oswitness-constants.tsv", "tools/card-constants.tsv", "tools/reference-transaction.sh",
                "tools/relock.py", "tools/test-gates.py")


# ---------------------------------------------------------------- lane 2 Spec scripts

def run_spec_scripts(root, script):
    """Run every CertiFFI/Programs/<p>/Spec/<script> with no arguments (its own pinned defaults);
    a nonzero exit, a crash or a 30 s timeout fails."""
    import subprocess
    v = []
    base = os.path.join(root, LIB, "Programs")
    if not os.path.isdir(base):
        return v
    for p in sorted(os.listdir(base)):
        s = os.path.join(base, p, "Spec", script)
        if not os.path.isfile(s):
            continue
        try:
            r = subprocess.run([sys.executable, "-I", s], cwd=root, capture_output=True, text=True, timeout=30)
        except subprocess.TimeoutExpired:
            v.append(f"{os.path.relpath(s, root)}: timed out (30 s)"); continue
        if r.returncode != 0:
            tail = " | ".join((r.stdout + r.stderr).strip().splitlines()[-3:])
            v.append(f"{os.path.relpath(s, root)}: exit {r.returncode}: {tail}")
    return v


EVIDENCE_INPUTS = ("tools/images.tsv", "tools/facts/", "tools/evidence/", "tools/premises.tsv", "tools/gates.py")


def evidence_diff(root):
    """Paths the land changes against its base (--base, else refs/heads/master), from git: tracked changes
    in the tree plus untracked files under tools/. None if git cannot tell, or if root is not its own git top level
    (then the caller runs in full)."""
    import subprocess
    base = ARGS.base or "refs/heads/master"
    # sve-v 18:51Z: a tree inside another repository (test-gates copies under .lake/probe) would be diffed as the
    # ENCLOSING repository; only a tree that is its own git top level has a diff of its own (fail closed: full run)
    top = subprocess.run(["git", "-C", root, "rev-parse", "--show-toplevel"], capture_output=True, text=True)
    if top.returncode != 0 or os.path.realpath(top.stdout.strip()) != os.path.realpath(root):
        return None
    r1 = subprocess.run(["git", "-C", root, "diff", "--name-only", base, "--"], capture_output=True, text=True)
    r2 = subprocess.run(["git", "-C", root, "ls-files", "--others", "--exclude-standard", "--", "tools"],
                        capture_output=True, text=True)
    if r1.returncode != 0 or r2.returncode != 0:
        return None
    return [l for l in (r1.stdout + r2.stdout).splitlines() if l]


def c_evidence(root, mods):
    """C-evidence (R3, Doug D2336; boss 17:07Z): every static evidence check tools/evidence/check/<ROW>.py
    passes on the pinned image (facts table only, D2177) and their RESULT rows equal
    tools/evidence/results/signer.tsv; the rows of tools/evidence/check/required.txt (lock-pinned) each have a
    check. Diff-triggered, not cached: the FULL run happens iff the land's own git diff against its base
    touches an input (EVIDENCE_INPUTS) or git cannot tell; otherwise the cheap part runs: the required set,
    and every image of tools/images.tsv re-hashed against its sha (fails closed). The land path never reads
    a cache: run.py gets --no-cache and no $PHASEC_EVIDENCE_CACHE (reviewer-2 MED-2, condition A).
    Enforcing (D527)."""
    import subprocess
    run = os.path.join(root, "tools", "evidence", "check", "run.py")
    if not os.path.isfile(run):
        return ["tools/evidence/check/run.py missing"]
    ch = evidence_diff(root)
    hit = None if ch is None else [p for p in ch if p.startswith(EVIDENCE_INPUTS)]
    mode = ["--no-cache"] if hit is None or hit else ["--cheap"]
    why = ("no git diff of its own (not a git top level, or git failed)" if hit is None else
           f"{len(hit)} input path(s) changed, e.g. {hit[0]}" if hit else "no input path changed")
    try:
        env = {k: v for k, v in os.environ.items() if k != "PHASEC_EVIDENCE_CACHE"}   # the land path: never a cache
        r = subprocess.run([sys.executable, "-I", run, root, *mode], cwd=root, capture_output=True, text=True,
                           timeout=900, env=env)
    except subprocess.TimeoutExpired:
        return ["tools/evidence/check/run.py timed out (900 s)"]
    out = (r.stdout + r.stderr).strip().splitlines()
    if r.returncode == 0:
        return [f"INFO {why}: " + l for l in out[:1]]
    return [f"({why})"] + (out or [f"run.py exit {r.returncode}"])


def c_srcpin(root, mods):
    """C-srcpin (lane 2, sve-byte): each Programs/<p>/Spec/source-pin.py exits 0: the pinned source
    files have their pinned SHA-256, and every BEGIN-PIN block of Spec/Source.lean is byte-identical
    to its source lines."""
    return run_spec_scripts(root, "source-pin.py")


def c_flow(root, mods):
    """C-flow (lane 2, sve-byte): each Programs/<p>/Spec/flow-check.py exits 0: the instruction
    comments of each flow def in Spec/Interface.lean equal objdump of the pinned ELF."""
    return run_spec_scripts(root, "flow-check.py")



def c_constraint(root, mods):
    """C-constraint (Doug D2300 design, D2306 build, D2307 rule-4 yes): the deployment-constraint
    registry (tools/constraints.tsv, tools/deploy-profiles.tsv) is well-formed and every host check meets
    its plants; tools/constraints/registry.py does the work (python3 -I), this gate runs it and reports
    its BAD lines. A tree with no registry at all passes (no library); a registry without its checker,
    a checker crash, a timeout or a nonzero exit without a BAD line fails closed."""
    reg = os.path.join(root, "tools", "constraints.tsv")
    chk = os.path.join(root, "tools", "constraints", "registry.py")
    if not os.path.exists(reg) and not os.path.exists(chk):
        return []
    if not os.path.isfile(chk):
        return ["tools/constraints.tsv exists but tools/constraints/registry.py does not"]
    try:
        r = subprocess.run([sys.executable, "-I", chk, "--root", root], capture_output=True, text=True, timeout=170)
    except subprocess.TimeoutExpired:
        return ["tools/constraints/registry.py timed out (170 s)"]
    out = r.stdout.splitlines()
    v = [l[4:] for l in out if l.startswith("BAD ")] + [l for l in out if l.startswith("INFO ")]
    if r.returncode != 0 and not any(not x.startswith("INFO ") for x in v):
        v.append(f"tools/constraints/registry.py exit {r.returncode}: {(r.stdout + r.stderr)[-300:]}")
    return v

# ---------------------------------------------------------------- C-gen (card-gen output; reviewer-3 N7)

CARDGEN = "Generated by card-gen"
CARDGEN_SYNTH = "SYNTHETIC: not tied to an image"
CARDGEN_SHA_RE = re.compile(r"^-- in the image sha256 ([0-9a-f]{64})$", re.M)
CARDGEN_SYM_RE = re.compile(r"Generated by card-gen [^\n]*? from (\S+)")


def c_gen(root, mods):
    """C-gen (lane G, sve-byte; reviewer-3 N7, Doug yes 21:05Z): a module generated by
    tools/card-gen is citable only if it is tied to a pinned image. FAIL for any module that says
    `SYNTHETIC: not tied to an image` (card-gen's test cards), and for any module that says
    `Generated by card-gen` unless its header records exactly one image sha256 and
    tools/programs.tsv pins that sha, and the header's `from <symbol>` starts with that program's
    symbol prefix (reviewer-3 tripwire: a header copied between programs fails). Reads the raw text
    (headers are comments)."""
    pinned = {r[1]: r[2] for r in read_programs(root)}
    v = []
    for m in mods:
        if CARDGEN_SYNTH in m.raw:
            v.append(f"{m.rel}: synthetic card-gen output ({CARDGEN_SYNTH!r}) is not citable")
        elif CARDGEN in m.raw:
            shas = CARDGEN_SHA_RE.findall(m.raw)
            if len(shas) != 1:
                v.append(f"{m.rel}: card-gen header records {len(shas)} image sha256 lines, not 1")
            elif shas[0] not in pinned:
                v.append(f"{m.rel}: card-gen image sha256 {shas[0]} is not in tools/programs.tsv")
            else:
                syms = CARDGEN_SYM_RE.findall(m.raw)
                if len(syms) != 1 or not syms[0].startswith(pinned[shas[0]]):
                    v.append(f"{m.rel}: card-gen header symbol {syms} does not start with the symbol prefix "
                             f"{pinned[shas[0]]} of the program it names")
    return v



# ---------------------------------------------------------------- C-regen (D2177/D527; reviewer-2 MEDs 11:17Z/11:19Z; boss 11:22Z; sve-v-6050)

REGEN_TSV = os.path.join("tools", "regen.tsv")
CARDGEN_SCRIPT_RE = re.compile(r"gen_[a-z0-9_]+\.py")                       # tools/cardgen/<script>
CARDGEN_PATH_RE = re.compile(r"CertiFFI(/[A-Za-z0-9_]+)+\.lean")            # its output and inputs
CARDGEN_MARKER_RE = re.compile(r"^.*Generated by [^\n]*tools/cardgen/", re.M)  # C-regen condition (3)
REGEN_MARKERS = None   # filled below from the C-const markers


def c_regen(root, mods):
    """C-regen: the C-const exemption for generated modules is enforced, not trusted. Every generator
    in tools/regen.tsv (locked) is re-run on its pinned inputs in a scratch copy of CertiFFI/ and
    tools/ (no Lean, no network; the ELF comes from tools/images.tsv by its sha). FAIL when
    (1) a generator fails; (2) any file it writes differs byte-for-byte from the tree (a hand edit
    in generated output); (3) a module carrying a generator marker (programfacts header or segment
    data, gen-signer-image, p2facts) is written by no registered generator (a hand module cannot
    borrow a marker to escape C-const); (4) gen_witness_state.py --check fails (the
    LtbSealWitnessR<tag> modules in the pinned IsaWitness and WitnessR's tag). Rows:
    `programfacts <spec>`, `p2facts <spec>`, `signer-image <elf sha> <facts tsv> <out .lean>`,
    `witness-state -`, and `cardgen <script> <out .lean> <input .lean>...` (boss D2466, ct0): a stdout
    generator tools/cardgen/<script>, run on the scratch copy's inputs, its stdout written to <out>.
    Condition (3) also covers a header line `Generated by ... tools/cardgen/` (CARDGEN_MARKER_RE)."""
    import shutil, subprocess, tempfile, filecmp
    rows = []
    try:
        for ln in open(os.path.join(root, REGEN_TSV), encoding="utf-8").read().splitlines()[1:]:
            if ln.strip() and not ln.startswith("#"):
                rows.append(ln.split("\t"))
    except OSError as e:
        return [f"cannot read {REGEN_TSV}: {e}"]
    images = {}
    try:
        for ln in open(os.path.join(root, "tools", "images.tsv"), encoding="utf-8").read().splitlines()[1:]:
            if ln.strip():
                sha, path = ln.split("\t")[:2]
                images[sha] = os.path.expanduser(path)
    except OSError as e:
        return [f"cannot read tools/images.tsv: {e}"]
    v = []
    tmp = tempfile.mkdtemp(prefix="phasec-regen-")
    try:
        for x in ("CertiFFI", "tools"):
            shutil.copytree(os.path.join(root, x), os.path.join(tmp, x), symlinks=True)
        for dp, _, fs in os.walk(tmp):          # every file starts at mtime 0: written files show up
            for f in fs:
                os.utime(os.path.join(dp, f), (0, 0), follow_symlinks=False)
        env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
        cardgen_outs = set()   # reviewer-2 L1: two cardgen rows may not write one output
        for r in rows:
            kind = r[0]
            if kind in ("programfacts", "p2facts", "sealdata"):
                cmd = ["python3", "-I", f"tools/card-gen/{kind}.py", r[1]]
                cwd = tmp
            elif kind == "signer-image":
                elf = images.get(r[1])
                if not elf:
                    v.append(f"{REGEN_TSV}: signer-image sha {r[1][:16]} is not in tools/images.tsv")
                    continue
                cmd = ["python3", "-I", "tools/evidence/cc-image/gen-signer-image.py", elf, r[2],
                       "tools/programs.tsv", r[3]]
                cwd = tmp
            elif kind == "witness-state":
                cmd = ["python3", "-I", os.path.join(root, "tools", "gen_witness_state.py"), "--root", root]
                cwd = root
            elif kind == "cardgen":
                paths = r[2:]
                if (len(r) < 4 or not CARDGEN_SCRIPT_RE.fullmatch(r[1])
                        or not all(CARDGEN_PATH_RE.fullmatch(x) and ".." not in x.split("/") for x in paths)):
                    v.append(f"{REGEN_TSV}: bad cardgen row {' '.join(r)!r}")
                    continue
                if r[2] in cardgen_outs:
                    v.append(f"{REGEN_TSV}: {r[2]} is written by two cardgen rows")
                    continue
                cardgen_outs.add(r[2])
                cmd = ["python3", "-I", f"tools/cardgen/{r[1]}", *r[3:]]
                cwd = tmp
            else:
                v.append(f"{REGEN_TSV}: unknown generator kind {kind!r}")
                continue
            p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, env=env, timeout=120)
            if p.returncode == 0 and kind == "cardgen":   # a stdout generator: its output is the module
                with open(os.path.join(tmp, r[2]), "w", encoding="utf-8") as f:
                    f.write(p.stdout)
            if p.returncode != 0:
                msg = (p.stdout + p.stderr).strip().splitlines()
                v.append(f"generator {' '.join(r)} failed (rc {p.returncode}): "
                         + " | ".join(msg[-3:]))
        written = set()
        for dp, _, fs in os.walk(tmp):
            for f in fs:
                a = os.path.join(dp, f)
                rel = os.path.relpath(a, tmp)
                if os.path.islink(a) or "__pycache__" in rel:
                    continue
                if os.stat(a).st_mtime != 0:
                    written.add(rel)
                    b = os.path.join(root, rel)
                    if not os.path.exists(b):
                        v.append(f"{rel}: generated, but not in the tree")
                    elif not filecmp.cmp(a, b, shallow=False):
                        v.append(f"{rel}: differs from its generator's output (hand edit in generated "
                                 f"output, or stale generation)")
        for m in mods:
            head = "\n".join(m.raw.splitlines()[:6])
            marked = (FACTS_DATA_MARKER in m.raw or IMAGE_DATA_MARKER in m.raw
                      or SEAL_DATA_MARKER in m.raw or P2FACTS_MARKER in head
                      or "Generated by program-facts (tools/card-gen/programfacts.py)" in m.raw
                      or CARDGEN_MARKER_RE.search("\n".join(m.raw.splitlines()[:12])))
            if marked and m.rel not in written:
                v.append(f"{m.rel}: carries a generator marker but no generator in {REGEN_TSV} writes it")
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    return v

# ---------------------------------------------------------------- driver


# ---------------------------------------------------------------- C-const (D2177; Doug yes, D527; sve-v-6050)

# pipeline schema v0 (06:22Z): CertiFFI/Programs/<P>/Facts.lean, header + `image sha256: <64hex>`
FACTS_HDR = "Generated by program-facts (tools/card-gen/programfacts.py) -- do not edit"
FACTS_IMG_RE = re.compile(r"^\s*image sha256: ([0-9a-f]{64})\s*$", re.M)
FACTS_DEF_RE = re.compile(r"def ([A-Za-z_][\w'.]*) : (Nat|String|List Nat) := (0x[0-9a-fA-F_]+|[0-9][0-9_]*|"
                          r"\"[^\"\\]*\"|\[[0-9a-fA-Fx_, ]*\])$")
FACTS_REF_RE = re.compile(r"@facts:([A-Z][A-Za-z0-9]*\.[A-Za-z][A-Za-z0-9_.]*[A-Za-z0-9_])")
# programfacts segment data modules (SignerFacts/Data*): generated data, exempt, tied to a pinned image
FACTS_DATA_MARKER = "Generated by tools/card-gen/programfacts.py from the ELF with sha256"
SEAL_DATA_MARKER = "Generated by tools/card-gen/sealdata.py from the ELF with sha256"
FACTS_DATA_SHA_RE = re.compile("(?:" + re.escape(FACTS_DATA_MARKER) + "|" +
                               re.escape(SEAL_DATA_MARKER) + ")" + r"\s*`([0-9a-f]{64})`")
# Generated image data (not facts): exempt from the scan, but tied to a pinned image like facts.
IMAGE_DATA_MARKER = "GENERATED by tools/evidence/cc-image/gen-signer-image.py"
P2FACTS_MARKER = "-- Generated by p2facts (tools/card-gen/p2facts.py) -- do not edit"   # P2 MimallocP2 (D2177)
P2FACTS_SHA_RE = re.compile(r"^-- image sha256: ([0-9a-f]{64})$", re.M)
CONST_MIN = 0x1000          # smaller values are not image constants for this check (page size floor)
NUM_RE = re.compile(r"(?<![\w.'])(0[xX][0-9a-fA-F_]+|0[bB][01_]+|[0-9][0-9_]*)(?:#\d+)?(?![\w.'])")
# reviewer-2 (06:35Z): in row text, a bare hex run (5-16 digits, with both a digit and a letter, so
# decimals and English words are not hex) is an address too.
BARE_HEX_RE = re.compile(r"(?<![\w.'/-])(?!D\d+[a-z]?(?![\w.']))(?!0[bBxX])(?=[0-9a-fA-F]*[0-9])(?=[0-9a-fA-F]*[a-fA-F])"
                         r"([0-9a-fA-F]{5,6})(?![\w.'/-])")
FACTS_ABI_NAMES = {"filterArch", "filterDefault"}   # burn-3 LOW-1: the only facts that may be kind ABI
FACTS_NONTABLES = {"witness-states.tsv"}   # tools/facts/ files that are not program-facts tables (by name)
SPAN_FLOOR = 0x1000   # the span rule starts past the ELF header page: flags/counts below it are not addresses
ELF_MAPPING_SYM = re.compile(r"^\$[a-z](\..*)?$")


def num_value(lit):
    t = lit.replace("_", "").lower()
    return int(t[2:], 16) if t.startswith("0x") else int(t[2:], 2) if t.startswith("0b") else int(t, 10)


def read_images(root):
    """tools/images.tsv: elf_sha256, path (header line first). Every program of tools/programs.tsv
    needs a row whose file exists and hashes to that sha."""
    rows = {}
    with open(os.path.join(root, "tools", "images.tsv"), encoding="utf-8") as f:
        lines = [l.rstrip("\n") for l in f if l.strip()]
    for l in lines[1:]:
        c = l.split("\t")
        if len(c) != 2 or not re.fullmatch(r"[0-9a-f]{64}", c[0]):
            raise ValueError(f"images.tsv: bad row {l!r}")
        rows[c[0]] = os.path.expanduser(c[1])
    return rows


def elf_constants(path):
    """value -> description for ELF symbol values (mapping symbols $x/$d dropped), section and
    PT_LOAD/RELRO/TLS bounds, all >= CONST_MIN."""
    import subprocess
    V = {}
    def add(v, what):
        if v >= CONST_MIN:
            V.setdefault(v, what)
    out = subprocess.run(["readelf", "-sW", path], capture_output=True, text=True, check=True).stdout
    for l in out.splitlines():
        c = l.split()
        if len(c) >= 8 and c[0].endswith(":") and re.fullmatch(r"[0-9a-f]+", c[1]) \
                and not ELF_MAPPING_SYM.match(c[7]):
            add(int(c[1], 16), "symbol " + c[7])
    out = subprocess.run(["readelf", "-lW", path], capture_output=True, text=True, check=True).stdout
    for l in out.splitlines():
        c = l.split()
        if c and c[0] in ("LOAD", "GNU_RELRO", "TLS", "DYNAMIC") and len(c) >= 6:
            va, filesz, memsz = int(c[2], 16), int(c[4], 16), int(c[5], 16)
            add(va, f"{c[0]} start"); add(va + memsz, f"{c[0]} end"); add(memsz, f"{c[0]} memsz")
            add(filesz, f"{c[0]} filesz"); add(va + filesz, f"{c[0]} file end")
    out = subprocess.run(["readelf", "-SW", path], capture_output=True, text=True, check=True).stdout
    for l in out.splitlines():
        m = re.match(r"\s*\[\s*\d+\]\s+(\S+)\s+\S+\s+([0-9a-f]+)\s+[0-9a-f]+\s+([0-9a-f]+)", l)
        if m:
            va, sz = int(m[2], 16), int(m[3], 16)
            if va:
                add(va, f"section {m[1]} start"); add(va + sz, f"section {m[1]} end")
    return V


def elf_span(path):
    """[lowest PT_LOAD vaddr (the image base), highest vaddr + memsz) of an ELF."""
    import subprocess
    lo, hi = None, None
    out = subprocess.run(["readelf", "-lW", path], capture_output=True, text=True, check=True).stdout
    for l in out.splitlines():
        c = l.split()
        if c and c[0] == "LOAD" and len(c) >= 6:
            va, memsz = int(c[2], 16), int(c[5], 16)
            lo = va if lo is None else min(lo, va)
            hi = va + memsz if hi is None else max(hi, va + memsz)
    return (lo or 0, hi or 0)


def facts_constants(m):
    """value -> name for the named constants of a generated facts module: numeric literals outside
    `[...]` list literals (lists hold card code words and segment bytes, which are data)."""
    V, depth, name = {}, 0, "?"
    for line in m.src.splitlines():
        d = re.match(r"\s*(?:def|abbrev)\s+(\S+)", line)
        if d:
            name = d[1]
        fld = re.match(r"\s*(\w+)\s*:=", line)
        i = 0
        while i < len(line):
            ch = line[i]
            if ch == "[":
                depth += 1; i += 1; continue
            if ch == "]":
                depth = max(0, depth - 1); i += 1; continue
            mm = NUM_RE.match(line, i) if (i == 0 or not (line[i - 1].isalnum() or line[i - 1] in "_.'")) else None
            if mm and depth == 0:
                v = num_value(mm[1])
                if v >= CONST_MIN:
                    V.setdefault(v, f"{name}.{fld[1]}" if fld else name)
                i = mm.end(); continue
            i += 1
    return V


def c_const(root, mods):
    """C-const (Doug D2177): a numeric image constant may appear only in a generated program-facts
    module (CertiFFI/Programs/<P>/Interface/Facts.lean, pipeline schema v0, tied to an image pinned in
    tools/programs.tsv). Image constants are identified BY VALUE: the facts modules' named
    constants plus each pinned image's ELF symbol values and segment/section bounds (tools/images.tsv),
    every value >= 0x1000. FAIL: such a value as a numeric literal (hex, binary, decimal, `_`, any
    `#width`) in any other CertiFFI module outside comments, or anywhere in tools/premises.tsv (rows
    cite `@facts:<P>.<name>`, which must resolve). tools/facts/*.tsv must agree with Facts.lean.
    Card instruction encodings, ISA decode masks and synthetic witness addresses are not image values
    and pass (boss 06:22Z). Generated image data (programfacts segment data, gen-signer-image, and
    p2facts MimallocP2: exactly one `-- image sha256:` line) is exempt but must name a pinned image.
    Exemption is by marker text ALONE (reviewer-2 MED): no gate reruns a generator, so a marked
    module is tied to its generator only by review, and a hand edit inside one (a changed data word) is
    invisible here. Pending: a C-regen gate (rerun each generator on the pinned ELF, cmp). The p2facts
    marker counts only in the first 6 lines (reviewer-2 LOW); the two older markers sit in doc text.
    Known gap (reviewer-2 LOW): in row prose a bare hex run is checked only at 5-6 digits (7+ collide
    with git short shas), so a row must write an image address as 0x... or as an @facts: reference."""
    pinned = {r[1] for r in read_programs(root)}
    v = []
    try:
        images = read_images(root)
    except (OSError, ValueError) as e:
        return [f"tools/images.tsv: {e}"]
    V, spans = {}, []
    for sha in sorted(pinned):
        p = images.get(sha)
        if p is None:
            v.append(f"tools/images.tsv: no ELF path for pinned image {sha[:16]}"); continue
        try:
            got = sha256_file(p)
        except OSError as e:
            v.append(f"tools/images.tsv: {p}: {e.strerror}"); continue
        if got != sha:
            v.append(f"tools/images.tsv: {p} has sha256 {got[:16]}, not the pinned {sha[:16]}"); continue
        for val, what in elf_constants(p).items():
            V.setdefault(val, f"{what} of {sha[:8]}")
        spans.append((*elf_span(p), sha[:8]))
    generated, refs = set(), {}          # refs: "<P>.<name>" -> (value, image sha)
    # facts rows of kind ABI (Linux ABI / filter policy values that the image merely carries, e.g.
    # AUDIT_ARCH_AARCH64, SECCOMP_RET_KILL_PROCESS) stay citable but are not image constants by value
    abi = set()
    fdir0 = os.path.join(root, "tools", "facts")
    for f in (sorted(os.listdir(fdir0)) if os.path.isdir(fdir0) else []):
        if f.endswith(".tsv"):
            for l in open(os.path.join(fdir0, f), encoding="utf-8").read().splitlines():
                c = l.split("\t")
                if len(c) > 2 and c[2] == "ABI":
                    try:
                        av = num_value(c[1])
                    except ValueError:
                        v.append(f"tools/facts/{f}: ABI row {c[0]!r} value does not parse"); continue
                    sp = next((s for s in spans if s[0] <= av < s[1]), None)
                    if c[0] not in FACTS_ABI_NAMES:
                        v.append(f"tools/facts/{f}: ABI row {c[0]} is not in FACTS_ABI_NAMES (gates.py); "
                                 f"only listed Linux ABI facts may be kind ABI")
                    elif sp:   # boss 07:48Z / reviewer-2: an ABI tag never covers an in-image value
                        v.append(f"tools/facts/{f}: ABI row {c[0]} = {c[1]} lies inside the image span "
                                 f"[{sp[0]:#x}, {sp[1]:#x}) of {sp[2]}; an image value cannot be tagged ABI")
                    else:
                        abi.add(c[0])
    for m in mods:
        if FACTS_HDR in m.raw:
            shas = FACTS_IMG_RE.findall(m.raw)
            parts = m.rel.split(os.sep)
            if len(shas) != 1 or shas[0] not in pinned:
                v.append(f"{m.rel}: program-facts module names image {shas or 'none'}, "
                         f"not exactly one image pinned in tools/programs.tsv")
            if parts[:2] != [LIB, "Programs"] or parts[3:] not in (["Facts.lean"], ["Interface", "Facts.lean"]):
                v.append(f"{m.rel}: a program-facts module must be {LIB}/Programs/<Program>/Interface/Facts.lean")
            prog = parts[2] if len(parts) > 2 else "?"
            if m.imports:
                v.append(f"{m.rel}: a program-facts module imports nothing (data only)")
            generated.add(m.rel)
            for ln, line in enumerate(m.src.splitlines(), 1):
                s = line.strip()
                if not s or s in ("module", "@[expose] public section", "public section", "end") \
                        or re.match(r"(namespace|end|set_option)\b", s):
                    continue
                d = FACTS_DEF_RE.match(s)
                if not d:
                    v.append(f"{m.rel}:{ln}: a program-facts module has only `def <name> : Nat | String | "
                             f"List Nat := <literal>` lines")
                    continue
                val = num_value(d[3]) if d[2] == "Nat" else d[3].strip('"') if d[2] == "String" else \
                    tuple(num_value(x.strip()) for x in d[3].strip("[]").split(",") if x.strip())
                refs[f"{prog}.{d[1]}"] = (val, shas[0] if shas else "")
                if d[2] == "Nat" and d[3].lower().startswith("0x") and val >= CONST_MIN and d[1] not in abi:
                    V[val] = f"facts {prog}.{d[1]}"
            sd = refs.get(f"{prog}.imageSha256")
            if sd and shas and sd[0] != int(shas[0], 16):
                v.append(f"{m.rel}: imageSha256 def disagrees with the header image sha256")
        elif FACTS_DATA_MARKER in m.raw or SEAL_DATA_MARKER in m.raw:
            if not (set(FACTS_DATA_SHA_RE.findall(m.raw)) <= pinned and FACTS_DATA_SHA_RE.search(m.raw)):
                v.append(f"{m.rel}: generated program-facts data does not name an image pinned in tools/programs.tsv")
            generated.add(m.rel)
            for val, name in (facts_constants(m).items() if "/Proofs/" not in m.rel.replace(os.sep, "/") else ()):
                V.setdefault(val, f"facts data {name}")
        elif P2FACTS_MARKER in "\n".join(m.raw.splitlines()[:6]):
            shas = P2FACTS_SHA_RE.findall(m.raw)
            if len(shas) != 1 or shas[0] not in pinned:
                v.append(f"{m.rel}: generated p2facts data does not name exactly one image pinned in tools/programs.tsv")
            generated.add(m.rel)   # scanned out, like image data; its values are not facts
        elif IMAGE_DATA_MARKER in m.raw:
            if not any(s[:16] in m.raw for s in pinned):
                v.append(f"{m.rel}: generated image data does not name an image pinned in tools/programs.tsv")
            generated.add(m.rel)
    for m in mods:
        if m.rel in generated:
            continue
        generic = m.rel.startswith(os.path.join(LIB, "Generic") + os.sep)
        for ln, line in enumerate(m.src.splitlines(), 1):
            for mm in NUM_RE.finditer(line):
                val = num_value(mm[1])
                if val in V:
                    where = "Generic must take it as a parameter" if generic else "use the generated facts name"
                    v.append(f"{m.rel}:{ln}: image constant {mm[0]} (= {V[val]}) outside the generated "
                             f"program-facts module; {where}")
    fdir = os.path.join(root, "tools", "facts")
    ftsvs = sorted(f for f in os.listdir(fdir) if f.endswith(".tsv")) if os.path.isdir(fdir) else []
    byname = {k.split(".", 1)[1]: r for k, r in refs.items()}
    tables = []
    for f in ftsvs:
        rows = open(os.path.join(fdir, f), encoding="utf-8").read().splitlines()
        if f in FACTS_NONTABLES:
            continue        # a known non-facts table (surge's witness-states.tsv); its own check owns it
        if not any(r.split("\t")[0] in ("imageSha256", "sha") and r.split("\t")[2:3] == ["SHA"] for r in rows):
            v.append(f"tools/facts/{f}: no SHA-kind imageSha256 row: every tools/facts/*.tsv is a facts table "
                     f"unless listed in FACTS_NONTABLES (reviewer-2 MED, fail closed)")
            continue
        tables.append(f)
        sha = next((r.split("\t")[1] for r in rows if r.split("\t")[0] in ("imageSha256", "sha")
                    and r.split("\t")[2:3] == ["SHA"]), None)
        if sha not in pinned:
            v.append(f"tools/facts/{f}: its imageSha256 row names {sha!r}, not an image pinned in tools/programs.tsv")
        for i, l in enumerate(rows, 1):
            c = l.split("\t")
            if len(c) < 2 or c[0] in ("name", "sha", "sha8"):
                continue
            kind = c[2] if len(c) > 2 else ""
            try:
                want = int(c[1], 16) if kind == "SHA" else c[1] if kind == "STR" else \
                    tuple(num_value(x) for x in c[1].split(",")) if kind == "SET" else num_value(c[1])
            except ValueError:
                v.append(f"tools/facts/{f}:{i}: row {l[:80]!r}: value does not parse as kind {kind or '?'}")
                continue
            r = byname.get(c[0])
            if r is None or r[0] != want or (r[1] and r[1] != sha):
                v.append(f"tools/facts/{f}:{i}: row {l[:80]!r} does not match a Facts.lean def (name, value, image)")
    pp = os.path.join(root, "tools", "premises.tsv")
    for i, l in enumerate(open(pp, encoding="utf-8").read().splitlines(), 1):
        rid = l.split("\t", 1)[0]
        lits = [(mm[0], num_value(mm[1]), mm[1][:2].lower() == "0x") for mm in NUM_RE.finditer(l)]
        lits += [(mm[0], int(mm[1], 16), True) for mm in BARE_HEX_RE.finditer(l)]
        for text, val, hexlit in lits:
            span = next((s for s in spans if hexlit and s[0] + SPAN_FLOOR <= val < s[1]), None)
            if val in V or span:
                what = V.get(val) or f"inside the image span [{span[0]:#x}, {span[1]:#x}) of {span[2]}"
                v.append(f"tools/premises.tsv:{i} {rid}: image address {text} (= {what}) must be an "
                         f"@facts:<Program>.<name> reference")
        for r in FACTS_REF_RE.findall(l):
            if r not in refs:
                v.append(f"tools/premises.tsv:{i} {rid}: @facts:{r} is not a def of a program-facts module")
    # boss 06:38Z: one pin source; the rendered rows must equal the render of the facts TSV
    rp = os.path.join(root, "tools", "render_premises.py")
    if os.path.isfile(rp):           # premises.tsv cites @facts:; it must render against the facts table
        import subprocess
        for f in tables or [None]:
            if f is None:
                v.append("tools/render_premises.py exists but tools/facts/ has no table"); break
            try:
                r = subprocess.run([sys.executable, "-I", rp, "tools/premises.tsv", f"tools/facts/{f}"],
                                   cwd=root, capture_output=True, text=True, timeout=30)
                if r.returncode != 0:
                    tail = " | ".join(r.stderr.strip().splitlines()[-2:])
                    v.append(f"tools/render_premises.py premises.tsv facts/{f}: exit {r.returncode}: {tail}")
            except subprocess.TimeoutExpired:
                v.append(f"tools/render_premises.py premises.tsv facts/{f}: timed out (30 s)")
    return v


# C-release (Doug D2467 versioned releases, sve-v V3; design note d2454-versioned-releases.md §7): consumer tag pinning.
RELEASE_TAG = re.compile(r"v[0-9]+\.[0-9]+(\.[0-9]+)?")


def c_release(root, mods):
    """C-release (Doug D2467): every row of tools/release.tsv (package, tag, rev; locked) pins a git package to a
    QUALIFIED, IMMUTABLE release: (1) the package's lake-manifest.json rev and inputRev and its lakefile.toml
    [[require]] rev all equal the row's rev; (2) the package repository (the manifest url) has refs/tags/<tag>
    and it peels to exactly that rev (tags v* are immutable there: launch-1's tag-protect hook, D2467 P1);
    (3) that tag is ANNOTATED and its message (release_cut.py's) has exactly one `rev: <rev>` line equal to the
    row and exactly one PASS `osw_qual:` and `phasec_qual:` line each (reviewer-2 M1/M2: the immutable tag is the
    authority, not a writable registry file or an environment override). IsaWitness must have a row once tools/release.tsv
    exists, and the file must be locked (its tools/lock.tsv row); a tree without tools/release.tsv is a pre-release tree (INFO: pinned by rev only), and G-lock keeps a
    locked release.tsv from being dropped."""
    rp = os.path.join(root, "tools", "release.tsv")
    if not os.path.exists(rp):
        return ["INFO no tools/release.tsv: packages pinned by rev only (pre-release; D2467 enforcement starts "
                "with the first tagged repin)"]
    v, info = [], []
    lk = os.path.join(root, "tools", "lock.tsv")
    if not os.path.exists(lk) or not any(l.split("\t")[:2] == ["file", "tools/release.tsv"] for l in open(lk, encoding="utf-8")):
        v.append("tools/release.tsv is not locked (tools/lock.tsv needs its file row, relock --add tools/release.tsv): "
                 "unlocked, a later land could drop it and fall back to rev-only pins")
    lines = [l for l in open(rp, encoding="utf-8").read().splitlines() if l.strip()]
    if not lines or lines[0].split("\t") != ["package", "tag", "rev"]:
        return ["tools/release.tsv: header must be package<TAB>tag<TAB>rev"]
    try:
        man = {p["name"]: p for p in json.load(open(os.path.join(root, "lake-manifest.json")))["packages"]}
    except (OSError, ValueError, KeyError) as e:
        return [f"lake-manifest.json unreadable: {e}"]
    lake = open(os.path.join(root, "lakefile.toml"), encoding="utf-8").read()
    seen = set()
    for n, l in enumerate(lines[1:], 2):
        r = l.split("\t")
        if len(r) != 3:
            v.append(f"tools/release.tsv:{n}: want 3 columns, got {len(r)}")
            continue
        pkg, tag, rev = r
        if pkg in seen:
            v.append(f"tools/release.tsv:{n}: second row for {pkg}")
            continue
        seen.add(pkg)
        if not RELEASE_TAG.fullmatch(tag) or not re.fullmatch(r"[0-9a-f]{40}", rev):
            v.append(f"tools/release.tsv:{n}: {pkg}: tag must be vN.M[.P] and rev 40 hex, got {tag!r} {rev[:16]!r}")
            continue
        p = man.get(pkg)
        if not p or p.get("type") != "git":
            v.append(f"tools/release.tsv:{n}: {pkg} is not a git package of lake-manifest.json")
            continue
        for k in ("rev", "inputRev"):
            if p.get(k) != rev:
                v.append(f"{pkg}: lake-manifest.json {k} {str(p.get(k))[:11]} is not the {tag} rev {rev[:11]}")
        m = re.findall(rf'^\[\[require\]\]\nname = "{re.escape(pkg)}"\n(?:[^\[\n][^\n]*\n)*?rev = "([0-9a-f]*)"$',
                       lake, re.M)
        if m != [rev]:
            v.append(f"{pkg}: lakefile.toml [[require]] rev {m} is not the {tag} rev {rev[:11]}")
        url = p.get("url") or ""
        t = subprocess.run(["git", "-C", url, "rev-parse", "--verify", "-q", f"refs/tags/{tag}^{{commit}}"],
                           capture_output=True, text=True)
        if t.returncode or t.stdout.strip() != rev:
            v.append(f"{pkg}: tag {tag} in {url} " + (f"peels to {t.stdout.strip()[:11]}, not {rev[:11]}"
                     if t.returncode == 0 else "does not exist (pin a qualified release tag, not a main rev)"))
            continue
        # reviewer-2 M2: the qualification is read from the IMMUTABLE ANNOTATED TAG (launch-1's release_cut.py writes
        # "rev: <40hex>", "osw_qual: PASS:<log>", "phasec_qual: PASS:<log>" lines; M1: a cell is PASS iff the part
        # before the first ':' is PASS), never from a writable file or an environment override.
        k = subprocess.run(["git", "-C", url, "cat-file", "-t", f"refs/tags/{tag}"], capture_output=True, text=True)
        if k.stdout.strip() != "tag":
            v.append(f"{pkg}: tag {tag} is not an annotated tag ({k.stdout.strip() or 'unreadable'}): a release is cut "
                     "by release_cut.py as an annotated tag carrying its qualification")
            continue
        body = subprocess.run(["git", "-C", url, "cat-file", "tag", f"refs/tags/{tag}"], capture_output=True,
                              text=True).stdout.split("\n\n", 1)
        msg = body[1].splitlines() if len(body) == 2 else []
        field = lambda key: [l[len(key) + 2:] for l in msg if l.startswith(key + ": ")]
        if field("rev") != [rev]:
            v.append(f"{pkg}: tag {tag} message rev line(s) {[x[:11] for x in field('rev')]} are not exactly [{rev[:11]}]")
            continue
        q = {key: [x.split(":", 1)[0] for x in field(key)] for key in ("osw_qual", "phasec_qual")}
        if q != {"osw_qual": ["PASS"], "phasec_qual": ["PASS"]}:
            v.append(f"{pkg}: tag {tag} is not qualified (its message says {q}; want exactly one PASS line each)")
            continue
        info.append(f"INFO {pkg} pinned to release {tag} = {rev[:11]}")
    if "IsaWitness" not in seen:
        v.append("tools/release.tsv has no IsaWitness row (once the file exists, IsaWitness must pin a release)")
    return info + v


# ---------------------------------------------------------------- C-level (D2461 P10; Doug D2487)
DEPLOY_LEVELS = ("chip", "os-deployment")
PROGRAM_SCOPED_KINDS = ("launcher", "program-gate")
HALF_RE = re.compile(r"tools/premises\.tsv#([A-Za-z0-9][A-Za-z0-9-]*)")
FACTS_RE = re.compile(r"@facts:([A-Z][A-Za-z0-9]*)\.")


def c_level(root, mods):
    """C-level (D2461 note §3, Doug D2487 enforcing): the premise levels keep deployment facts and program facts
    apart. tools/premises.tsv rows carry a level (model|chip|os-deployment|program|retiring); a program set row
    (tools/programs/<p>/premises.tsv, level program) is the program HALF of a split deployment row when its tie
    names tools/premises.tsv#<ID>. Rules, all FAIL:
     L1 every premises.tsv level is valid, and a half names an existing premises.tsv row whose level is chip or
        os-deployment (a split is across levels: a deployment half and a program half).
     L2 a chip/os-deployment row whose statement names a program fact (@facts:<Program>.) has a program half.
     L3 the library of deployment constraints stays program-generic: only a constraints.tsv entry of kind
        'launcher' or 'program-gate' (PROGRAM_SCOPED_KINDS) may cite (column row) a program-level row, and a
        'program-gate' entry MUST cite a program set row (runtime-arch/ct-m3; kind approved by boss D2493 (Doug): a gate check of one
        program's process or image; the registry keeps it to that program's deploy profile).
     L4 no program set row has the id of a chip/os-deployment premises.tsv row (no deployment fact in a set);
        a set row's own level must be program (program_premises).
     L5 every chip/os-deployment row still in premises.tsv is in the library (a constraints.tsv entry cites it)
        or is the deployment half of a split: otherwise it is a deployment fact outside the library.
     L6 (reviewer-2 MED-1; model pins are LAWS) a model row names no program fact (@facts:<Program>.) and no
        program set row has its id (a half that names it already fails L1).
    retiring rows (D-TRUSTV/L, replaced by RunTrust) are exempt from L2-L6 until they are removed; L1 still
    checks their level.
    After D2461 P8 constraints.tsv's row column names the premises.tsv row an entry backs, so the note's
    prototype reading of L5 (a cited row is a DUPLICATE) no longer applies. A tree without a level column
    (pre-D2461) or without constraints.tsv has nothing to check."""
    t = os.path.join(root, "tools")
    pp, cp = os.path.join(t, "premises.tsv"), os.path.join(t, "constraints.tsv")
    if not os.path.isfile(pp):
        return []
    head = open(pp, encoding="utf-8").readline().rstrip("\n").split("\t")
    if "level" not in head:
        return ["INFO tools/premises.tsv has no level column (pre-D2461): C-level has nothing to check"]
    li, si = head.index("level"), head.index("statement")
    prem = {r[0]: r for r in read_tsv(pp, len(head))}
    sets = program_premises(root)
    v = []
    tie_col = {}    # reviewer-2 LOW-1: each set's tie column by its header name, not a fixed index
    for prog in {p for p, _ in sets.values()}:
        sh = open(os.path.join(t, "programs", prog, "premises.tsv"), encoding="utf-8").readline().rstrip("\n").split("\t")
        if "tie" not in sh:
            return [f"programs/{prog}/premises.tsv has no tie column: C-level cannot find the split halves"]
        tie_col[prog] = sh.index("tie")
    halves = {}
    for sid, (prog, r) in sets.items():
        for x in HALF_RE.findall(r[tie_col[prog]]):
            halves.setdefault(x, []).append(sid)
    for pid, r in prem.items():
        if r[li] not in PREMISE_LEVELS:
            v.append(f"L1 {pid}: level {r[li]!r} not in {PREMISE_LEVELS}")
    for x, sids in sorted(halves.items()):
        if x not in prem:
            v.append(f"L1 {', '.join(sids)}: tie names tools/premises.tsv#{x}, which is not a premises.tsv row")
        elif prem[x][li] not in DEPLOY_LEVELS:
            v.append(f"L1 {', '.join(sids)}: a program half of {x}, whose level {prem[x][li]!r} is not chip or "
                     "os-deployment (a split is across levels)")
    for pid, r in prem.items():
        facts = sorted(set(FACTS_RE.findall(r[si])))
        if r[li] in DEPLOY_LEVELS and facts and pid not in halves:
            v.append(f"L2 {pid}: {r[li]} row names program facts {facts} and has no program half "
                     "(a set row whose tie names tools/premises.tsv#" + pid + ")")
    cons = []
    if os.path.isfile(cp):
        ch = open(cp, encoding="utf-8").readline().rstrip("\n").split("\t")
        cons = [dict(zip(ch, c)) for c in read_tsv(cp, len(ch))]
    prog_rows = set(sets) | {pid for pid, r in prem.items() if r[li] == "program"}
    cited = {}
    for c in cons:
        if c.get("row", "-") != "-":
            cited.setdefault(c["row"], []).append(c["id"])
            if c["row"] in prog_rows and c["kind"] not in PROGRAM_SCOPED_KINDS:
                v.append(f"L3 {c['id']}: a {c['kind']} entry of the deployment library cites the program row "
                         f"{c['row']} (a per-program check is kind launcher or program-gate; the library stays "
                         "program-generic)")
        if c["kind"] == "program-gate" and c.get("row", "-") not in sets:
            v.append(f"L3 {c['id']}: a program-gate entry must cite a program set row, not {c.get('row', '-')!r}")
    for sid, (prog, r) in sets.items():
        if sid in prem and prem[sid][li] in DEPLOY_LEVELS:
            v.append(f"L4 programs/{prog}/premises.tsv: {sid} is a {prem[sid][li]} row of premises.tsv "
                     "(a deployment fact in a program set)")
    for pid, r in prem.items():
        if r[li] in DEPLOY_LEVELS and pid not in cited and pid not in halves:
            v.append(f"L5 {pid}: {r[li]} fact outside the library (no constraints.tsv entry cites it and it is "
                     "not the deployment half of a split)")
    for pid, r in prem.items():
        if r[li] != "model":
            continue
        facts = sorted(set(FACTS_RE.findall(r[si])))
        if facts:
            v.append(f"L6 {pid}: model row names program facts {facts} (a model pin is a law; a deployment or "
                     "program value is a D fact)")
        if pid in sets:
            v.append(f"L6 {pid}: model row's id is in the {sets[pid][0]} program set")
    n = {L: sum(1 for r in prem.values() if r[li] == L) for L in PREMISE_LEVELS}
    return [f"INFO {len(prem)} premises.tsv rows {n}; {len(sets)} program set rows, {len(halves)} split; "
            f"{len(cons)} constraints"] + v


GATES = [("G-dep", g_dep), ("C-layer", c_layer), ("C-importall", c_importall), ("C-card", c_card),
         ("C-generic", c_generic), ("C-thin", c_thin), ("C-split", c_split), ("C-claim", c_claim), ("G-exec", g_exec),
         ("C-time", c_time), ("G-ledger", g_ledger), ("G-lock", g_lock),
         ("C-srcpin", c_srcpin), ("C-flow", c_flow), ("C-gen", c_gen), ("C-const", c_const),
         ("C-regress", c_regress), ("C-regen", c_regen), ("C-constraint", c_constraint),
         ("C-evidence", c_evidence), ("C-release", c_release), ("C-level", c_level)]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=".")
    ap.add_argument("--only", help="run only these checks (comma-separated names)")
    ap.add_argument("--no-semantic", action="store_true", help="tools/landcheck (Doug D2452) without a built "
                    "tree: the semantic parts become INFO lines; never used by the land hook")
    ap.add_argument("--build-log", help="the hook's lake build log (C-time)")
    ap.add_argument("--build-wall", type=float, help="the hook's build wall time in seconds (C-time)")
    ap.add_argument("--base", help="the land base commit (the hook's old master tip; default refs/heads/master): "
                    "C-claim's ruling guard compares WITNESS_EXEMPT_IDS and claim statuses against it")
    ap.add_argument("--write-vocab", action="store_true", help="relock: write tools/card-vocab.tsv and "
                    "tools/card-vocab-names.tsv from the semantic run, then exit")
    ap.add_argument("--today", help="test only: run as of this later date YYYY-MM-DD (Doug D2301 expiry; "
                    "never earlier than the real UTC date)")
    a = ap.parse_args()
    if a.today is not None and parse_date(a.today) is None:
        ap.error("--today must be YYYY-MM-DD")
    ARGS.build_log, ARGS.build_wall, ARGS.base, ARGS.today = a.build_log, a.build_wall, a.base, a.today
    ARGS.no_semantic = a.no_semantic
    only = set(a.only.split(",")) if a.only else None
    if only and only - {n for n, _ in GATES}:
        ap.error("--only: unknown check(s) " + ", ".join(sorted(only - {n for n, _ in GATES})))
    root = os.path.abspath(a.root)
    t0 = time.perf_counter()
    mods = parse(root)
    print(f"parse: {len(mods)} files {time.perf_counter() - t0:.4f} s")
    if a.write_vocab:
        write_vocab(root, mods)
        return
    bad = 0
    if not mods:
        print(f"no {LIB} sources under {root}"); bad += 1
    for name, fn in GATES:
        if only and name not in only:
            continue
        t = time.perf_counter()
        try:
            v = fn(root, mods)
        except Exception as e:             # fail-closed
            v = [f"check crashed: {type(e).__name__}: {e}"]
        info = [x for x in v if x.startswith("INFO ")]
        v = [x for x in v if not x.startswith("INFO ")]
        print(f"{name}: {'OK' if not v else 'FAIL ' + str(len(v))} {time.perf_counter() - t:.4f} s")
        for x in info:
            print("  " + x)
        for x in v:
            print("  " + x)
        bad += len(v)
    print(f"total {time.perf_counter() - t0:.4f} s")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
