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
import argparse, ast, collections, glob, hashlib, datetime, json, os, re, shutil, subprocess, sys, time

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
            if depth == 0: out.append(" ")  # Lean comments separate tokens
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
            if not s or s == "module" or s == "prelude":
                continue
            m = IMPORT_RE.match(s)
            if m and not body_started:
                self.imports.append((ln, m["mod"], bool(m["pub"]), bool(m["all"])))
            elif m or re.match(r"^(?:module|prelude)\b", s) or re.match(r"^(?:(?:public|private|meta|module|prelude)\s+)*import\b", s):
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


# D2544. Framework areas are implicit. An additional area inherits every framework check.
def framework(name):
    p = name.split(".")
    return len(p) >= 2 and p[0] == LIB and p[1] != "Programs"


def ownership(lake, mods):
    """Match source ownership to an exact partition by Lake library and canonical module path."""
    v, areas, seen = [], set(), set()
    for m in mods:
        p = m.parts
        if (len(p) < 3 or p[0] != LIB or any(x.casefold() == "generic" for x in p) or
                p[1].casefold() == "programs" and (p[1] != "Programs" or len(p) < 4) or
                not all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", x) for x in p) or
                m.rel != os.path.join(*p) + ".lean"):
            v.append(f"{m.rel}: invalid owner or noncanonical path")
            continue
        if m.name in seen:
            v.append(f"{m.rel}: duplicate module")
        seen.add(m.name)
        areas.add(p[1])
        for ln, imp, _, _ in m.imports:
            q = imp.split(".")
            if "«" in imp or "»" in imp or q[0] == "_root_" or (
                    q[0] == LIB and (len(q) < 3 or any(x.casefold() == "generic" for x in q) or
                    q[1].casefold() == "programs" and (q[1] != "Programs" or len(q) < 4))):
                v.append(f"{m.rel}:{ln}: noncanonical import or library root {imp}")
            if (p[1] == "Programs" and q[:2] == [LIB, "Programs"] and
                    len(q) >= 3 and p[2] != q[2]):
                v.append(f"{m.rel}:{ln}: sibling program import {imp}")
            if framework(m.name) and q[:2] == [LIB, "Programs"]:
                v.append(f"{m.rel}:{ln}: framework imports {imp}")
    if not areas or "Programs" not in areas or len(areas) == 1:
        v.append("missing framework or application sources")
    if not isinstance(lake, dict) or lake.get("name") != LIB or lake.get("srcDir", ".") != ".":
        return v + ["invalid package or alternate source root"]
    libs, defaults = lake.get("lean_lib"), lake.get("defaultTargets")
    if not isinstance(libs, list) or not isinstance(defaults, list):
        return v + ["explicit libraries and default targets required"]
    targets = {LIB + "." + a for a in areas}
    if (len(defaults) != len(targets) or not all(isinstance(n, str) for n in defaults)
            or set(defaults) != targets):
        v.append("default targets must cover each source area once")
    expect = [{"name": n, "roots": [], "globs": [n + ".+"]} for n in sorted(targets)]
    if (len(libs) != len(expect) or any(row not in libs for row in expect)):
        v.append("require one exact library glob per area, no alternate roots")
    return v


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
    v += ownership(lf, mods)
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
    if len(pk) != len(man.get("packages", [])): v.append("duplicate package name in lake-manifest.json")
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
# CertiFFI.<Area> or CertiFFI.Programs.<prog>) that names one; a module in no ranked lane (shared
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
            v.append(f"{m.rel}: misplaced or noncanonical import")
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
    CertiFFI.Programs.<p>, or a lane root CertiFFI.<Area>); no import of an aggregate module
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
            if imp in DEP_ROOTS or imp == LIB or (p[0] == LIB and len(p) == 2) \
                    or (p[:2] == [LIB, "Programs"] and len(p) == 3) or (p[:2] == [LIB, "Generic"]):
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

def owner_view(root):
    import runpy
    if root not in _views:
        _views[root] = runpy.run_path(os.path.join(os.path.dirname(os.path.realpath(__file__)), 'owner_records.py'))['view'](root)
    return _views[root]


_views = {}


def installation(root):
    rows = read_tsv(owner_view(root) / 'tools/deployment.tsv', 7)
    if len(rows) != 1:
        raise ValueError("expected one active deployment binding")
    return rows[0]


def active_owner(root):
    """Resolve the active deployment through the verified program registry."""
    from pathlib import Path
    parts = installation(root)[2].split(".")
    if len(parts) < 4 or parts[:2] != ["CertiFFI", "Programs"] or not parts[2].isidentifier():
        raise ValueError("deployment runtime has no program owner")
    return Path(root) / "CertiFFI" / "Programs" / parts[2]


def semantic_policy(root):
    """Keep owner data out of executable Lean by checking a closed grammar."""
    rows = read_tsv(owner_view(root) / "tools/semantic-policy.tsv", 3)
    program, _, runtime, _, _, bridge, _ = installation(root)
    claims = {c for c, _, p, _, _, status, *_ in read_tsv(owner_view(root) / "tools/claims.tsv", CLAIMS_COLS)
              if p == program and (citable_status(status) or status == "OPEN")}
    selected = {}
    marker = parent = None
    for kind, name, value in rows:
        if (kind == "parent" and parent is None and name == bridge + ".RunConditions"
                and re.fullmatch(r"[A-Za-z_][\w.]*", name) and value == "toRunConditions"):
            parent = name
        elif (kind == "selected" and name not in selected and name in claims
              and name.startswith(runtime + ".") and re.fullmatch(r"[A-Za-z_][\w'.]*", name)
              and value in ("concl→∃k0∃ys∃ks.2→→.2→", "concl→∃k0∃ys∃ks.2.2→→.2→")):
            selected[name] = value
        elif (kind == "image" and marker is None and name == "marker"
              and re.fullmatch(r"GENERATED by tools/evidence/cc-image/gen-[a-z0-9_-]+-image\.py", value)):
            marker = value
        else:
            raise ValueError(f"invalid or duplicate semantic policy row {kind} {name}")
    if not parent or not marker or len(set(selected.values())) != len(selected):
        raise ValueError("incomplete semantic policy")
    return parent, selected, marker


def instantiate_semantic(root, body):
    _, selected, _ = semantic_policy(root)
    patterns = {
        'none -- selected paths': "".join(f'if claim == "{name}".toName then some "{value}" else '
                                          for name, value in selected.items()) + "none",
    }
    for pattern, value in patterns.items():
        if body.count(pattern) != 1:
            raise ValueError("invalid semantic template")
        body = body.replace(pattern, value)
    return body


def read_programs(root):
    """tools/programs.tsv: program, elf_sha256, symbol_prefix (header line first)."""
    rows = []
    with open(os.path.join(owner_view(root), "tools", "programs.tsv"), encoding="utf-8") as f:
        lines = [l.rstrip("\n") for l in f if l.strip()]
    for l in lines[1:]:
        c = l.split("\t")
        if len(c) != 3 or not re.fullmatch(r"[0-9a-f]{64}", c[1]) or not c[2]:
            raise ValueError(f"programs.tsv: bad row {l!r}")
        rows.append(c)
    return rows


def c_generic_graph(root, mods):
    """C-generic, graph and literal parts (the semantic part runs with the other semantic checks):
    no framework module imports CertiFFI.Programs.*, and no framework source (comments
    included) contains a registered program's ELF digest (full, or its first 8 hex digits) or symbol
    prefix (tools/programs.tsv)."""
    try:
        progs = read_programs(root)
    except Exception as e:
        return [f"cannot read tools/programs.tsv: {e}"]
    v = []
    owners = {m.parts[2] for m in mods if m.parts[:2] == [LIB, "Programs"] and len(m.parts) > 2}
    identifiers = {o: re.compile(r"(?<![A-Za-z0-9])" + re.escape(o) + r"(?![A-Za-z0-9])", re.I)
                   for o in owners}
    for m in mods:
        if not framework(m.name):
            continue
        for ln, imp, _, _ in m.imports:
            if imp.split(".")[:2] == [LIB, "Programs"]:
                v.append(f"{m.rel}:{ln}: framework imports {imp}")
        low = m.raw.casefold()
        for marker, pattern in identifiers.items():
            if marker.casefold() in low and pattern.search(m.raw) or pattern.search(m.rel):
                v.append(f"{m.rel}: application identifier {marker}")
        for prog, digest, prefix in progs:
            for lit in (digest, digest[:8]):
                i = low.find(lit)
                if i >= 0:
                    v.append(f"{m.rel}:{m.raw.count(chr(10), 0, i) + 1}: digest of {prog}")
                    break
            i = low.find(prefix.casefold())
            if i >= 0:
                v.append(f"{m.rel}:{m.raw.count(chr(10), 0, i) + 1}: symbol prefix {prefix} of {prog}")
    return v



def c_regress(root, mods):
    """C-regress (D2177 STEP A acceptance, reviewer-2): every Lean regression file listed in
    tools/regressions.tsv (path relative to root, under tools/; note) elaborates against the built
    tree (`lake env lean -DwarningAsError=true`, nothing written under root). A listed file that is
    missing, outside tools/, or not a .lean file fails; an empty registry passes."""
    import subprocess
    path = os.path.join(owner_view(root), "tools", "regressions.tsv")
    if not os.path.exists(path):
        return []
    try:
        rows = read_tsv(path, 2)
    except Exception as e:
        return [f"cannot read tools/regressions.tsv: {e}"]
    lake = shutil.which("lake") or os.path.expanduser("~/.elan/bin/lake")
    v = [NOT_BUILT] if rows and not ARGS.no_semantic and not_built(root) else []
    for rel, _ in rows:
        f = os.path.realpath(os.path.join(owner_view(root), rel))
        if not (f.startswith(os.path.join(os.path.realpath(owner_view(root)), "tools") + os.sep)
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
        if NOT_BUILT in v:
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

# A check returns findings. One that begins with NOT_RUN says that the check could not run because something it needs was never
# there: what, and which command brings it. It is no pass: gates.py ends with exit code 3, and a land refuses every code but 0.
# In doubt it is a failure: a file that is there but damaged, or a build that is there in part, is never NOT RUN.
NOT_RUN = "NOT RUN "
PART = "INFO ran only in part: "       # an OK that covers less than the check's name says
ELSEWHERE = "needs the kernel of our own computer"      # no command brings this one
NOT_BUILT = NOT_RUN + ("this check needs the compiled library. Build it as docs/BUILDING.md says (about an hour), then "
                       "lake build @IsaWitness, then run python3 tools/gates.py again")


def not_built(root):
    """Has nothing of CertiFFI been compiled yet? A build that is there in part counts as no."""
    build = os.path.join(root, ".lake", "build")
    return not any(os.path.lexists(os.path.join(build, d, LIB + e)) for d in ("lib/lean", "ir") for e in ("", ".olean"))


def isawitness_not_compiled(root, stdout, stderr=""):
    """The NOT RUN line, if this output of the semantic run says only that a file of IsaWitness was never compiled; else None.
    Lean writes to stdout; on stderr Lake may write notes, but no error.
    `lake build` compiles just the part of IsaWitness that CertiFFI imports. Looked up on the disk: the module has its source
    and nothing compiled, and no module of the package is compiled by half or has an empty file. NOT SEEN: whether a file
    that is there is damaged in another way; Lean finds that once the missing ones are there."""
    m = re.fullmatch(r"\S*PhasecSemantic\.lean:1:0: error: object file '(.+)' of module (IsaWitness(?:\.\w+)+) does not exist",
                     "\n".join(l for l in stdout.splitlines() + [l for l in stderr.splitlines() if "error" in l.lower()] if l.strip()))
    package = os.path.join(root, ".lake", "packages", "IsaWitness")
    lib, ir = (os.path.join(package, ".lake", "build", d) for d in ("lib/lean", "ir"))
    if not m or os.path.realpath(m[1]) != os.path.realpath(os.path.join(lib, *m[2].split("."))) + ".olean":
        return None
    missing, count = set(), 0
    for folder, _, files in os.walk(os.path.join(package, "IsaWitness")):
        rel = os.path.relpath(folder, package)
        have = collections.defaultdict(set)
        for base in (lib, ir):
            for f in list(os.scandir(os.path.join(base, rel))) if os.path.isdir(os.path.join(base, rel)) else ():
                if f.is_file(follow_symlinks=False) and "." in f.name:
                    if not f.stat().st_size:
                        return None
                    have[f.name.split(".")[0]].add(f.name.split(".", 1)[1])
                elif f.is_symlink() and not f.is_dir():
                    return None
        for f in files:
            if f.endswith(".lean"):
                count += 1
                if "olean" not in have[f[:-5]]:
                    if have[f[:-5]]:
                        return None
                    missing.add(os.path.join(rel, f)[:-5].replace(os.sep, "."))
    if m[2] not in missing:
        return None
    return (f"{NOT_RUN}this check needs all of IsaWitness compiled. Nothing is wrong with your build: lake build compiles only what "
            f"CertiFFI uses, and {len(missing)} of the {count} files are left. To run it: lake build @IsaWitness && python3 tools/gates.py "
            "(the build took 5 to 6 minutes with 32 cores; 3 GB of disk)")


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
    if missing and not_built(root):
        _SEM[key] = ([], NOT_BUILT)
        return _SEM[key]
    if missing:
        _SEM[key] = ([], "no .olean for " + ", ".join(missing) + " (build first)")
        return _SEM[key]
    with open(os.path.join(root, "tools", "semantic.lean.in"), encoding="utf-8") as f:
        body = instantiate_semantic(root, f.read())
    # Doug D2143: every check of the run in one #phasec_all block, G-exec first: the later checks
    # read the dependency map its closure walk builds (tools/semantic.lean.in); checks and order unchanged
    program, profile, runtime, instance, *_ = installation(root)
    if any(row[2] == program for row in read_tsv(os.path.join(owner_view(root), "tools", "claims.tsv"), CLAIMS_COLS)):
        api = deployment(root)
        lib, _, _ = api["verify"](root)
        _, requirements, *_ = api["composite"](root)
        body += "\n" + api["instance_checks"](lib, {c for p,c,_ in requirements if p == profile}, runtime, instance)
    body += "\n#phasec_all\n#phasec_semantic\n"
    try:
        claims, premises, heads = read_claims(root)
        conditional = conditional_prefixes(
            read_tsv(owner_view(root) / "tools/claims.tsv", CLAIMS_COLS), premise_table(root))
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
    body += "".join(f"\n#phasec_witness {thm} {witness[thm]} \"{eff[thm]}\" [{q(unex[thm])}] [{q([installation(root)[6]])}]"
                    f" [{q(['|'.join(e) for e in WITNESS_EXEMPT_IDS.get(thm, ())])}] [{q(conditional.get(thm, []))}]\n"
                    for thm, _, _ in claims if witness[thm] != "-")
    try:   # statement theorems (burn-3 MED-1): listed, never inferred from a name
        stmts = [r[0] for r in read_tsv(os.path.join(owner_view(root), "tools", "card-statements.tsv"), 2)]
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
        selections = card_selections(root)
        cardc = [(c, m) for c, m, _ in selections]
        data = read_card_data(root)
    except Exception as e:
        _SEM[key] = ([], f"cannot read the interface lists: {e}")
        return _SEM[key]
    body += f"\n#phasec_card {CARD_VOCAB_DEPTH} [{', '.join(cardm)}] [{', '.join(oswm)}] [{', '.join(defm)}]" \
            f" [{', '.join(c for c, _ in oswc)}] [{', '.join(m for _, m in oswc)}]" \
            f" [{', '.join(c for c, _ in cardc)}] [{', '.join(m for _, m in cardc)}]" \
            f" [{q([c for c, _ in data])}] [{q([m for _, m in data])}] [{q([s for _, _, s in selections])}]\n"
    body += f"\n#phasec_nocite [{', '.join(nocite)}] [{', '.join(c for c, _, _ in claims)}]\n"
    body += f"\n#phasec_premise_proved [{q(heads)}]\n"
    try:
        stays = below_stay(root)
        for table in (BELOW_RUN, BELOW_DEFS_RUN):     # C-below reads this run's tables, never older ones
            if os.path.exists(os.path.join(root, table)):
                os.remove(os.path.join(root, table))
    except (OSError, ValueError) as e:
        _SEM[key] = ([], f"cannot prepare C-below: {e}")
        return _SEM[key]
    body += "\n#phasec_below " + " ".join("[" + ", ".join(names) + "]" for names in stays) + "\n"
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
                    "".join(f"import {m}\n" for m in dict.fromkeys(cardm + defm + [s for _, _, s in selections])) + body)
        try:
            r = subprocess.run([lake, "env", "lean", gen], cwd=root, capture_output=True, text=True,
                               timeout=600)   # DOUG D2841 (was 170 s)
        except subprocess.TimeoutExpired:
            _SEM[key] = ([], "semantic run timed out (600 s)")
            return _SEM[key]
    out = (r.stdout + r.stderr).splitlines()
    done = [l for l in out if "SEM DONE" in l]
    err = None if (r.returncode == 0 and done) else \
        r.returncode != 0 and isawitness_not_compiled(root, r.stdout, r.stderr) or \
        "semantic run did not complete: " + " | ".join([l for l in out if "error" in l][:3] or out[-3:])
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
    if err is None and not any("SEM BELOW DONE" in l for l in out):
        err = "C-below check did not complete"
    if err is None:
        for thm, _, _ in claims:
            if not any(f"SEM CLAIM DONE {thm} " in l for l in out):
                err = f"C-claim check of {thm} did not complete"
            elif witness[thm] != "-" and not any(f"SEM WITNESS DONE {thm} " in l for l in out):
                err = f"C-claim witness check of {thm} did not complete"
    _SEM[key] = ([l.split("SEM ", 1)[1] for l in out if "SEM " in l and ("SEM OWN " in l or "DONE" not in l)], err)
    return _SEM[key]


def sem_bad(root, mods, check):
    lines, err = semantic(root, mods)
    if err:
        return [err]
    tag = check + " BAD "
    return [l[len(tag):] for l in lines if l.startswith(tag)]


def compiled_edges(mods, lines):
    """Every local source and every direct local import has an exact compiled peer."""
    expected = {m.name: [i for _, i, _, _ in m.imports if i.split(".")[0] == LIB] for m in mods}
    seen = set()
    bad = []
    for line in lines:
        if not line.startswith("OWN "):
            continue
        _, name, data = line.split(" ", 2)
        if name in seen or name not in expected or json.loads(data) != expected[name]:
            bad.append(f"{name}: unexpected module, duplicate or mismatched compiled edges")
        seen.add(name)
    if not expected or len(expected) != len(mods) or expected.keys() != seen:
        bad.append(f"missing or inconsistent module inventory {sorted(expected.keys() ^ seen)[:6]}")
    return bad


def c_generic(root, mods):
    """Check the source tree, then resolve every owner and reference in the shared Lean pass."""
    bad = c_generic_graph(root, mods)
    lines, error = semantic(root, mods)
    if error:
        return bad + [error]
    bad.extend(compiled_edges(mods, lines))
    # Lake may leave removed modules behind, including nested auxiliaries.
    library = os.path.join(root, ".lake/build/lib/lean")
    expected = {m.name for m in mods}
    actual = set()
    if any(os.path.islink(os.path.join(root, p)) for p in
           (".lake", ".lake/build", ".lake/build/lib", ".lake/build/lib/lean",
            ".lake/build/lib/lean/" + LIB)):
        bad.append("linked compiled module root")
    for dp, dirs, fs in os.walk(os.path.join(library, LIB)):
        if any(os.path.islink(os.path.join(dp, n)) for n in dirs):
            bad.append("linked compiled module directory")
        for f in fs:
            if not f.endswith((".olean", ".olean.private", ".olean.server")):
                continue
            path = os.path.join(dp, f)
            if os.path.islink(path) or not os.path.getsize(path):
                bad.append("linked or empty compiled module " + path)
            name = os.path.relpath(path, library).split(".olean", 1)[0].replace(os.sep, ".")
            if f.endswith(".olean"):
                actual.add(name)
            elif name not in expected:
                bad.append("stale compiled auxiliary " + name)
    if actual != expected:
        bad.append("compiled module inventory differs from source")
    return bad + sem_bad(root, mods, "C-generic")


def program_lane(name):
    """(program, lane) of a CertiFFI.Programs.<p>.<lane>... module, else None."""
    p = name.split(".")
    if p[:2] != [LIB, "Programs"] or len(p) < 4:
        return None
    return (p[2], p[3])


def c_thin(root, mods):
    """C-thin. Graph: sibling programs are disjoint. An import between lanes of one program targets a module with an `Interface` component. The framework may be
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
            if b is not None and b[0] != a[0]:
                v.append(f"{m.rel}:{ln}: sibling program import {imp}")
            elif imp in local and b is not None and b != a and "Interface" not in imp.split("."):
                v.append(f"{m.rel}:{ln}: cross-lane import {imp} is not an Interface module")
    return v + sem_bad(root, mods, "C-thin")


def c_split(root, mods):
    """Report proofs in Defs/Interface and non-private definitions in Proofs (Doug D2651).
    The shared semantic checks retain their own independent verdicts."""
    try:
        findings, err = sem_bad(root, mods, "C-split"), semantic(root, mods)[1]
    except Exception as exc:
        return [f"{PART}C-split report unavailable: {type(exc).__name__}: {exc}"]
    if err and not err.startswith("INFO "):      # nothing was looked at; the checks that need the same run say if it is a failure
        return [err] if err.startswith(NOT_RUN) else [f"{PART}no C-split report (report only, D2651): {err}"]
    if not findings:
        return ["INFO C-split (report only, D2651): no findings"]
    return ["INFO C-split (report only, D2651): " + item.removeprefix("INFO ") for item in findings]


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
    sp = os.path.join(owner_view(root), "tools", "program-premises", "sets.tsv")
    if not os.path.isfile(sp):
        return {}
    pins = {r[0]: r[1] for r in read_tsv(os.path.join(owner_view(root), "tools", "programs.tsv"), 3)}
    out = {}
    for prog, sha, _facts, _family in read_tsv(sp, 4):
        if pins.get(prog) != sha:
            raise ValueError(f"program-premises/sets.tsv: {prog} {sha[:8]} is not its tools/programs.tsv pin")
        for r in read_tsv(os.path.join(owner_view(root), "tools", "programs", prog, "premises.tsv"), PROGRAM_PREMISE_COLS):
            pid, kind, level = r[0], r[1], r[7]
            if kind not in PREMISE_KINDS or kind == "v1deploy-param":
                raise ValueError(f"programs/{prog}/premises.tsv: {pid}: kind {kind!r} is not a program premise kind")
            if level != "program":
                raise ValueError(f"programs/{prog}/premises.tsv: {pid}: level {level!r} in a program set (must be 'program')")
            if pid in out:
                raise ValueError(f"programs/{prog}/premises.tsv: {pid} is also in the {out[pid][0]} set")
            out[pid] = (prog, r)
    return out


CARD_KINDS = ("card", "defs", "route")


def read_card_data(root):
    """Exact raw seeds. Never enter the citable theorem set or authorize imports."""
    rows = read_tsv(os.path.join(root, "tools", "card-data.tsv"), 2)
    if len(rows) != len({c for c, _ in rows}):
        raise ValueError("card-data.tsv: duplicate constant")
    for c, m in rows:
        if (not re.fullmatch(r"[A-Za-z_][\w'.!?]*", c) or
                not re.fullmatch(r"[A-Za-z_]\w*(\.[A-Za-z_]\w*)*", m) or
                m.split(".")[0] not in ISA_ROOTS):
            raise ValueError(f"card-data.tsv: bad row {c!r} {m!r}")
    return [(c, m) for c, m in rows]


def card_routes(root):
    """Graph permissions only. No route contributes any name to V or D."""
    out = set()
    for m, k, _ in read_tsv(os.path.join(root, "tools", "card-interface.tsv"), 3):
        if k != "route":
            continue
        if (m in out or (m != "Sail.AbstractRealRat" and not re.fullmatch(r"IsaWitness(?:\.[A-Za-z_]\w*)+", m)) or
                (m not in ("IsaWitness.Base.Tools.InputDecide", "Sail.AbstractRealRat") and
                 not {"Interface", "Export"}.intersection(m.split(".")))):
            raise ValueError(f"card-interface.tsv: duplicate or non-public route {m!r}")
        out.add(m)
    return out


def card_selections(root):
    """Read exact theorem grants. Import routes confer no theorem privileges."""
    rows = read_tsv(os.path.join(root, "tools", "card-constants.tsv"), 3)
    if len({c for c, _, _ in rows}) != len(rows):
        raise ValueError("duplicate named card grant")
    for c, m, _ in rows:
        if c.rsplit(".", 1)[-1] in {
            "pmuInstSpec_quietChoicePair_discharged",
            "spePre_quietChoicePair_discharged",
            "pmuInstRetired_quietChoicePair_discharged",
            "ct0_chain_fetched",
            "retWord_spair",
            "retWord_hdec",
            "ret_decodeExecute_spair_off",
            "ret_decodeExecute_spair_offR",
            "ret_decodeExecute_spair_offS",
            "ret_decodeExecute_spair_offSR",
            "sret_decode_pair_off",
        }:
            raise ValueError(f"card-constants.tsv: known-vacuous grant {c}")
        if not (re.fullmatch(r"[A-Za-z_][\w'.!?]*", c) and re.fullmatch(r"[A-Za-z_]\w*(\.[A-Za-z_]\w*)*", m)
                and m.split(".")[0] in ISA_ROOTS):
            raise ValueError(f"card-constants.tsv: bad row {c!r} {m!r}")
    for _, m, route in rows:
        if (not re.fullmatch(r"[A-Za-z_]\w*(\.[A-Za-z_]\w*)*", route)
                or (m.split(".")[0] == "IsaWitness" and
                    (not route.startswith("IsaWitness.") or not {"Export", "Interface"}.intersection(route.split("."))))
                or (m.split(".")[0] != "IsaWitness" and route != m)):
            raise ValueError(f"card-constants.tsv: invalid public selection {route!r} for {m!r}")
    return rows


def read_card_constants(root):
    return [(c, m) for c, m, _ in card_selections(root)]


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
    if len({r[0] for r in rows}) != len(rows):
        raise ValueError("card-interface.tsv: duplicate module or overlapping permission")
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

# Doug-listed exemptions BY CLAUSE ID for one claim (reviewer-2 (b'): never by clause shape), each with
# its ruling, expiry and the content hash of the clause it was given for (Doug D2171; C-claim prints the
# current hash when it differs: a changed clause needs a re-issued ruling):
# {claim theorem: ((clause id, ruling, until, clause hash), ...)}; `until` is a hard expiry date
# YYYY-MM-DD (Doug D2266): past it C-claim fails, and only a new ruling id moves it. An id here may be
# exempted for that claim even without an exemptable guard; the INFO label names the ruling, and
# C-claim prints a WARN line (debt, reviewer-2) for every entry while it exists. Empty until Doug rules.
WITNESS_EXEMPT_IDS = {
    # D2508 retired all eight D2484 step exemptions. See tools/rulings.tsv.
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
    type is generated from the claim (#phasec_witness). wkind (Doug D2464, ratified D2589, release check): the
    witness's kind, joint | recorded | replay (`-` when there is no witness); C-wkind checks it.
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
    claims = read_tsv(os.path.join(owner_view(root), "tools", "claims.tsv"), CLAIMS_COLS)
    prem = premise_table(root)
    for thm, shape, _, pl, _, st, wit, unex, _ in claims:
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
    # No row can be defined in more than one set, even with an identical body.
    have = {r[0] for r in prem}
    for pid, (prog, r) in program_premises(root).items():
        if pid in have:
            raise ValueError(f"programs/{prog}/premises.tsv: duplicate premise id {pid}")
        if r[2] != "-":
            if not NAME_RE.match(r[2]):
                raise ValueError(f"programs/{prog}/premises.tsv: {pid}: bad constant {r[2]!r}")
            heads.append(f"{r[2]}={pid}")
    return [(c[0], c[1], [x for x in c[3].split(",") if x != "-"]) for c in claims], params, heads


def conditional_note(claim, note):
    """One canonical marker, shared by semantic dispatch and base protection."""
    if "CONDITIONAL" not in note:
        return False
    marker = f"CONDITIONAL[{claim}]"
    if (note != marker and not note.startswith(marker + " ")) or note.count("CONDITIONAL") != 1:
        raise ValueError(f"{claim}: invalid CONDITIONAL label")
    return True


def conditional_prefixes(claims, premises):
    """D3026. Only explicitly labelled claims opt in. The premise column fixes order."""
    if not any("CONDITIONAL" in r[4] for r in claims):
        return {}
    if len({r[0] for r in claims}) != len(claims):
        raise ValueError("duplicate claim ID in conditional registry")
    counts = collections.Counter(r[2] for r in premises)
    rows = {r[0]: r for r in premises}
    if len(rows) != len(premises):
        raise ValueError("duplicate premise ID")
    result = {}
    for claim, _, _, ids, note, status, witness, _, kind in claims:
        if not conditional_note(claim, note):
            continue
        if kind != "joint" or witness == "-" or status == "SUSPENDED":
            raise ValueError(f"{claim}: invalid CONDITIONAL claim label or witness")
        names = []
        for pid in ids.split(","):
            row = rows.get(pid)
            if (not row or row[1] != "model-premise" or row[4] != "Doug"
                    or row[6:] != ["accepted", "model"] or not NAME_RE.fullmatch(row[2])
                    or counts[row[2]] != 1 or row[2] in names):
                raise ValueError(f"{claim}: ineligible CONDITIONAL premise {pid}")
            names.append(row[2])
        result[claim] = names
    return result


def claim_status(root):
    """{theorem: status} from tools/claims.tsv (read_claims validates it)."""
    return {c[0]: c[5] for c in read_tsv(os.path.join(owner_view(root), "tools", "claims.tsv"), CLAIMS_COLS)}


def claim_witness(root):
    """{theorem: witness} from tools/claims.tsv (`-`: none)."""
    return {c[0]: c[6] for c in read_tsv(os.path.join(owner_view(root), "tools", "claims.tsv"), CLAIMS_COLS)}


def claim_unexercised(root):
    """{theorem: [guarded-clause ids; `id@L`: L proves it vacuous at claim level, Doug D2157]} from
    tools/claims.tsv (D2084 spec v2; `-`: none)."""
    return {c[0]: [x for x in c[7].split(",") if x != "-"]
            for c in read_tsv(os.path.join(owner_view(root), "tools", "claims.tsv"), CLAIMS_COLS)}


def ruling_ids(r):
    """The Doug/boss ruling ids a WITNESS_EXEMPT_IDS ruling field names (`D2106`, `D2157b`, ...)."""
    return frozenset(re.findall(r"\bD\d+[a-z]?\b", r))


def default_base(root):
    """Land base ref: explicit --base, else refs/heads/master -> refs/heads/main -> HEAD."""
    if ARGS.base:
        return ARGS.base
    import subprocess
    for ref in ("refs/heads/master", "refs/heads/main", "HEAD"):
        r = subprocess.run(["git", "-C", root, "rev-parse", "--verify", "-q", ref],
                           capture_output=True, text=True)
        if r.returncode == 0:
            return ref
    return "refs/heads/master"


def protect_unconditional(previous, claims):
    """D3027. A new note cannot downgrade an existing claim or its OPEN stub."""
    for t, _, _, _, note, status, *_ in claims:
        if not conditional_note(t, note):
            continue
        for name in [t] + ([status[7:]] if status.startswith("PROVED:") else []):
            if name in previous and not conditional_note(name, previous[name]):
                raise ValueError(f"{t}: cannot downgrade unconditional {name}")


def land_base(root, claims):
    """(WITNESS_EXEMPT_IDS, {claim: status}) at the land base: --base (the hook passes its old master
    tip, so a racing land cannot move it), else refs/heads/master (a lander's own run)."""
    base = default_base(root)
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
    names = subprocess.check_output(["git", "-C", root, "ls-tree", "-r", "--name-only", base], text=True)
    sources = [p for p in names.splitlines() if p == "tools/claims.tsv" or
               re.fullmatch(r"CertiFFI/Programs/[^/]+/Evidence/claims.tsv", p)]
    if not sources:
        raise ValueError("no base claims")
    prior = [line.split("\t") for path in sources for line in show(path).splitlines()[1:]]
    prior = [c for c in prior if len(c) in (8, CLAIMS_COLS)]
    protect_unconditional({c[0]: c[4] for c in prior}, claims)
    st = {c[0]: c[5] for c in prior}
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


def ruling_guard(root, claims):
    """reviewer-2 LOW (process guard, 2026-12-17): a ruling binds the hash it was given for, so against
    the land base: (1) a changed hash of a ruled (claim, id) needs a NEW ruling id in its ruling field
    (registered at the base in tools/rulings.tsv, its scope naming the claim; an unregistered new id is BAD),
    or a 5th field `<base hash>@<evidence>`: `@CertiFFI.Programs.<P>.Facts` (a rename to generated facts
    names; C-claim checks the unfolded hash) or `@function` (the gate's hash function changed: the
    CertiFFI sources, lakefile and manifest equal the base's); (2) a SUSPENDED claim (boss 08:45Z)
    leaves SUSPENDED only with a new ruling id on each of its entries. No base = BAD (fail-closed)."""
    try:
        base, table, bst, reg = land_base(root, claims)
        status = {r[0]: r[5] for r in claims}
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
    the registered statement, defined in CertiFFI.Card or OSWitness; its closure outside the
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
    D3026: CONDITIONAL[claim] requires an exact Doug-accepted model prefix, unconditional
    entry and all exercises on the same inputs under those hypotheses.
    Doug D2084 (enforcing), spec v2 (reviewer-2 W1-W5, PASS with C1-C3): every row names a witness
    theorem (`-` is BAD) whose type is definitionally equal (isDefEq, its own heartbeat budget; out
    of budget is BAD) to the type generated from the claim's statement (the stub's value for OPEN):
    `∃ xs, (H₁ ∧ … ∧ Hₙ) ∧ (Ex c₁ ∧ … ∧ Ex cₘ)` (tools/semantic.lean.in #phasec_witness): the xᵢ its
    binders that are not propositions or that a later binder or the conclusion mentions, the Hⱼ its
    other proposition binders, the cᵢ the generated guarded clauses of the hypotheses and the
    conclusion that the row's unexercised column does not exempt, Ex c a clause exercised in the
    same view; a root clause may not be exempted, every exempted id must be a clause id, and
    ordinary vacuity (D2157, id@L) requires WITNESS_EXEMPT_GUARDS (InWindow).
    A ruling in WITNESS_EXEMPT_IDS binds the exact clause hash and expiry.
    D2493 permits id@selected:L only for the two specified own-write children,
    with no competing exemption. The generated proof preserves the full result
    and denies the child guard on the selected view. The witness must additionally
    exercise all four parents together on that view, including an EL0 cycle.
    The witness's axioms are propext, Classical.choice, Quot.sound
    only. The INFO label lists the
    exercised count, the unexercised ids and the opaque (∨/↔) positions."""
    bad = sem_bad(root, mods, "C-claim")
    try:
        deployment(root)["bindings"](root)
        for claim, *_, note in read_tsv(os.path.join(owner_view(root), "tools", "ladder.tsv"), 7):
            bad.append(f"INFO {claim} D2522" + note.split("D2522")[-1])
    except (OSError, ValueError) as e:
        bad.append(str(e))
    try:
        rows = read_tsv(os.path.join(owner_view(root), "tools", "claims.tsv"), CLAIMS_COLS)
        pids = {r[0] for r in premise_table(root)} | set(program_premises(root))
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
    bad += ruling_guard(root, rows)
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
    for thm, _, _, pl, _, st, _, _, _ in rows:
        if st == "OPEN":
            bad += [f"{thm}: OPEN row names premise {p}, which has no tools/premises.tsv row"
                    for p in pl.split(",") if p != "-" and p not in named]
    return bad + [f"INFO OPEN claim {r[0]}" for r in sorted(rows) if r[5] == "OPEN"] + \
        [f"INFO WARN SUSPENDED claim {r[0]}: NOT CITABLE until Doug re-rules its by-ruling exemptions (boss 08:45Z)"
         for r in sorted(rows) if r[5] == "SUSPENDED"]


def c_fixture(root, mods):
    """C-fixture (K5, Doug D2466; D2464 ladder T2, catalog class 23, the FE.square fixture pool): no constant
    defined in a witness/fixture/test/plant module (a module path segment containing Witness or Fixture, or
    equal to Test(s), Plant(s) or A2W; the IsaWitness and OSWitness roots excepted) lies in the STATEMENT
    closure of a registered claim: from the claim theorem's type through every constant's type and every
    non-theorem's value (tools/semantic.lean.in phasecStatementFixtures, in the C-claim run)."""
    return sem_bad(root, mods, "C-fixture")


def g_exec(root, mods):
    """G-exec (carried): every axiom in the closure of the CertiFFI constants is one of propext,
    Classical.choice, Quot.sound (sorryAx included in the refusal)."""
    return sem_bad(root, mods, "G-exec")



# ---------------------------------------------------------------- C-card (PHASE-C-ARCH §3; replaces C-card0)

ISA_ROOTS = ("IsaWitness", "ArmFull", "ArmCert", "Sail")
# levels of card-statement bodies in the card vocabulary (burn-3 C-card condition 4). Changing it is a
# change of this locked file (a relock); a deeper name a card needs is exported by ProgramCardV1.
CARD_VOCAB_DEPTH = 1
CARD_LANE = ["CertiFFI", "Card"]


def c_card(root, mods):
    """C-card (PHASE-C-ARCH §3, burn-3 A1; sve-c design, sve-v GO). Each program's claim reaches
    IsaWitness only through the card interface.
    G1 (graph pre-filter): an IsaWitness-package import (IsaWitness, ArmFull, ArmCert, Sail) only in
       a CertiFFI.Card module, and only of a module of the hash-locked tools/card-interface.tsv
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
        card = set(cardm) | set(defm) | card_routes(root)
        selections = card_selections(root)
        cardc = [(c, m) for c, m, _ in selections]
        card.update(s for _, _, s in selections if s.startswith("IsaWitness."))
        data = read_card_data(root)
        if {n for n, _ in cardc} & {n for n, _ in data}:
            raise ValueError("raw data row also appears as a citable constant")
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
                if m.parts[:len(CARD_LANE)] != CARD_LANE:
                    v.append(f"{m.rel}:{ln}: import {imp}: only CertiFFI.Card modules may import IsaWitness")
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

# ---------------------------------------------------------------- C-below (D4610, rule 11)

BELOW = os.path.join("tools", "layer-leaks.tsv")
BELOW_STAY = os.path.join("tools", "layer-stay.tsv")
BELOW_READ = os.path.join("tools", "layer-read.tsv")
BELOW_DEFS = os.path.join("tools", "layer-stay-defs.tsv")
BELOW_DEFS_RUN = os.path.join(".lake", "probe", "layer-stay-defs.tsv")
BELOW_RUN = os.path.join(".lake", "probe", "layer-leaks.tsv")   # written by the semantic run
BELOW_SHOW = 40
BELOW_HOME = {"arm": "Arm alone: prove it in IsaWitness", "os": "Linux alone: prove it in OSWitness"}


def below_stay(root):
    """What stays in CertiFFI, from tools/layer-stay.tsv (kind, name, reason): modules, whose definitions stay; single
    constants that stay; constants of these modules that will move after all."""
    rows = read_tsv(os.path.join(root, BELOW_STAY), 3)
    for kind, name, why in rows:
        if kind not in ("module", "constant", "moves") or not re.fullmatch(r"CertiFFI(\.[A-Za-z_][\w']*){2,}", name) or not why.strip():
            raise ValueError(f"{BELOW_STAY}: bad row {name}")
    if len({r[1] for r in rows}) != len(rows):
        raise ValueError(f"{BELOW_STAY}: a name stands twice")
    return [[n for k, n, _ in rows if k == kind] for kind in ("module", "constant", "moves")]


def below_rows(text, where):
    rows = [tuple(l.split("\t")) for l in text.splitlines() if l]
    if not rows or rows[0] != ("constant", "layer", "digest") or any(len(r) != 3 or r[1] not in BELOW_HOME for r in rows[1:]):
        raise ValueError(f"{where}: bad table")
    out = rows[1:]
    if len(set(out)) != len(out) or out != sorted(out):
        raise ValueError(f"{where}: not sorted, or a row stands twice")
    return set(out)


def below_allowed(run, base, stays_changed, pin_moved):
    """The rows of `run` that the list may hold: those of the land base; with a new pin of IsaWitness or OSWitness (`pin_moved`: which)
    also a new digest for a name that is listed there (a definition that moves can change the text of a statement which names
    it); with a change of tools/layer-stay.tsv every row, because old statements can become cases."""
    names = {n for n, _, _ in base}
    return {r for r in run if r in base or stays_changed or pin_moved and r[0] in names}


def below_read(root):
    """tools/layer-read.tsv: who read rows that came into the list: digest of the rows, their number, reader."""
    rows = read_tsv(os.path.join(root, BELOW_READ), 3)
    for digest, number, reader in rows:
        if not re.fullmatch(r"[0-9a-f]{64}", digest) or not re.fullmatch(r"[1-9]\d*", number) or not re.search(r"\w", reader):
            raise ValueError(f"{BELOW_READ}: bad row {digest[:16]}")
    return {(d, int(n)) for d, n, _ in rows}


def below_verdict(run, listed, base, stays_changed=False, pin_moved=(), read=frozenset()):
    """`run`: what belongs below now. `listed`: the old cases that are allowed. `base`: the list at the land base (None: there
    was none). A new or changed statement is red; so is a row that is no longer true, and a list that grew, but for what
    below_allowed takes. A really new or changed statement cannot be told from such rows here, so they are red, too, until a
    reader has signed exactly these rows (`read`, from tools/layer-read.tsv). A row is a name, a layer and a digest of the statement; two instances that Lean
    named alike may share a name."""
    old = {n for n, _, _ in listed}
    v = [(f"{n}: listed as an old case, but its statement changed; it is about " if n in old else f"{n}: a new statement about ")
         + BELOW_HOME[layer] for n, layer, _ in sorted(run - listed)]
    v += [f"{BELOW}: {n} is no such case any more; drop its row (gates.py --write-below)"
          for n in sorted({n for n, _, _ in listed - run} - {n for n, _, _ in run - listed})]
    if base is not None:
        allowed = below_allowed(listed, base, stays_changed, pin_moved)
        v += [f"{BELOW}: the row of {n} is not at the land base; the list may only get shorter" for n, _, _ in sorted(listed - allowed)]
        if allowed - base:
            why = BELOW_STAY if stays_changed else "the pin of " + " and ".join(pin_moved)
            came = "".join("\t".join(r) + "\n" for r in sorted(allowed - base))
            sign = hashlib.sha256(came.encode()).hexdigest(), len(allowed - base)
            told = f"{sign[1]} rows are new or have a new digest; possible, because this land changes {why}"
            v.insert(0, f"INFO read and signed: {told}" if sign in read else
                     f"TO REVIEW: {told}. Somebody who did not write them reads them (git diff {BELOW}) and signs in {BELOW_READ}: "
                     f"{sign[0]}, {sign[1]}, name")
    return v[:BELOW_SHOW] + ([f"... {len(v) - BELOW_SHOW} more"] if len(v) > BELOW_SHOW else [])


def below_defs(text, where):
    rows = [tuple(l.split("\t")) for l in text.splitlines() if l]
    if not rows or rows[0] != ("constant", "layer") or any(len(r) != 2 or r[1] not in BELOW_HOME for r in rows[1:]):
        raise ValueError(f"{where}: bad table")
    return set(rows[1:])


def below_defs_verdict(run, listed, base):
    """Definitions in the folders that stay which speak about one layer alone. The gate cannot say whether such a definition
    is a part of loops, calls or whole runs, and every fact about it passes. So the table names them all, and a land that
    brings new ones prints them for the reader (`base` None: there was no table)."""
    v = [f"{BELOW_DEFS}: {n} is missing or wrong (gates.py --write-below)" for n, _ in sorted(run ^ listed)][:BELOW_SHOW]
    new = sorted(listed - base) if base is not None else []
    if new:
        v.append(f"INFO TO READ: {len(new)} new definitions in folders that stay, about one layer alone. Does each belong to loops, "
                 "calls or whole runs? If not, it belongs below, with the facts about it")
        v += [f"INFO   {n} ({'Arm' if layer == 'arm' else 'Linux'} alone)" for n, layer in new]
    return v


def below_at_base(root):
    """The list at the land base, whether this land changes what stays, which of the pins of IsaWitness and OSWitness it moves,
    and the definitions of BELOW_DEFS there; None when the base has no such file (the land that brings the check)."""
    base = default_base(root)
    has = subprocess.run(["git", "-C", root, "ls-tree", "--name-only", base, "--", BELOW], capture_output=True, text=True)
    if has.returncode != 0:
        raise ValueError(f"cannot read the land base {base}: {has.stderr.strip()[:160]}")
    if not has.stdout.strip():
        return None, False, (), None
    show = lambda rel: subprocess.check_output(["git", "-C", root, "show", f"{base}:{rel}"], text=True)

    def here(rel):
        with open(os.path.join(root, rel), encoding="utf-8") as f:
            return f.read()
    pin = lambda text, name: [p["rev"] for p in json.loads(text)["packages"] if p["name"] == name]
    old, new = show("lake-manifest.json"), here("lake-manifest.json")
    return (below_rows(show(BELOW), f"{base}:{BELOW}"), show(BELOW_STAY) != here(BELOW_STAY),
            tuple(name for name in REPIN_PKGS if pin(old, name) != pin(new, name)),
            below_defs(show(BELOW_DEFS), f"{base}:{BELOW_DEFS}"))


def c_below(root, mods):
    """C-below: a new or changed statement of CertiFFI (without Programs and Card.Tests) about Arm alone or Linux alone is red
    (rule 11). The cases of the day the check came are in tools/layer-leaks.tsv, which may only get shorter. Without a git
    tree of its own the comparison with the land base is an INFO line. Rows can come into the list in two ways only (below_allowed), and each needs
    a reader's signature. RULES that no program checks: tools/layer-stay.tsv changes only with the owner's yes, each time; a case
    that a move creates is named to the owner, one by one. IT DOES NOT SEE:
      - a statement that names something that stays without need, as a premise or as a second half with "and"
      - a new definition about one layer alone in a folder that stays, and every fact about it; such definitions are in
        tools/layer-stay-defs.tsv, and new ones are printed for the reader
      - a statement about Arm alone but for a bundle of premises that has a Linux part, such as L1CycleStartPremises357S
      - facts under CertiFFI.Programs and CertiFFI.Card.Tests, private ones, and ones without a place in the source
      - a fact that IsaWitness or OSWitness has already under another name, if it falls under one of the other points; a plain
        copy counts as a new fact
      - a fact about neither, such as one on bit vectors alone
      - a change inside a CertiFFI definition that a listed statement names; the definition's own row shows it
      - in a listed statement, a constant replaced by one of the same name in another folder: the digest leaves the
        folders out, so that it stays the same when a named fact moves.
        On 27 December 2026 one pair was so alike that they could be mistaken: ModelCallsNoSee in two folders
    So green does not mean that nothing is in the wrong library."""
    v = sem_bad(root, mods, "C-below")
    lines, err = semantic(root, mods)
    try:
        with open(os.path.join(root, BELOW), encoding="utf-8") as f:
            listed = below_rows(f.read(), BELOW)
        below_stay(root)
        read = below_read(root)
        top = subprocess.run(["git", "-C", root, "rev-parse", "--show-toplevel"], capture_output=True, text=True)
        own = top.returncode == 0 and os.path.realpath(top.stdout.strip()) == os.path.realpath(root)
        if not own and ARGS.base:
            return v + [f"--base {ARGS.base} given but {root} is not a git top level"]
        base, *changes, base_defs = below_at_base(root) if own else (None, False, (), None)
        with open(os.path.join(root, BELOW_DEFS), encoding="utf-8") as f:
            defs = below_defs(f.read(), BELOW_DEFS)
        if base is None:
            v.append("INFO not compared with a list at the land base: " + ("the base has none" if own else "no git tree of its own"))
        if err is not None:         # sem_bad said why; the list itself is still compared with the base
            return v + below_verdict(listed, listed, base, *changes, read) + below_defs_verdict(defs, defs, base_defs)
        with open(os.path.join(root, BELOW_RUN), encoding="utf-8") as f:
            run = below_rows(f.read(), BELOW_RUN)
        with open(os.path.join(root, BELOW_DEFS_RUN), encoding="utf-8") as f:
            run_defs = below_defs(f.read(), BELOW_DEFS_RUN)
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as e:
        return v + [f"cannot compare: {e}"]
    count = collections.Counter(layer for _, layer, _ in listed)
    v.append(f"INFO old cases still to move: {count['arm']} about Arm alone, {count['os']} about Linux alone")
    return v + below_verdict(run, listed, base, *changes, read) + below_defs_verdict(run_defs, defs, base_defs)


def write_below(root, mods):
    """--write-below: drop the rows of tools/layer-leaks.tsv that are no longer true. It adds only what below_allowed takes,
    and says how many."""
    _, err = semantic(root, mods)
    if err is not None:
        sys.exit(f"--write-below: semantic run failed: {err}")
    with open(os.path.join(root, BELOW_RUN), encoding="utf-8") as f:
        run = below_rows(f.read(), BELOW_RUN)
    path = os.path.join(root, BELOW)
    with open(path, encoding="utf-8") as f:
        listed = below_rows(f.read(), BELOW)
    shutil.copyfile(os.path.join(root, BELOW_DEFS_RUN), os.path.join(root, BELOW_DEFS))
    base, *changes, _ = below_at_base(root)
    keep = listed & run if base is None else below_allowed(run, base, *changes)
    with open(path, "w", encoding="utf-8") as f:
        f.write("constant\tlayer\tdigest\n" + "".join("\t".join(r) + "\n" for r in sorted(keep)))
    print(f"{BELOW}: {len(listed - keep)} rows dropped, {len(keep - listed)} came in, {len(keep)} left; relock tools/lock.tsv")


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
    """C-time, report only (Doug D2588, constitution review): module and build times are printed, never gated.
    Parsed from the HOOK's build log (--build-log, --build-wall, given by tools/reference-transaction.sh): the
    number of modules built, the build wall time, and the modules that took over 60 s (the former H7 per-module
    limit; the former 240 s / 600 s incremental limits and the D2452 solo re-time are gone). Every line it returns
    is an INFO line, so C-time never fails a land."""
    if not ARGS.build_log or ARGS.build_wall is None:
        return [PART + "it only reports the build times of our own land, and there are none here. It judges nothing, so nothing is missing for you"]
    n, slow, unparsed = 0, [], []
    with open(ARGS.build_log, encoding="utf-8", errors="replace") as f:
        for line in f:
            m = BUILT_RE.match(line.rstrip("\n"))
            if not m:
                continue
            n += 1
            d = parse_duration(m[2])
            if d is None:
                unparsed.append(m[1])
            elif d > 60.0:
                slow.append((m[1], d))
    slow.sort(key=lambda x: -x[1])
    out = [f"INFO {n} modules built, {ARGS.build_wall:.1f} s wall (report only, Doug D2588)"]
    if slow:
        out.append(f"INFO {len(slow)} module(s) over 60 s: " + ", ".join(f"{m} {d:.1f} s" for m, d in slow[:10]))
    if unparsed:
        out.append(f"INFO {len(unparsed)} `Built` line(s) with an unparsed time, e.g. {unparsed[0]}")
    return out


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
    base = default_base(root)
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

def ledger_findings(have, clauses):
    seen = set()
    v = []
    for c in clauses:
        if c in seen:
            v.append(f"duplicate ledger row {c}")
        seen.add(c)
        if c not in have:
            v.append(f"ledger row {c} names no public Deploy constant")
    return v + [f"{c}: no ledger row" for c in sorted(have - seen)]


def g_ledger(root, mods):
    """Match every public deployment declaration to its authenticated owner's ledger."""
    from pathlib import Path
    try:
        folder = Path(owner_view(root)) / "tools/ledgers"
        clauses = [row[0] for path in sorted(folder.glob("*.tsv")) for row in read_tsv(path, 6)]
    except Exception as e:
        return [f"cannot read owner ledgers: {e}"]
    lines, err = semantic(root, mods)
    if err:
        return [err]
    have = {l[len("LEDGER "):].strip() for l in lines if l.startswith("LEDGER ")}
    return ledger_findings(have, clauses)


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
    cannot change a check and relock it. Owner ledger drafts are pinned through the owner index."""
    from pathlib import Path
    try:
        rows = regen_helpers()["lock_rows"](Path(root).resolve())
    except (OSError, ValueError, KeyError) as e:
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
    base = default_base(root)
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


def regen_helpers():
    # Use this gate's own implementation even when auditing a different root.
    import runpy
    return runpy.run_path(os.path.join(os.path.dirname(os.path.realpath(__file__)), "regen.py"))


def lock_closure(root):
    """Lock all tool scripts and owner checks/inputs, including the registry and recipes.
    This includes computed imports and scripts invoked indirectly by other scripts."""
    from pathlib import Path
    root = Path(root).resolve()
    try:
        api = regen_helpers()
        generated, required = api["inventory"](root)
        files = {n for kind, n, _ in api["lock_rows"](root) if kind == "file"}
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as e:
        return {}, [f"G-lock closure: {e}"]
    required.update(LOCKED_TOOLS)
    problems = [f"{n}: generated output locked as source" for n in sorted(files & generated)]
    problems.extend(f"{n}: missing lock root" for n in sorted(required) if not (root / n).is_file())
    return {n: "tool or owner inventory" for n in required}, problems


LOCKED_TOOLS = ("tools/layer-leaks.tsv", "tools/layer-stay.tsv", "tools/layer-read.tsv", "tools/layer-stay-defs.tsv", "tools/regen.tsv", "tools/regen.py", "tools/lockmerge.py", "tools/gates.py", "tools/semantic.lean.in", "tools/owner-index.tsv",
                "tools/owner_records.py", "tools/card-interface.tsv", "tools/card-vocab.tsv", "tools/card-vocab-names.tsv", "tools/oswitness-interface.tsv", "tools/oswitness-constants.tsv", "tools/card-constants.tsv", "tools/card-data.tsv", "tools/reference-transaction.sh",
                "tools/relock.py",
                # D4416: the files that state what a certificate of the certify tool claims. A change needs a new lock row,
                # so it shows in lock.tsv. LIMIT: they use definitions from other files, and not all of those are locked.
                *(f"CertiFFI/Card/Entry/CallSafety/{n}.lean" for n in ("Works", "Claim", "StructClaim", "ArrayCalls", "WorksEnd")))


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


EVIDENCE_INPUTS = ("CertiFFI/Programs/", "tools/owner", "tools/images.tsv", "tools/facts/", "tools/evidence/", "tools/premises.tsv", "tools/gates.py", "tools/deploy", "tools/program", "tools/claim-deploy.tsv", "tools/release.tsv", "lake-manifest.json")


def evidence_diff(root):
    """Paths the land changes against its base (--base, else refs/heads/master), from git: tracked changes
    in the tree plus untracked files under tools/. None if git cannot tell, or if root is not its own git top level
    (then the caller runs in full)."""
    import subprocess
    base = default_base(root)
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
    the deployment result table; the rows of tools/evidence/check/required.txt (lock-pinned) each have a
    check. Diff-triggered, not cached: the FULL run happens iff the land's own git diff against its base
    touches an input (EVIDENCE_INPUTS) or git cannot tell; otherwise the cheap part runs: the required set,
    and every image of tools/images.tsv re-hashed against its sha (fails closed). The land path never reads
    a cache: run.py gets --no-cache and no $PHASEC_EVIDENCE_CACHE (reviewer-2 MED-2, condition A).
    Enforcing (D527)."""
    import subprocess
    import runpy
    api = runpy.run_path(os.path.join(os.path.dirname(os.path.realpath(__file__)), "owner_records.py"))
    projection = api["replay"](root, api["view"](root))
    run = os.path.join(projection, "tools", "evidence", "check", "run.py")
    if not os.path.isfile(run):
        return ["tools/evidence/check/run.py missing"]
    ch = evidence_diff(root)
    hit = None if ch is None else [p for p in ch if p.startswith(EVIDENCE_INPUTS)]
    mode = ["--no-cache"] if hit is None or hit else ["--cheap"]
    why = ("no git diff of its own (not a git top level, or git failed)" if hit is None else
           f"{len(hit)} input path(s) changed, e.g. {hit[0]}" if hit else "no input path changed")
    try:
        env = {k: v for k, v in os.environ.items() if k != "PHASEC_EVIDENCE_CACHE"}   # the land path: never a cache
        r = subprocess.run([sys.executable, "-I", run, projection, *mode], cwd=projection, capture_output=True, text=True,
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



def deployment(root):
    import runpy
    return runpy.run_path(os.path.join(root, "tools", "deploy_library.py"))


def premise_table(root):
    lib, _, _ = deployment(root)["verify"](root)
    host = read_tsv(lib / "hosts/gb10/premises.tsv", 8)
    local = read_tsv(os.path.join(owner_view(root), "tools", "premises.tsv"), 8)
    if len({r[0] for r in host+local}) != len(host+local):
        raise ValueError("duplicate host or consumer premise")
    return host + local


def other_kernel(pinned):
    """Is the kernel text (vDSO) that this Linux maps into every program surely another one than the pinned? If it can't be read: no."""
    import hashlib
    try:
        with open("/proc/self/maps", encoding="utf-8") as f:
            span, = [l.split()[0] for l in f if l.rstrip().endswith("[vdso]")]
        lo, hi = (int(x, 16) for x in span.split("-"))
        with open("/proc/self/mem", "rb", buffering=0) as f:
            f.seek(lo)
            text = f.read(hi - lo)
    except (OSError, ValueError):
        return False
    return len(text) == hi - lo > 0 and hashlib.sha256(text).hexdigest() != pinned


def only_the_kernel_differs(lines, pinned, elsewhere, other=other_kernel):
    """Did OSWitness' registry find nothing but this: its check VDSO could not start, because the running kernel is not the
    pinned one? Both must say so: its message and our own look at the kernel. And only elsewhere, on a computer that is certainly
    no GB10 (machine_facts.py): on ours another kernel is a failure, and so it is in doubt."""
    if not elsewhere:
        return False
    first = [i for i, l in enumerate(lines) if l.startswith("BAD ")]
    if len(first) != 1 or not re.match(r"BAD VDSO: \S+/deploy/checks/VDSO/plants\.py rc 1, 0 plants: ", lines[first[0]]):
        return False
    text = [l for l in lines[first[0]:] if l.strip()]
    return len(text) > 2 and text[-1].startswith("C-constraint: BAD ") and \
        text[-2] in ("ValueError: kernel text drift", "ValueError: unexpected kernel text span") and other(pinned)


def c_constraint(root, mods):
    """Validate pinned OSWitness deployment data and exercise both sets of plants."""
    import runpy
    api = deployment(root)
    api["bindings"](root)
    lib, _, _ = api["verify"](root)
    facts = runpy.run_path(os.path.join(root, "tools", "machine_facts.py"))
    v = []
    for path, opts in [(lib / "tools/registry.py", ["--program-root", str(owner_view(root))]),
                       (os.path.join(owner_view(root), "tools", "deploy-gate-plants.py"), [])]:
        r = subprocess.run([sys.executable, "-I", str(path), *opts], cwd=root,
                           capture_output=True, text=True, timeout=150)
        lines = r.stdout.splitlines()
        if not opts:
            pass
        elif r.returncode == 1 and not r.stderr.strip() and \
                only_the_kernel_differs(lines, facts["KERNEL_TEXT_SHA"], facts["other_computer"]()):
            v += [l for l in lines if l.startswith("INFO ") and not l.startswith("INFO VDSO: ")]
            v.append(NOT_RUN + f"one part of this check {ELSEWHERE} (VDSO, the code that the kernel gives to "
                     "every program). It can't run elsewhere; nothing is wrong with your build. It isn't "
                     "called OK, because on our computer it must run before anything is published. The other parts ran")
            continue
        v += [l[4:] for l in lines if l.startswith("BAD ")] + [l for l in lines if l.startswith("INFO ")]
        if r.returncode:
            v.append(f"{path} exit {r.returncode}: {(r.stdout + r.stderr)[-400:]}")
        if not opts:
            plants = [l.split() for l in lines if l.startswith("PLANT ")]
            if len(plants) < 49 or any(len(g) < 6 or g[2] != g[5] or (g[3]=="0") != (g[5]=="PASS") for g in plants):
                v.append("deploy-gate plants missing or unexpected verdict")
            v.append(f"INFO {len(plants)} deploy-gate plants")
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
CARDGEN_MARKER_RE = re.compile(
    r"^.*Generated by [^\n]*(?:tools/cardgen/|CertiFFI/Programs/\w+/Checks/gen_)", re.M)


def c_regen(root, mods):
    """Compare installed outputs against pinned digests and a complete fresh local regeneration."""
    from pathlib import Path
    root = Path(root).resolve()
    try:
        api = regen_helpers()
        drivers = api["registry"](root)
        written = {name for outputs in drivers.values() for name in outputs}
        api["untracked"](root, written)
        args = api["input_args"](Path(os.environ.get("CF_REGEN_INPUTS", "inputs.local")))
        api["reproduce"](root, drivers, args, False)
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as e:
        return [f"{REGEN_TSV}: {e}"]
    v = []
    for m in mods:
        head = "\n".join(m.raw.splitlines()[:12])
        marked = (FACTS_DATA_MARKER in m.raw or "GENERATED by tools/evidence/cc-image/" in m.raw
                  or SEAL_DATA_MARKER in m.raw or P2FACTS_MARKER in head
                  or "Generated by program-facts (tools/card-gen/programfacts.py)" in m.raw
                  or "Generated by program-facts rows (tools/card-gen/programfacts.py)" in m.raw
                  or CARDGEN_MARKER_RE.search(head))
        if marked and m.rel not in written:
            v.append(f"{m.rel}: carries a generator marker but no generator in {REGEN_TSV} writes it")
    return v


# ---------------------------------------------------------------- C-const (D2177; Doug yes, D527; sve-v-6050)

# pipeline schema v0 (06:22Z): CertiFFI/Programs/<P>/Facts.lean, header + `image sha256: <64hex>`
FACTS_HDR = "Generated by program-facts (tools/card-gen/programfacts.py) -- do not edit"
FACTS_IMG_RE = re.compile(r"^\s*image sha256: ([0-9a-f]{64})\s*$", re.M)
FACTS_DEF_RE = re.compile(r"def ([A-Za-z_][\w'.]*) : (Nat|String|List Nat) := (0x[0-9a-fA-F_]+|[0-9][0-9_]*|"
                          r"\"[^\"\\]*\"|\[[0-9a-fA-Fx_, ]*\])$")
FACTS_REF_RE = re.compile(r"@facts:([A-Z][A-Za-z0-9]*\.[A-Za-z][A-Za-z0-9_.]*[A-Za-z0-9_])")
# programfacts segment data modules (program facts data *): generated data, exempt, tied to a pinned image
FACTS_DATA_MARKER = "Generated by tools/card-gen/programfacts.py from the ELF with sha256"
SEAL_DATA_MARKER = "Generated by tools/card-gen/sealdata.py from the ELF with sha256"
FACTS_DATA_SHA_RE = re.compile("(?:" + re.escape(FACTS_DATA_MARKER) + "|" +
                               re.escape(SEAL_DATA_MARKER) + ")" + r"\s*`([0-9a-f]{64})`")
# Generated image data (not facts): exempt from the scan, but tied to a pinned image like facts.
P2FACTS_MARKER = "-- Generated by p2facts (tools/card-gen/p2facts.py) -- do not edit"   # P2 allocator data (D2177)
P2FACTS_SHA_RE = re.compile(r"^-- image sha256: ([0-9a-f]{64})$", re.M)
CONST_MIN = 0x1000          # smaller values are not image constants for this check (page size floor)
# A dot beside a number hides it only in a decimal fraction: 0x4000.toNat, 4096.succ and [0x4000..] are numbers.
NUM_RE = re.compile(r"(?<![\w'])(?<!\d\.)(0[xX][0-9a-fA-F_]+|0[bB][01_]+|0[oO][0-7_]+|[0-9][0-9_]*)(?:#\d+)?(?![\w'])(?!\.\d)")
# reviewer-2 (06:35Z): in row text, a bare hex run (5-16 digits, with both a digit and a letter, so
# decimals and English words are not hex) is an address too.
BARE_HEX_RE = re.compile(r"(?<![\w.'/-])(?!D\d+[a-z]?(?![\w.']))(?!0[bBxX])(?=[0-9a-fA-F]*[0-9])(?=[0-9a-fA-F]*[a-fA-F])"
                         r"([0-9a-fA-F]{5,6})(?![\w.'/-])")
FACTS_ABI_NAMES = {"filterArch", "filterDefault"}   # burn-3 LOW-1: the only facts that may be kind ABI
FACTS_NONTABLES = {"witness-states.tsv"}   # tools/facts/ files that are not program-facts tables (by name)
SPAN_FLOOR = 0x1000   # the span rule starts past the ELF header page: flags/counts below it are not addresses
ELF_MAPPING_SYM = re.compile(r"^\$[a-z](\..*)?$")


def image_literals(line):
    """Exclude only a standalone Lean elaboration budget, bounded by the fleet cap."""
    opt = re.fullmatch(r"[ \t]*set_option[ \t]+maxHeartbeats[ \t]+([1-9][0-9]{0,6})(?:[ \t]+in)?[ \t]*", line)
    if opt and int(opt[1]) <= 4_000_000:
        return ()
    return NUM_RE.finditer(line)


def num_value(lit):
    t = lit.replace("_", "").lower()
    return int(t[2:], {"0x": 16, "0b": 2, "0o": 8}[t[:2]]) if t[:2] in ("0x", "0b", "0o") else int(t, 10)


def outside_lean(root):
    """The .lean files outside CertiFFI/ (handbook examples, tools, vendored sources), as modules: the tracked ones,
    and those that git neither tracks nor ignores, with tracked = False."""
    out = []
    for kind in (["--cached"], ["--others", "--exclude-standard"]):
        r = subprocess.run(["git", "-C", root, "ls-files", "-z", *kind, "--", "*.lean"], capture_output=True)
        if r.returncode:
            raise OSError(f"git ls-files failed: {r.stderr.decode('utf-8', 'replace').strip()[:200]}")
        for f in sorted(x for x in r.stdout.decode().split("\0") if x and not x.startswith((LIB + "/", ".lake/"))):
            with open(os.path.join(root, f), encoding="utf-8") as h:
                out.append(Module(f, h.read()))
            out[-1].tracked = kind == ["--cached"]
    return out


# (file, value) -> why this number is no address. One number of one file; never a folder, never an example program.
OUTSIDE_NUMBERS = {
    ("inputs/vendored/base-src/src/Secp256k1/CanonicalBits.lean", 1 << 22): "the bound of the highest limb of a field element",
}


def outside_constants(mods, V):
    """Image constants in the code of these files. An example program that needs addresses of its own is linked where
    no pinned image has a constant (such as 0x10000000). A row of OUTSIDE_NUMBERS without a use is a finding, too."""
    v, used = [], set()
    for m in mods:
        for ln, line in enumerate(m.src.splitlines(), 1):
            for mm in image_literals(line):
                key = (m.rel, num_value(mm[1]))
                if key[1] not in V:
                    continue
                if key in OUTSIDE_NUMBERS:
                    used.add(key); continue
                v.append(f"{m.rel}:{ln}: {mm[0]} is an image constant (= {V[key[1]]}); a Lean file outside {LIB}/ "
                         f"must not contain one. Link an example program at an address of its own"
                         + ("" if m.tracked else " (git does not track this file; remove or ignore it if it is not part of the land)"))
    return v + [f"{f}: {n} has a row in OUTSIDE_NUMBERS, but is no image constant in this file; drop the row"
                for f, n in sorted(set(OUTSIDE_NUMBERS) - used)]


def read_images(root):
    """tools/images.tsv: elf_sha256, path (header line first). Every program of tools/programs.tsv
    needs a row whose file exists and hashes to that sha."""
    rows = {}
    with open(os.path.join(owner_view(root), "tools", "images.tsv"), encoding="utf-8") as f:
        lines = [l.rstrip("\n") for l in f if l.strip()]
    for l in lines[1:]:
        c = l.split("\t")
        if len(c) != 2 or not re.fullmatch(r"[0-9a-f]{64}", c[0]):
            raise ValueError(f"images.tsv: bad row {l!r}")
        p = c[1]
        if p.startswith("@inputs/"):
            p = os.path.join(os.environ.get("CF_INPUTS_DIR", os.path.expanduser("~/.cache/certiffi-inputs")), p[len("@inputs/"):])
        elif not os.path.isabs(p) and not p.startswith("~"):
            p = os.path.join(root, p)
        else:
            p = os.path.expanduser(p)
        rows[c[0]] = p
    return rows


def elf_constants(path):
    """value -> description for ELF symbol values (mapping symbols $x/$d dropped), section and
    PT_LOAD/RELRO/TLS bounds, all >= CONST_MIN."""
    import subprocess
    V = {}
    def add(v, what):
        if v >= CONST_MIN:
            V.setdefault(v, what)
    readelf = program("readelf") or "readelf"
    out = subprocess.run([readelf, "-sW", path], capture_output=True, text=True, check=True).stdout
    for l in out.splitlines():
        c = l.split()
        if len(c) >= 8 and c[0].endswith(":") and re.fullmatch(r"[0-9a-f]+", c[1]) \
                and not ELF_MAPPING_SYM.match(c[7]):
            add(int(c[1], 16), "symbol " + c[7])
    out = subprocess.run([readelf, "-lW", path], capture_output=True, text=True, check=True).stdout
    for l in out.splitlines():
        c = l.split()
        if c and c[0] in ("LOAD", "GNU_RELRO", "TLS", "DYNAMIC") and len(c) >= 6:
            va, filesz, memsz = int(c[2], 16), int(c[4], 16), int(c[5], 16)
            add(va, f"{c[0]} start"); add(va + memsz, f"{c[0]} end"); add(memsz, f"{c[0]} memsz")
            add(filesz, f"{c[0]} filesz"); add(va + filesz, f"{c[0]} file end")
    out = subprocess.run([readelf, "-SW", path], capture_output=True, text=True, check=True).stdout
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
    out = subprocess.run([program("readelf") or "readelf", "-lW", path], capture_output=True, text=True, check=True).stdout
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


def verified_generated_sources(root, mods):
    """D2562 only exempts exact, untracked Lean sources after a full offline replay."""
    from pathlib import Path
    root = Path(root).resolve()
    api = regen_helpers()
    api["verify_inputs"](root)
    drivers = api["registry"](root)
    outputs = {name: digest for rows in drivers.values() for name, digest in rows.items()}
    if not (root / ".git").exists():
        raise ValueError("generated exemption requires a Git worktree")
    api["untracked"](root, set(outputs))
    args = api["input_args"](Path(os.environ.get("CF_REGEN_INPUTS", "inputs.local")))
    api["reproduce"](root, drivers, args, False)
    verified = set()
    for m in mods:
        if m.rel not in outputs:
            continue
        if not m.rel.endswith(".lean") or m.rel in verified:
            raise ValueError(f"duplicate or invalid output {m.rel}")
        if hashlib.sha256(m.raw.encode("utf-8")).hexdigest() != outputs[m.rel]:
            raise ValueError(f"stale parsed source {m.rel}")
        verified.add(m.rel)
    if verified != {n for n in outputs if n.endswith(".lean")}:
        raise ValueError("generated source coverage mismatch")
    return verified


def c_const(root, mods):
    """D2562. Scan literals in all tracked modules, including proof and witness files, and in every other
    .lean file of the tree. It finds exact image constants (symbols, sections, segments and program facts) in any
    spelling of one number; it does not find other addresses inside an image, sums, or numbers in
    comments. In files that are not Lean (.md, .c, .txt, ...) no check finds a decimal address; A6-PINMAP reads hexadecimal only.
    Generated data must still match its image and facts table. Only an exact replay
    plus Git and digest checks can authorize a generated source file.
    """
    try:
        verified = verified_generated_sources(root, mods)
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as e:
        return [f"C-const replay failed: {e}"]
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
            v.append(f"tools/images.tsv: {p}: {e.strerror} (run: python3 tools/fetch-inputs.py)"); continue
        if got != sha:
            v.append(f"tools/images.tsv: {p} has sha256 {got[:16]}, not the pinned {sha[:16]}"); continue
        for val, what in elf_constants(p).items():
            V.setdefault(val, f"{what} of {sha[:8]}")
        spans.append((*elf_span(p), sha[:8]))
    generated, refs = set(), {}          # refs: "<P>.<name>" -> (value, image sha)
    # facts rows of kind ABI (Linux ABI / filter policy values that the image merely carries, e.g.
    # AUDIT_ARCH_AARCH64, SECCOMP_RET_KILL_PROCESS) stay citable but are not image constants by value
    abi = set()
    fdir0 = os.path.join(owner_view(root), "tools", "facts")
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
        elif semantic_policy(root)[2] in m.raw:
            if not any(s[:16] in m.raw for s in pinned):
                v.append(f"{m.rel}: generated image data does not name an image pinned in tools/programs.tsv")
            generated.add(m.rel)
    for path in sorted(generated - verified):
        v.append(f"{path}: generated marker without verified output")
    for m in mods:
        if m.rel in verified:
            continue
        generic = framework(m.name)
        for ln, line in enumerate(m.src.splitlines(), 1):
            for mm in image_literals(line):
                val = num_value(mm[1])
                if val in V:
                    where = "Generic must take it as a parameter" if generic else "use the generated facts name"
                    v.append(f"{m.rel}:{ln}: image constant {mm[0]} (= {V[val]}) outside the generated "
                             f"program-facts module; {where}")
    try:
        v += outside_constants(outside_lean(root), V)
        v.append("INFO not shown: addresses that are no symbol, section, segment or program fact, sums, comments, "
                 "and decimal addresses in files that are not Lean")
    except (OSError, UnicodeDecodeError) as e:
        v.append(f"C-const: the Lean files outside {LIB}/ cannot be read: {e}")
    fdir = os.path.join(owner_view(root), "tools", "facts")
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
    pp = os.path.join(owner_view(root), "tools", "premises.tsv")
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
        for f in tables or [None]:
            if f is None:
                v.append("tools/render_premises.py exists but tools/facts/ has no table"); break
            try:
                r = subprocess.run([sys.executable, "-I", rp, pp, os.path.join(fdir, f)],
                                   cwd=root, capture_output=True, text=True, timeout=30)
                if r.returncode != 0:
                    tail = " | ".join(r.stderr.strip().splitlines()[-2:])
                    v.append(f"tools/render_premises.py premises.tsv facts/{f}: exit {r.returncode}: {tail}")
            except subprocess.TimeoutExpired:
                v.append(f"tools/render_premises.py premises.tsv facts/{f}: timed out (30 s)")
    return v

# ---------------------------------------------------------------- C-imgbind (D2466 K4, design runtime-arch)

IMGBIND_MARK = "historical:"
IMGBIND_SENT_RE = re.compile(r"\.\s+(?=[A-Z(])")     # runtime-arch 06:29Z: sentence ends only, not ';'
IMGBIND_SCRIPT_RE = re.compile(r"(?<![\w./-])((?:[\w.-]+/)*[\w.-]+\.(?:sh|py|gdb))\b")


def _trust_refs(root):
    """tools/evidence/check/_common.trust_refs, the one parser of a premise row's cited ids (K6 uses it too)."""
    import importlib.util
    sp = importlib.util.spec_from_file_location("phasec_evidence_common",
                                                os.path.join(owner_view(root), "tools", "evidence", "check", "_common.py"))
    mod = importlib.util.module_from_spec(sp)
    sp.loader.exec_module(mod)
    return mod.trust_refs


IMGBIND_ALLOW_GUARDS = ("noclosure", "unrun", "golden")


def _lean_comment_spans(t):
    """(start, end) of every Lean comment (`--` to the line end; `/- -/`, nested), skipping string literals."""
    out, i, n = [], 0, len(t)
    while i < n:
        c = t[i]
        if c == '"':
            i += 1
            while i < n and t[i] != '"':
                i += 2 if t[i] == "\\" else 1
            i += 1
        elif t.startswith("--", i):
            j = t.find("\n", i)
            j = n if j < 0 else j
            out.append((i, j)); i = j
        elif t.startswith("/-", i):
            d, j = 1, i + 2
            while j < n and d:
                if t.startswith("/-", j): d += 1; j += 2
                elif t.startswith("-/", j): d -= 1; j += 2
                else: j += 1
            out.append((i, j)); i = j
        else:
            i += 1
    return out


def _py_prose_spans(t):
    """Docstrings (ast) and #-comments (tokenize) of a Python file, or None when it does not parse."""
    import io, tokenize
    try:
        tree = ast.parse(t)
        toks = list(tokenize.generate_tokens(io.StringIO(t).readline))
    except (SyntaxError, ValueError, tokenize.TokenError):
        return None
    starts = [0]
    for line in t.splitlines(True):
        starts.append(starts[-1] + len(line))
    lines = t.splitlines(True)

    def off(ln, col_bytes):   # ast columns are UTF-8 byte offsets
        return starts[ln - 1] + len(lines[ln - 1].encode("utf-8")[:col_bytes].decode("utf-8", "ignore"))
    out = []
    for node in ast.walk(tree):
        if isinstance(node, (ast.Module, ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)) and node.body:
            d = node.body[0]
            if isinstance(d, ast.Expr) and isinstance(d.value, ast.Constant) and isinstance(d.value.value, str):
                out.append((off(d.lineno, d.col_offset), off(d.end_lineno, d.end_col_offset)))
    for tok in toks:
        if tok.type == tokenize.COMMENT:
            out.append((starts[tok.start[0] - 1] + tok.start[1], starts[tok.end[0] - 1] + tok.end[1]))
    return out


def _sh_comment_spans(t):
    """#-comments of a shell script: a # at a line start or after whitespace, outside quotes (approximate)."""
    out, pos = [], 0
    for line in t.splitlines(True):
        q = None
        for k, ch in enumerate(line):
            if q:
                if ch == q: q = None
            elif ch in "'\"":
                q = ch
            elif ch == "#" and (k == 0 or line[k - 1] in " \t"):
                out.append((pos + k, pos + len(line.rstrip("\n")))); break
        pos += len(line)
    return out


def _join_comment_lines(t, spans):
    """Merge comment spans on consecutive lines (only whitespace and one newline between them) into one prose
    block, so a sentence that wraps over several #/-- lines keeps its marker (runtime-arch R2 08:14Z)."""
    out = []
    for a, b in sorted(spans):     # same kind only: '#' with '#', '--' with '--' (never a docstring or /- -/)
        if out and t[a:a + 1] in ("#", "-") and t[a:a + 2] == t[out[-1][0]:out[-1][0] + 2] \
                and re.fullmatch(r"[ \t]*\n[ \t]*", t[out[-1][1]:a]):
            out[-1] = (out[-1][0], b)
        else:
            out.append((a, b))
    return out


def _stale_named_constants(root, stale, claim_imgs, images):
    """K4 addendum (reviewer-2 06:55Z, runtime-arch 07:03Z/07:30Z): value -> description of the named image
    constants a STALE image has and no claim image has. Locators: every tools/card-gen/golden/*_named.py `named`
    list and every tools/facts/*.tsv `sym S`/`size S` derivation, resolved with tools/card-gen/factsloc.py on
    each image (the programfacts machinery, no new evaluator). A value counts when it is >= CONST_MIN, differs
    from the same locator on every claim image, is no claim image's value of any locator, and is no value of a
    claim image's ELF (elf_constants: a v2 symbol that happens to equal a v1 locator value is not stale). A locator that
    refuses on the stale image contributes nothing. Returns (values, problems); problems are fail-closed."""
    import glob
    import importlib.util
    locs, probs = [], []
    for np_ in sorted(glob.glob(os.path.join(active_owner(root), "Inputs", "golden", "*_named.py"))):
        ns = {}
        try:
            exec(compile(open(np_, encoding="utf-8").read(), np_, "exec"), ns)
        except Exception as e:
            probs.append(f"C-imgbind: {os.path.relpath(np_, root)} does not load ({type(e).__name__}); "
                         f"the stale-constant scan is blind"); continue
        locs += [(n, lo) for n, lo in ns.get("named", [])]
    for fp in sorted(glob.glob(os.path.join(owner_view(root), "tools", "facts", "*.tsv"))):
        for l in open(fp, encoding="utf-8").read().splitlines()[1:]:
            c = l.split("\t")
            d = c[3].split() if len(c) > 3 else []
            if len(d) == 2 and d[0] in ("sym", "size"):
                locs.append((c[0], (d[0], d[1])))
    if not locs or not stale:
        return {}, probs
    try:
        sp = importlib.util.spec_from_file_location("phasec_factsloc", os.path.join(active_owner(root), "Checks", "card-gen", "factsloc.py"))
        fl = importlib.util.module_from_spec(sp)
        sp.loader.exec_module(fl)
        locs = fl.bind_named(locs, images)
    except Exception as e:
        return {}, probs + [f"C-imgbind: tools/card-gen/factsloc.py does not load ({type(e).__name__}); the "
                            f"stale-constant scan is blind"]
    def res(img, lo):
        try:
            x = fl.resolve(img, lo)
        except Exception:
            return None
        return x if isinstance(x, int) else None
    def img_of(sha):
        pth = images.get(sha)
        try:
            return fl.Img(os.path.expanduser(pth)) if pth else None
        except Exception:
            return None
    cimgs = []
    for sha in sorted(claim_imgs):
        im = img_of(sha)
        if im is None:
            return {}, probs + [f"C-imgbind: cannot load the claim image {sha[:8]} ({images.get(sha)}); the "
                                f"stale-constant scan is blind"]
        cimgs.append(im)
    cvals = [{n: res(im, lo) for n, lo in locs} for im in cimgs]
    mine = {x for cv in cvals for x in cv.values() if x is not None}
    import subprocess
    for sha in sorted(claim_imgs):       # runtime-arch R1 08:14Z: a value a claim image's ELF has (any .symtab
        try:                             # st_value, section or segment bound) is not stale-only
            mine |= set(elf_constants(os.path.expanduser(images[sha])))
        except (OSError, ValueError, KeyError, subprocess.CalledProcessError):
            return {}, probs + [f"C-imgbind: cannot read the claim image {sha[:8]}'s ELF; the stale-constant scan "
                                f"is blind"]
    out = {}
    for sha in sorted(stale):
        im = img_of(sha)
        if im is None:
            probs.append(f"C-imgbind: cannot load the stale image {sha[:8]} ({images.get(sha)}); the "
                         f"stale-constant scan is blind")
            continue
        for n, lo in locs:
            x = res(im, lo)
            if x is None or x < CONST_MIN or x in mine or any(cv.get(n) == x for cv in cvals):
                continue
            out.setdefault(x, f"{n} of {sha[:8]}")
    return out, probs


def check_fact_closures(root, mods, active, pinned):
    """Bind generated program facts to each claim via both type and proof dependencies."""
    facts = {}
    for m in mods:
        if FACTS_DATA_MARKER not in m.raw and SEAL_DATA_MARKER not in m.raw:
            continue
        hashes = FACTS_DATA_SHA_RE.findall(m.raw)
        if (len(hashes) != 1 or hashes[0] not in pinned or m.name in facts
                or m.rel != m.name.replace(".", "/") + ".lean"):
            return [f"{m.rel}: invalid or ambiguous program facts image"]
        facts[m.name] = (m.rel, hashes[0])
    if not facts:
        return []
    verified = verified_generated_sources(root, mods)
    for path, _ in facts.values():
        if path not in verified:
            return [f"{path}: unverified generated program facts"]
    lines, err = semantic(root, mods)
    if err:
        return [err]
    seen, violations = set(), []
    for line in lines:
        if not line.startswith("C-imgbind MODS "):
            continue
        cols = line.split()
        if len(cols) < 4:
            return ["C-imgbind: malformed claim closure"]
        claim = cols[2]
        if claim not in active:
            continue
        if claim in seen:
            return [f"C-imgbind: duplicate closure for {claim}"]
        seen.add(claim)
        for name in sorted(facts.keys() & set(cols[3:])):
            path, image = facts[name]
            if image != active[claim]:
                violations.append(f"{claim}: closure reaches {path} from a different image {image[:8]}")
    for claim in sorted(active.keys() - seen):
        violations.append(f"C-imgbind: missing closure for {claim}")
    return violations


def _imgbind_scan_files(root, mods, imgs, claim_imgs, images):
    """K4 scope extension (reviewer-2 MED-1, runtime-arch 06:32Z/06:43Z): every git-tracked *.lean, *.py, *.sh
    and docs/* file. A STALE image is an images.tsv image no citable or OPEN claim is on. Its sha (8 hex) in
    PROSE (docs/*; *.py docstrings and #-comments; *.sh #-comments; *.lean comments and docstrings) needs
    `historical:` earlier in the same sentence (paragraph-bounded); anywhere else (code, strings) it is BAD
    unless tools/imgbind-allow.tsv lists the file. A *.py that does not parse is BAD whole. In Lean CODE (the
    C-const file set), a numeric literal equal to a by-value constant of a stale image's ELF (>= CONST_MIN)
    that no claim image's ELF also has is BAD unless the file is allowlisted.
    tools/imgbind-allow.tsv (lock-pinned): path, reason, guard. guard noclosure: a .lean module in no claim's
    statement-or-proof closure (the semantic run's C-imgbind MODS lines; INFO 'unverified' under
    --no-semantic); unrun: no gate invokes the script (its path or name is not in tools/gates.py or
    tools/evidence/check/run.py; test-gates.py only edits scripts as plant targets); golden: fixed input by design, the reason says why. A noclosure or unrun
    row exempts the file's CODE only (its prose still needs the marker); a golden row exempts the whole file,
    prose included (a golden is compared or sed-matched byte for byte, so it cannot take a marker)."""
    import subprocess
    v = []
    stale = [s for s in imgs if s not in claim_imgs]
    allow, ap = {}, os.path.join(owner_view(root), "tools", "imgbind-allow.tsv")
    if os.path.exists(ap):
        ls = [l.rstrip("\n") for l in open(ap, encoding="utf-8") if l.strip()]
        if not ls or ls[0].split("\t") != ["path", "reason", "guard"]:
            v.append("tools/imgbind-allow.tsv: header must be path, reason, guard")
        for l in ls[1:]:
            c = l.split("\t")
            if len(c) != 3 or not c[1].strip() or c[2] not in IMGBIND_ALLOW_GUARDS:
                v.append(f"tools/imgbind-allow.tsv: bad row {l!r} (3 columns, a reason, guard in "
                         f"{'/'.join(IMGBIND_ALLOW_GUARDS)})"); continue
            if c[0] in allow:
                v.append(f"tools/imgbind-allow.tsv: {c[0]} listed twice"); continue
            allow[c[0]] = (c[1], c[2])
    r = subprocess.run(["git", "-C", root, "ls-files", "-z", "--", "*.lean", "*.py", "*.sh", "docs/*"],
                       capture_output=True, text=True)
    if r.returncode != 0:
        return v + [f"C-imgbind: git ls-files failed: {r.stderr.strip()[:200]}"]
    files = sorted({f for f in r.stdout.split("\0") if f})
    for f in sorted(set(allow) - set(files)):
        v.append(f"tools/imgbind-allow.tsv: {f} is not a git-tracked *.lean/*.py/*.sh/docs file")
    used = set()
    s8s = sorted({s[:8] for s in stale})
    # tokens: the stale sha8, the stale image's build name (its images.tsv path's file stem) and its
    # stale-only named constants (reviewer-2 06:55Z); same prose/code rules for all three
    toks = [(re.escape(s8), f"the stale image {s8}") for s8 in s8s]
    for sha in sorted(stale):
        stem = os.path.splitext(os.path.basename(images.get(sha) or ""))[0]
        if len(stem) >= 6:
            toks.append((rf"(?<![\w.-]){re.escape(stem)}(?![\w-])", f"the stale image's build name {stem} ({sha[:8]})"))
    sconst, sprobs = _stale_named_constants(root, stale, claim_imgs, images)
    v += sprobs
    toks = [(re.compile(rx, re.I), lab) for rx, lab in toks]
    hexlit = re.compile(r"(?<![\w])0[xX]([0-9a-fA-F]+)(?![0-9a-fA-F_])")    # one pass; values looked up
    for f in files:
        try:
            t = open(os.path.join(root, f), encoding="utf-8", errors="replace").read()
        except OSError as e:
            v.append(f"{f}: {e.strerror}"); continue
        hits = [(m.start(), lab) for rx, lab in toks for m in rx.finditer(t)]
        if sconst:
            hits += [(m.start(), f"{int(m[1], 16):#x}, a constant only the stale image has ({sconst[int(m[1], 16)]})")
                     for m in hexlit.finditer(t) if int(m[1], 16) in sconst]
        if not hits:
            continue
        if f.startswith("docs/"):
            spans = [(0, len(t))]
        elif f.endswith(".py"):
            spans = _py_prose_spans(t)
            if spans is None:
                v.append(f"{f}: does not parse as Python, so its stale-image mentions {sorted({x for _, x in hits})} "
                         f"cannot be placed (BAD whole)")
                continue
        elif f.endswith(".sh"):
            spans = _sh_comment_spans(t)
        else:
            spans = _lean_comment_spans(t)
        spans = _join_comment_lines(t, spans)
        for o, lab in sorted(hits):
            ln = t.count("\n", 0, o) + 1
            sp = next(((a, b) for a, b in spans if a <= o < b), None)
            if sp is None:
                if f in allow:
                    used.add(f); continue
                v.append(f"{f}:{ln}: names {lab} in code (no claim is on it); "
                         f"name the current image, or list the file in tools/imgbind-allow.tsv")
                continue
            if allow.get(f, ("", ""))[1] == "golden":        # fixed input: its prose is not editable either
                used.add(f); continue
            pre = re.split(r"\n[ \t]*(?:#|--)?[ \t]*\n", t[sp[0]:o])[-1]       # this paragraph
            pre = re.split(r"(?<=[.!?])[ \t]*\n", pre)[-1]                       # a line ending . ! ? ends a sentence
            pre = re.sub(r"\n[ \t]*(?:#+|--)?[ \t]*", " ", pre)                  # joined comment lines
            if IMGBIND_MARK not in IMGBIND_SENT_RE.split(pre)[-1]:
                v.append(f"{f}:{ln}: names {lab} with no '{IMGBIND_MARK}' earlier in the sentence")
    # stale-image literals in Lean code (the C-const file set: generated data modules are exempt there too)
    vals, mine, blind = {}, set(), False
    for sha in sorted(set(imgs)):
        pth = images.get(sha)
        try:
            ks = elf_constants(os.path.expanduser(pth)) if pth else None
        except (OSError, ValueError, subprocess.CalledProcessError):
            ks = None
        if ks is None:   # fail closed: either side unreadable leaves the literal check blind
            v.append(f"C-imgbind: cannot read the {'stale' if sha in stale else 'claim'} image {sha[:8]}'s ELF "
                     f"({pth}); the stale-literal check is skipped")
            blind = True
            continue
        for val, what in ks.items():
            if val < CONST_MIN:
                continue
            if sha in stale:
                vals.setdefault(val, f"{what} of {sha[:8]}")
            else:
                mine.add(val)
    vals = {} if blind else {k: w for k, w in vals.items() if k not in mine}
    try:
        verified_gen = verified_generated_sources(root, mods) if vals else set()
    except (OSError, ValueError, KeyError, subprocess.SubprocessError):
        verified_gen = set()
    for m in mods:
        rel = m.rel.replace(os.sep, "/")
        if not vals or rel in verified_gen or FACTS_HDR in m.raw or FACTS_DATA_MARKER in m.raw \
                or semantic_policy(root)[2] in m.raw or P2FACTS_MARKER in "\n".join(m.raw.splitlines()[:6]):
            continue
        for ln, line in enumerate(m.src.splitlines(), 1):
            for mm in image_literals(line):
                val = num_value(mm[1])
                if val in vals:
                    if rel in allow:
                        used.add(rel); continue
                    v.append(f"{rel}:{ln}: {mm[0]} is a constant of a stale image ({vals[val]}), which no "
                             f"claim image has; list the file in tools/imgbind-allow.tsv if it is not citable")
    # guards
    runners = ""
    # the gate runners (test-gates.py only edits scripts as plant targets and runs none of them)
    for g in ("gates.py", os.path.join("evidence", "check", "run.py")):
        gp = os.path.join(owner_view(root), "tools", g)
        if os.path.exists(gp):
            runners += open(gp, encoding="utf-8", errors="replace").read()
        elif any(gd == "unrun" for _, gd in allow.values()):
            v.append(f"tools/imgbind-allow.tsv: the gate runner tools/{g} is missing, so no 'unrun' guard can be checked")
    cmods = None
    for f, (why, guard) in sorted(allow.items()):
        if f not in used and f in files:
            v.append(f"INFO tools/imgbind-allow.tsv: {f} has no stale-image hit now; drop its row")
        if guard == "unrun":
            if f in runners or os.path.basename(f) in runners:
                v.append(f"tools/imgbind-allow.tsv: {f} is guarded 'unrun' but tools/gates.py or tools/evidence/check/run.py names it")
        elif guard == "noclosure":
            if not f.endswith(".lean"):
                v.append(f"tools/imgbind-allow.tsv: {f}: guard noclosure is for a .lean module"); continue
            if cmods is None:
                lines, err = semantic(root, mods)
                if err:
                    cmods = err
                else:
                    cmods = {}
                    for l in lines:
                        if l.startswith("C-imgbind MODS "):
                            w = l.split()
                            for mn in w[3:]:
                                cmods.setdefault(mn, w[2])
            mn = f[:-5].replace("/", ".")
            if isinstance(cmods, str):
                if cmods.startswith("INFO "):
                    v.append(f"INFO tools/imgbind-allow.tsv: {f}: noclosure unverified (semantic run not done here)")
                else:
                    v.append(f"tools/imgbind-allow.tsv: {f}: noclosure cannot be checked: {cmods}")
            elif mn in cmods:
                v.append(f"tools/imgbind-allow.tsv: {f} is guarded 'noclosure' but is in the closure of claim {cmods[mn]}")
    return v


def c_imgbind(root, mods):
    """C-imgbind (Doug D2464 K4, ratified D2589, release check): the premise evidence of a claim is bound to the
    claim's image. For each claims.tsv row that is citable (PROVED, PROVED:<stub>) or OPEN, the image
    is programs.tsv[program].elf_sha256. Its premise rows are its premises column's premises.tsv ids
    plus the ids those rows cite (_common.trust_refs: the conjunct rows, as K6 and C-evidence's
    trust_cover count them). FAIL, per such row:
     (1) its statement or evidence names another images.tsv image (its 8-hex prefix, which also
         catches a v1-<sha>/ path) and `historical:` does not occur earlier in the same SENTENCE
         (runtime-arch K4 decision A: a sentence ends at '. ' before a capital or '(', never at ';');
     (2) it names a procedure script (*.sh, *.py, *.gdb, resolved in git's tools/evidence and
         tools/program-gates: a path-qualified mention by path suffix, a bare name only when exactly one
         file has it; an ambiguous bare name is INFO; a script named only in historical sentences is
         not a procedure of the row) whose text pins an image (an images.tsv sha
         prefix of 16 hex, or 8 hex) but not the claim's image;
     A row in no such claim's set is unbound: a mention of an image no such claim is on is INFO only.
     (3) it names such an image-pinning script but does not record both that script's sha256 (8-hex
         prefix of the committed file) and the claim image's sha.
    A script that pins no image is image-independent and needs neither. Not semantic: text only."""
    import hashlib
    v = []
    try:
        claims = read_tsv(os.path.join(owner_view(root), "tools", "claims.tsv"), CLAIMS_COLS)
        prem = premise_table(root)
        progs = {r[0]: r[1] for r in read_programs(root)}
        imgs = sorted(read_images(root))
        trust_refs = _trust_refs(root)
    except (OSError, ValueError, AttributeError) as e:
        return [f"C-imgbind: cannot read its inputs: {e}"]
    P = {r[0]: r for r in prem}
    projected = owner_view(root)
    files = [str(p.relative_to(projected)) for area in ("evidence", "program-gates")
             for p in (projected / "tools" / area).rglob("*") if p.is_file()]
    pins_of, sha_of = {}, {}

    def resolve(name):
        if "/" in name:
            return [f for f in files if f == name or f.endswith("/" + name)]
        hit = [f for f in files if os.path.basename(f) == name]
        return hit if len(hit) == 1 else (None if hit else [])

    def pins(f):
        if f not in pins_of:
            with open(os.path.join(projected, f), "rb") as fh:
                b = fh.read()
            t = b.decode("utf-8", "replace")
            sha_of[f] = hashlib.sha256(b).hexdigest()
            pins_of[f] = [s for s in imgs if s[:16] in t or s[:8] in t]
        return pins_of[f]

    seen = set()
    for thm, _, prog, pl, _, st, _, _, _ in claims:
        if not (st == "PROVED" or st == "OPEN" or st.startswith("PROVED:")):
            continue
        cur = progs.get(prog)
        if cur is None:
            v.append(f"{thm}: program {prog!r} is not a tools/programs.tsv row, so its image is unknown"); continue
        ids = [i for i in pl.split(",") if i in P]
        rows = set(ids)
        for i in ids:
            rows |= {x for x in trust_refs(P[i][3] + " " + P[i][5], [i], P) if x in P}
        for i in sorted(rows):
            if (i, cur) in seen:
                continue
            seen.add((i, cur))
            live = set()        # procedure names in a non-historical position of the evidence
            for field, txt in (("evidence", P[i][5]), ("statement", P[i][3])):
                for sent in IMGBIND_SENT_RE.split(txt):
                    for s8 in sorted({s[:8] for s in imgs if s != cur}):
                        for m in re.finditer(s8, sent):
                            if IMGBIND_MARK not in sent[:m.start()]:
                                v.append(f"{i} (premise of {thm.rsplit('.', 1)[-1]}, image {cur[:8]}): its {field} "
                                         f"names image {s8} with no '{IMGBIND_MARK}' earlier in the sentence: "
                                         f"...{sent[max(0, m.start() - 40):m.end() + 12]}...")
                    if field == "evidence":
                        for m in IMGBIND_SCRIPT_RE.finditer(sent):
                            if IMGBIND_MARK not in sent[:m.start()]:
                                live.add(m[1])
            procs = set()
            for name in sorted(live):
                fs = resolve(name)
                if fs is None:
                    v.append(f"INFO {i}: procedure name {name} is ambiguous (several files have it); "
                             f"write its path to bind it"); continue
                procs |= set(fs)       # a file named twice (path and bare name) is one procedure
            for f in sorted(procs):
                if True:
                    pp = pins(f)
                    if not pp:
                        continue
                    if cur not in pp:
                        v.append(f"{i} (premise of {thm.rsplit('.', 1)[-1]}): procedure {f} pins image "
                                 f"{','.join(x[:8] for x in pp)}, not the claim image {cur[:8]}")
                    miss = [w for w, ok in (("its sha256 " + sha_of[f][:8], sha_of[f][:8] in P[i][5]),
                                            ("the image sha " + cur[:8], cur[:8] in P[i][5])) if not ok]
                    if miss:
                        v.append(f"{i}: evidence names the image-pinning procedure {f} but does not record "
                                 f"{' or '.join(miss)}")
    # runtime-arch 06:33Z: a row in no claim's set has no claim image; another-image mentions (an image no
    # citable/OPEN claim is on) are reported INFO, never BAD (a row Doug cites later is then bound)
    bound = {i for i, _ in seen}
    claim_imgs = {c for _, c in seen} | {progs[r[2]] for r in claims if r[2] in progs and
                                         (r[5] in ("PROVED", "OPEN") or r[5].startswith("PROVED:"))}
    for i in sorted(set(P) - bound):
        for field, txt in (("evidence", P[i][5]), ("statement", P[i][3])):
            for sent in IMGBIND_SENT_RE.split(txt):
                for s8 in sorted({s[:8] for s in imgs if s not in claim_imgs}):
                    if any(IMGBIND_MARK not in sent[:m.start()] for m in re.finditer(s8, sent)):
                        v.append(f"INFO {i} (in no claim's premise set): its {field} names image {s8}, which no "
                                 f"citable claim is on, with no '{IMGBIND_MARK}' earlier in the sentence")
    active = {r[0]: progs[r[2]] for r in claims if r[2] in progs and
              (r[5] in ("PROVED", "OPEN") or r[5].startswith("PROVED:"))}
    v += check_fact_closures(root, mods, active, set(imgs))
    return v + _imgbind_scan_files(root, mods, imgs, claim_imgs, read_images(root))


# ---------------------------------------------------------------- D2464 witness ladder: K1 C-wkind, K3 C-fidelity

CLAIMS_COLS = 9                       # D2466: tools/claims.tsv gained the wkind column
WKINDS = ("joint", "recorded", "replay")
LADDER_COLS = ["claim", "image_sha", "model", "chip", "stamp", "audit", "note"]
# tools/fidelity/stamps.tsv (D2464 T1, K3). One row per fidelity stamp:
#   id          the stamp's name, cited by tools/ladder.tsv's stamp column.
#   model       the model key: chash of the canonical ArmFull + Sail.AbstractRealRat import closure (model_keys).
#   chip        the chip key (tools/fidelity/chipkey.py) of the machine the replay was recorded on.
#   image_sha   sha256 of the traced ELF: the program's tools/programs.tsv pin.
#   replay_sha  chash of that closure under the keyword strip: the model tree the replay actually ran.
#   slices_sha  sha256 of the recording the replay compared against (the trace, e.g. full.txt); it identifies the
#               recorded run and its slices. The gate cannot recompute it; the verdict must state it.
#   coverage    free text: what the replay compared and every exclusion (E1..), as the reviewer states it.
#   result      PASS or FAIL.
#   signed      the reviewer's bus id (reviewer-2-<hex4>).
#   date        YYYY-MM-DD.
#   verdict     the bus id of the reviewer's verdict message. The message is kept verbatim as
#               tools/fidelity/verdicts/<verdict>.md (a copy of the bus message file: its header lines id:, from:,
#               to:, subject:, created:, a blank line, then the body), and tools/fidelity/verdicts.tsv records that
#               the copy was compared byte for byte with the bus store (tools/fidelity/verdict-record.py).
STAMP_COLS = ["id", "model", "chip", "image_sha", "replay_sha", "slices_sha", "coverage", "result", "signed", "date",
              "verdict"]
VERDICT_DIR = os.path.join("tools", "fidelity", "verdicts")
BUSID_RE = re.compile(r"\d{8}T\d{6}\.\d{6}Z-[0-9a-f]{4}")
# tools/fidelity/verdicts.tsv (reviewer-2 LOW-2): one row per vendored verdict. sha256 is the bus message file's
# sha256 as tools/fidelity/verdict-record.py found it in the bus store (every copy there byte-identical),
# checked_by the bus id of the agent who ran it, date YYYY-MM-DD.
VERDICT_REC_COLS = ["id", "sha256", "from", "checked_by", "date"]


def _verdict_files(root):
    """{id: (header dict, body)} of every tools/fidelity/verdicts/*.md (cached per root)."""
    if root in _VERDICTS:
        return _VERDICTS[root]
    out = {}
    for f in sorted(glob.glob(os.path.join(owner_view(root), VERDICT_DIR, "*.md"))):
        try:
            text = open(f, encoding="utf-8").read()
        except OSError:
            continue
        head, _, body = text.partition("\n\n")
        out[os.path.basename(f)[:-3]] = (dict(l.split(": ", 1) for l in head.splitlines() if ": " in l), body)
    _VERDICTS[root] = out
    return out


_VERDICTS = {}


def verdict_binding(root, sr, audits):
    """boss D2481 (reviewer-2): a stamp row is bound to the reviewer's bus verdict, not to a git author (which is
    self-declared). The row's verdict id names tools/fidelity/verdicts/<id>.md, a verbatim copy of the bus message.
    Its header must carry the same id and `from:` the row's reviewer. Its text must name the stamp id and
    the FULL value of each of model, chip, image_sha, replay_sha and slices_sha (reviewer-2 LOW-1), so the row says
    what was signed, and the word PASS for a PASS row; and the FULL sha256 of every audit record a ladder row pairs
    with this stamp. It must be the reviewer's LATEST verdict naming the stamp (reviewer-2 MED-1): a later
    tools/fidelity/verdicts/ file from the reviewer that names the stamp supersedes it (bus ids sort by time), so a
    narrowing or withdrawal, once vendored, cannot be bypassed by citing the earlier PASS. tools/fidelity/
    verdicts.tsv must record the copy's sha256 as checked against the bus store (reviewer-2 LOW-2). A copy can still be edited in a
    commit: G-lock locks it, and anyone with bus read access can compare it with the bus file (sha256). This binds
    the row to the verdict text; it does not authenticate the sender. Returns the problems."""
    out, sid, vid = [], sr[0], sr[10]
    if not BUSID_RE.fullmatch(vid):
        return [f"stamp {sid}: verdict {vid!r} is not a bus message id"]
    path = os.path.join(owner_view(root), VERDICT_DIR, vid + ".md")
    try:
        text = open(path, encoding="utf-8").read()
    except OSError:
        return [f"stamp {sid}: no {VERDICT_DIR}/{vid}.md (the verbatim bus verdict)"]
    head, _, body = text.partition("\n\n")
    hdr = dict(l.split(": ", 1) for l in head.splitlines() if ": " in l)
    if hdr.get("id") != vid:
        out.append(f"stamp {sid}: {VERDICT_DIR}/{vid}.md has header id {hdr.get('id')!r}")
    if hdr.get("from") != sr[8]:
        out.append(f"stamp {sid}: verdict {vid} is from {hdr.get('from')!r}, not the reviewer {sr[8]!r}")
    names = lambda b: re.search(rf"(?<![\w-]){re.escape(sid)}(?![\w-])", b)
    if not names(body):
        out.append(f"stamp {sid}: verdict {vid} does not name the stamp")
    if sr[7] == "PASS" and not re.search(r"\bPASS\b", body):
        out.append(f"stamp {sid}: verdict {vid} does not say PASS")
    for col, x in (("model", sr[1]), ("chip", sr[2]), ("image_sha", sr[3]), ("replay_sha", sr[4]), ("slices_sha", sr[5])):
        if x not in body:
            out.append(f"stamp {sid}: verdict {vid} does not state its full {col} {x[:8]}")
    later = sorted(k for k, (h, b) in _verdict_files(root).items()
                   if k > vid and h.get("from") == sr[8] and names(b))
    if later:
        out.append(f"stamp {sid}: verdict {vid} is superseded: {sr[8]}'s later verdict {later[-1]} also names the "
                   f"stamp, so cite the latest")
    try:
        rec = {r[0]: r for r in read_table(owner_view(root), os.path.join("tools", "fidelity", "verdicts.tsv"), VERDICT_REC_COLS)}
    except (OSError, ValueError) as e:
        rec = {}
        out.append(f"stamp {sid}: tools/fidelity/verdicts.tsv unreadable ({e})")
    r = rec.get(vid)
    h = hashlib.sha256(text.encode("utf-8")).hexdigest()
    if r is None:
        out.append(f"stamp {sid}: verdict {vid} has no tools/fidelity/verdicts.tsv row (the copy was never compared "
                   f"with the bus store: tools/fidelity/verdict-record.py)")
    elif r[1] != h or r[2] != hdr.get("from") or (not BUSID_RE.fullmatch(r[3]) and not re.fullmatch(r"[a-z0-9-]+-[0-9a-f]{4}", r[3])):
        out.append(f"stamp {sid}: tools/fidelity/verdicts.tsv row {vid} does not match the copy (sha256 {h[:16]}, "
                   f"from {hdr.get('from')!r}) or names no checker")
    for a in sorted(audits):
        try:
            h = hashlib.sha256(open(os.path.join(root, a), "rb").read()).hexdigest()
        except OSError:
            continue   # a missing record is ladder_check's finding
        if h not in body:
            out.append(f"stamp {sid}: verdict {vid} does not name the sha256 of the audit record {a} ({h[:16]})")
    return out
MODEL_DIR = os.path.join(".lake", "packages", "IsaWitness", "model")
SHA64_RE = re.compile(r"[0-9a-f]{64}")


MODEL_ROOTS = ("ArmFull", "Sail.AbstractRealRat")   # the T0 replay's model imports (pipeline-f6d9 07:09Z)


def _stripcheck(root):
    import importlib.util
    sp = importlib.util.spec_from_file_location("phasec_stripcheck", os.path.join(root, "tools", "fidelity", "stripcheck.py"))
    mod = importlib.util.module_from_spec(sp)
    sp.loader.exec_module(mod)
    return mod


_MODELKEY = {}


def model_keys(root):
    """(model key, strip key) or None (runtime-arch 07:09Z, pipeline's tools/fidelity/stripcheck.py). The model
    key is the CANONICAL source import closure of MODEL_ROOTS inside the pinned IsaWitness model package
    (.lake/packages/IsaWitness/model, lake-manifest's IsaWitnessModel): sha256 over the sorted
    `module\0sha256(file)\n` lines (stripcheck.chash). The strip key is the same closure after the D553 keyword
    strip (stripcheck.transform: `noncomputable def` -> `def` in ArmFull.Fn.* and ArmFull's initialState), i.e.
    the tree a T0/T1 replay may run. A content key over the closure only: a repin or a file outside the closure
    leaves it, any closure edit moves it and makes every stamp for the old key stale."""
    if root in _MODELKEY:
        return _MODELKEY[root]
    d = os.path.join(root, MODEL_DIR)
    sc, src = None, {}
    try:
        sc = _stripcheck(root)
        src, _ = sc.closure(d, list(MODEL_ROOTS))
    except (OSError, UnicodeDecodeError, AttributeError, SyntaxError):
        src = {}
    _MODELKEY[root] = (sc.chash(src), sc.chash({m: sc.transform(m, x) for m, x in src.items()})) if src else None
    return _MODELKEY[root]


def model_key(root):
    k = model_keys(root)
    return k[0] if k else None


def read_table(root, rel, cols):
    """A lock-pinned TSV with exactly the header `cols` and that many non-empty columns per row."""
    with open(os.path.join(root, rel), encoding="utf-8") as f:
        ls = [l.rstrip("\n") for l in f if l.strip()]
    if not ls or ls[0].split("\t") != cols:
        raise ValueError(f"{rel}: header must be {', '.join(cols)}")
    out = []
    for l in ls[1:]:
        c = l.split("\t")
        if len(c) != len(cols) or not all(x.strip() for x in c):
            raise ValueError(f"{rel}: bad row {l[:120]!r} ({len(cols)} non-empty columns)")
        out.append(c)
    return out


def citable_status(st):
    return st == "PROVED" or st.startswith("PROVED:")


_LADDER = {}


def ladder_check(root):
    findings, current = ladder_records(root)
    try:
        deployment(root)["bindings"](root)
    except (OSError, ValueError, KeyError) as e:
        return findings + [f"deployment STALE: {e}"], {}
    return findings, current


def ladder_records(root):
    """K3 (Doug D2464 T1, ratified D2589, release check; design runtime-arch): (findings, {claim: current}). Every
    claims.tsv claim that is citable (PROVED, PROVED:<stub>) or OPEN has exactly one tools/ladder.tsv row
    (claim, image_sha, model, chip, stamp, audit, note); SUSPENDED and unknown claims have none. image_sha is
    programs.tsv[program]; model is the current model_key; chip is a 64-hex chip key (tools/fidelity/chipkey.py).
    stamp is a tools/fidelity/stamps.tsv id whose (model, chip, image_sha) equal the row's, whose replay_sha is
    the model closure under the keyword strip (the tree the replay ran), result PASS, signed by reviewer-2 or review-r2b and
    bound to the reviewer's bus verdict (verdict_binding: boss D2481). There is NO pending class (Doug D2485): a
    citable or OPEN claim without a valid stamp FAILs, so a claim's checks and its stamp land in one commit. audit:
    a deployed program's claim needs its T0 record (a tools/fidelity/ file: one full differential replay per image);
    OPEN is only for a non-deployment program's claim; n/a only for a non-deployment program."""
    if root in _LADDER:
        return _LADDER[root]
    v, cur = [], {}
    try:
        claims = read_tsv(os.path.join(owner_view(root), "tools", "claims.tsv"), CLAIMS_COLS)
        progs = {r[0]: r[1] for r in read_programs(root)}
        L = read_table(owner_view(root), os.path.join("tools", "ladder.tsv"), LADDER_COLS)
        S = read_table(owner_view(root), os.path.join("tools", "fidelity", "stamps.tsv"), STAMP_COLS)
    except (OSError, ValueError) as e:
        _LADDER[root] = ([f"C-fidelity: cannot read its inputs: {e}"], {})
        return _LADDER[root]
    keys = model_keys(root)
    mk, sk = keys if keys else (None, None)
    if mk is None:
        v.append(f"the model closure of {', '.join(MODEL_ROOTS)} under {MODEL_DIR} cannot be read: no model key, "
                 f"so no stamp is current")
    stamps = {}
    for r in S:
        if r[0] in stamps:
            v.append(f"tools/fidelity/stamps.tsv: id {r[0]} listed twice"); continue
        if r[7] not in ("PASS", "FAIL") or not all(SHA64_RE.fullmatch(x) for x in (r[1], r[2], r[3], r[4])) \
                or parse_date(r[9]) is None:
            v.append(f"tools/fidelity/stamps.tsv: {r[0]}: result PASS|FAIL, 64-hex model/chip/image_sha/replay_sha "
                     f"and a YYYY-MM-DD date"); continue
        stamps[r[0]] = r
    lad = {}
    for r in L:
        if r[0] in lad:
            v.append(f"tools/ladder.tsv: {r[0]} has two rows")
        lad[r[0]] = r
    cit = {c[0]: (c[2], c[5]) for c in claims if citable_status(c[5]) or c[5] == "OPEN"}
    for c in sorted(set(lad) - set(cit)):
        v.append(f"tools/ladder.tsv: {c} is not a citable or OPEN claims.tsv row (SUSPENDED and unknown claims have none)")
    today = run_date()
    for thm, (prog, st) in sorted(cit.items()):
        n = len([x for x in v if not x.startswith("INFO ")])
        r = lad.get(thm)
        if r is None:
            v.append(f"{thm}: no tools/ladder.tsv row (D2464: a citable or OPEN claim needs one)")
            cur[thm] = False
            continue
        _, img, model, chip, stamp, audit, _ = r
        want = progs.get(prog)
        if img != want:
            v.append(f"{thm}: ladder image_sha {img[:16]} is not programs.tsv[{prog}] = {(want or 'none')[:16]}")
        if mk and model != mk:
            v.append(f"{thm}: ladder model {model[:16]} is not the current model key {mk[:16]} (the model changed: "
                     f"its stamp is stale, re-stamp)")
        if not SHA64_RE.fullmatch(chip):
            v.append(f"{thm}: ladder chip {chip!r} is not a 64-hex chip key (tools/fidelity/chipkey.py)")
        if stamp.startswith("PENDING:"):
            v.append(f"{thm}: stamp {stamp}: there is no PENDING class (Doug D2485); the claim needs a PASS "
                     f"fidelity stamp")
        else:
            sr = stamps.get(stamp)
            if sr is None:
                v.append(f"{thm}: stamp {stamp} is not a tools/fidelity/stamps.tsv id")
            else:
                if (sr[1], sr[2], sr[3]) != (model, chip, img):
                    v.append(f"{thm}: stamp {stamp} is for another (model, chip, image) than the ladder row")
                if sk and sr[4] != sk:
                    v.append(f"{thm}: stamp {stamp}'s replay tree {sr[4][:16]} is not the model closure under the "
                             f"keyword strip ({sk[:16]}): the replay ran on another model")
                if sr[7] != "PASS":
                    v.append(f"{thm}: stamp {stamp} has result {sr[7]}")
                if not re.fullmatch(r"(?:reviewer-2|review-r2b)(-[0-9a-f]{4})?", sr[8]):
                    v.append(f"{thm}: stamp {stamp} is signed {sr[8]!r}, not by reviewer-2 or review-r2b")
                for x in verdict_binding(root, sr, {l[5] for l in L if l[4] == stamp and l[5].startswith("tools/fidelity/")}):
                    v.append(f"{thm}: {x}")
        requires_audit = prog in {r[0] for r in read_programs(root)}
        if audit == "n/a":
            if requires_audit:
                v.append(f"{thm}: audit n/a, but a deployed claim needs its T0 record")
        elif audit == "OPEN":
            if requires_audit:
                v.append(f"{thm}: audit OPEN: a deployed claim needs its T0 record (one full differential replay per "
                         f"image; Doug D2485: no pending class)")
        elif not (audit.startswith("tools/fidelity/") and os.path.isfile(os.path.join(owner_view(root), audit))):
            v.append(f"{thm}: audit {audit!r} is not OPEN, n/a or a tools/fidelity/ record file")
        cur[thm] = len([x for x in v if not x.startswith("INFO ")]) == n
    _LADDER[root] = (v, cur)
    return _LADDER[root]


def c_fidelity(root, mods):
    """C-fidelity (Doug D2464 K3, T1; ratified D2589, release check): ladder_check's findings."""
    return ladder_check(root)[0]


CONJ_COLS = ["claim", "premise", "conjunct", "source"]


def _evidence_common(root):
    """tools/evidence/check/_common.py (trust_refs, trust_cover, trust_inputs), loaded from the tree."""
    import importlib.util
    sp = importlib.util.spec_from_file_location("phasec_evidence_common_k6",
                                                os.path.join(owner_view(root), "tools", "evidence", "check", "_common.py"))
    mod = importlib.util.module_from_spec(sp)
    sp.loader.exec_module(mod)
    return mod


def bridge_expected(root):
    """K6: [(claim, premise, conjunct, trust_cover class)] for every citable or OPEN claims.tsv claim, every
    premises.tsv premise of it, and every id that premise's statement + evidence cites (_common.trust_refs,
    wildcards expanded), classified by _common.trust_cover with the active deploy profile. A retired id
    (TRUST_RETIRED) is no conjunct: trust_cover already requires that it is no premises.tsv row."""
    cm = _evidence_common(root)
    P, req, gated = cm.trust_inputs(owner_view(root), installation(root)[1])
    kinds = {k: r[1] for k, r in P.items()}
    out, stale = [], set()
    rows = [c for c in read_tsv(os.path.join(owner_view(root), "tools", "claims.tsv"), CLAIMS_COLS)
            if citable_status(c[5]) or c[5] == "OPEN"]
    cited = {x for c in rows for x in c[3].split(",") if x in P}      # premises a claim cites directly (bundles)
    for c in rows:
        for pr in [x for x in c[3].split(",") if x != "-"]:
            if pr not in P:
                continue                     # not a premises.tsv row (Trust, Executes, ...): C-claim owns it
            refs = cm.trust_refs(P[pr][3] + " " + P[pr][5], [pr], P)
            _, _, table = cm.trust_cover(refs, kinds, req, gated)
            cls = dict(table)
            out += [(c[0], pr, i, cls.get(i)) for i in refs if cls.get(i) != "retired"]
            stale.update((c[0], pr, i) for i in refs if cls.get(i) == "retired")
    return out, (P, req, gated, cm, cited, stale)


def c_cover(root, mods):
    """K6 C-cover (Doug D2464, ratified D2589, release check; design runtime-arch; renamed from C-bridge at runtime-arch's
    08:15Z review: it is the COVERAGE half; the clause bridge is separate): every (claim, premise, conjunct) of
    bridge_expected has exactly one tools/conjuncts.tsv row (lock-listed; claim | premise | conjunct | source),
    and no row is stale. source is one of:
      <premises.tsv id>  checked: the id is in tools/evidence/check/required.txt (C-evidence, CHK) or is
                         cited by a constraint the active deploy profile requires (deploy gate, LIVE);
      lemma:<name>       a Lean name in tools/card-vocab-names.tsv;
      OPEN:<id> / ATTESTED:<id>   counted and reported (INFO), never as checked.
    tools/mkconjuncts.py writes the table from trust_cover (runtime-arch reviews every row)."""
    v = []
    cp = os.path.join(owner_view(root), "tools", "conjuncts.tsv")
    if not os.path.exists(cp):
        return ["tools/conjuncts.tsv is missing (tools/mkconjuncts.py writes it)"]
    ls = [l.rstrip("\n") for l in open(cp, encoding="utf-8") if l.strip()]
    if not ls or ls[0].split("\t") != CONJ_COLS:
        return [f"tools/conjuncts.tsv: header must be {' | '.join(CONJ_COLS)}"]
    exp, (P, req, gated, _, cited, stale) = bridge_expected(root)
    want = {(a, b, c): k for a, b, c, k in exp}
    vocab = {l.split("\t")[1] for l in open(os.path.join(root, VOCAB_NAMES), encoding="utf-8").read().splitlines()
             if "\t" in l}
    seen, count = set(), {}
    for l in ls[1:]:
        c = l.split("\t")
        if len(c) != 4 or not all(x.strip() for x in c):
            v.append(f"tools/conjuncts.tsv: bad row {l!r} (4 non-empty columns)"); continue
        key, src = tuple(c[:3]), c[3]
        if key in seen:
            v.append(f"tools/conjuncts.tsv: {' / '.join(key)} listed twice"); continue
        seen.add(key)
        if key not in want:
            v.append(f"tools/conjuncts.tsv: {' / '.join(key)} is no conjunct of a citable or OPEN claim (stale row)")
            continue
        claim = key[0]
        cnt = count.setdefault(claim, {"checked": 0, "lemma": 0, "OPEN": 0, "ATTESTED": 0})
        m = re.fullmatch(r"(lemma|OPEN|ATTESTED):(\S+)", src)
        if m and m[1] == "lemma":
            if m[2] not in vocab:
                v.append(f"{claim}: conjunct {key[2]} (premise {key[1]}): lemma {m[2]} is not a Lean name in "
                         f"{VOCAB_NAMES}")
                continue
            cnt["lemma"] += 1
        elif m:
            cnt[m[1]] += 1
        elif src in P:
            if src not in req and not gated.get(src):
                v.append(f"{claim}: conjunct {key[2]} (premise {key[1]}): source {src} has no CHK/LIVE evidence (not "
                         f"in tools/evidence/check/required.txt, cited by no profile-required constraint)")
                continue
            cnt["checked"] += 1
        else:
            v.append(f"{claim}: conjunct {key[2]} (premise {key[1]}): source {src!r} is no premises.tsv id, "
                     f"lemma:<name>, OPEN:<id> or ATTESTED:<id>")
    for key in sorted(set(want) - seen):
        v.append(f"{key[0]}: conjunct {key[2]} of premise {key[1]} has no tools/conjuncts.tsv row (unmapped; "
                 f"trust_cover: {want[key] or 'no class'})")
    for key in sorted(want):
        if key[2] in cited:              # runtime-arch (B)1: a claim-cited bundle counted inside another bundle
            v.append(f"INFO {key[0]}: conjunct {key[2]} of premise {key[1]} is itself a premise a claim cites "
                     f"(bundle-in-bundle)")
    for key in sorted(stale):            # runtime-arch (C)b: a retired id still mentioned in a live bundle
        v.append(f"INFO {key[0]}: premise {key[1]} still mentions the retired id {key[2]} (stale mention)")
    for claim, n in sorted(count.items()):
        v.append(f"INFO {claim}: {sum(n.values())} conjuncts: {n['checked']} checked (CHK/LIVE), {n['lemma']} lemma, "
                 f"{n['OPEN']} OPEN, {n['ATTESTED']} ATTESTED (OPEN and ATTESTED are not checked)")
    return v


D2460_MAP = os.path.join("tools", "d2460-map.tsv")   # runtime-arch's D2460 RunTrust field map, vendored verbatim
BUNDLE_IDS = ("D-TRUSTV", "D-TRUSTVL")  # Historical D2460 bundles, retired under D2776.
# D2479. The projection paths come from the same environment as C-claim. Inherited
# fields have one coverage row, on the parent. The other D2460 labels describe
# concepts, not projections of the four structures. Do not silently extend that set.

COVER_STATUS = {"direct-covered": "direct", "support-only": "support-only", "pending-only": "pending-only", "GAP": "GAP"}


def c_bridge(root, mods):
    """K6 C-bridge (Doug D2464; ratified D2589, release check): a plain COVERAGE REPORT of clause attribution, never a
    failure (Doug D2589: no ratchet). For each (program, target) of tools/programs/<program>/coverage.tsv it prints
    the computed relation (direct-covered -> direct, support-only, pending-only, GAP) next to the expected value
    of tools/bridge-clauses.tsv when that table has a row, and per-program totals. Every line is INFO."""
    import glob
    out = []
    ov = str(owner_view(root))
    table = {}
    bp = os.path.join(ov, "tools", "bridge-clauses.tsv")
    if os.path.exists(bp):
        for l in open(bp, encoding="utf-8").read().splitlines()[1:]:
            c = l.split("\t")
            if len(c) >= 3:
                table[(c[0], c[1])] = c[2]
    comp = {}
    for cp in sorted(glob.glob(os.path.join(ov, "tools", "programs", "*", "coverage.tsv"))):
        cl = open(cp, encoding="utf-8").read().splitlines()
        hdr = cl[0].split("\t") if cl else []
        if not {"program", "target", "status"} <= set(hdr):
            out.append(f"INFO {os.path.relpath(cp, ov)}: header lacks program/target/status (not reported)"); continue
        ip, it, ist = hdr.index("program"), hdr.index("target"), hdr.index("status")
        for l in cl[1:]:
            c = l.split("\t")
            if len(c) == len(hdr):
                comp[(c[ip], c[it])] = COVER_STATUS.get(c[ist], c[ist])
    totals = {}
    for key in sorted(set(comp) | set(table)):
        got, exp = comp.get(key, "OPEN"), table.get(key, "-")
        totals.setdefault(key[0], {}).setdefault(got, 0)
        totals[key[0]][got] += 1
        out.append(f"INFO {key[0]}\t{key[1]}\t{got}\t(expected {exp})")
    for prog, d in sorted(totals.items()):
        out.append(f"INFO {prog}: {sum(d.values())} targets: " + ", ".join(f"{n} {k}" for k, n in sorted(d.items())))
    if not out:
        out.append("INFO no tools/programs/*/coverage.tsv: nothing to report")
    return out


# tools/witness-tiers.tsv (boss D2498, Doug): the tier of a package witness a card proof may cite as an input (a
# callee summary's joint witness), one row per witness constant:
#   summary         the cited summary (e.g. C1 Push)
#   witness_const   the witness theorem's full Lean name
#   package         the lake package that holds it (IsaWitness)
#   witness_commit  the package MAIN commit that added the witness (hex, >= 9). It must be in the pinned package's
#                   history: a branch tip that reached main as a squash is not an ancestor (boss D2503)
#   tbi0            the TCR_EL2.TBI0 value the witness state carries (0 | 1)
#   tier            T3 (a joint synthesized witness on a realistic state) | nonrealistic
#   ruling          the tools/rulings.tsv id (by Doug) that set the tier
#   note            free text
# A T3 row needs tbi0 = 1 (D2498: the old TBI0=0 witnesses keep the nonrealistic label) and a Doug ruling. A row
# whose witness_commit the pinned package (lake-manifest.json rev) does not contain FAILs (boss D2503: no waiting
# state; record a tier only once the repin that brings it is in the tree). A citing claim still needs its own
# ladder evidence (C-fidelity).
WTIER_COLS = ["summary", "witness_const", "package", "witness_commit", "tbi0", "tier", "ruling", "note"]


def witness_tiers(root):
    """(findings, {witness_const: tier}) for the rows that count (see WTIER_COLS)."""
    v, counts = [], {}
    p = os.path.join(owner_view(root), "tools", "witness-tiers.tsv")
    if not os.path.isfile(p):
        return v, counts
    try:
        rows = read_table(owner_view(root), os.path.join("tools", "witness-tiers.tsv"), WTIER_COLS)
        man = read_json(os.path.join(root, "lake-manifest.json"))
    except (OSError, ValueError) as e:
        return [f"tools/witness-tiers.tsv: cannot read its inputs: {e}"], counts
    pins = {x.get("name"): x.get("rev") for x in man.get("packages", [])}
    rul = {}
    for l in open(os.path.join(owner_view(root), "tools", "rulings.tsv"), encoding="utf-8").read().splitlines()[1:]:
        c = l.split("\t")
        if len(c) >= 5:
            rul[c[0]] = c[1]
    seen = set()
    for summ, const, pkg, wc, tbi0, tier, rid, _note in rows:
        where = f"tools/witness-tiers.tsv: {const}"
        if const in seen:
            v.append(f"{where}: listed twice"); continue
        seen.add(const)
        if tier not in ("T3", "nonrealistic"):
            v.append(f"{where}: tier {tier!r} is not T3 or nonrealistic"); continue
        if tbi0 not in ("0", "1"):
            v.append(f"{where}: tbi0 {tbi0!r} is not 0 or 1"); continue
        if tier == "T3" and tbi0 != "1":
            v.append(f"{where}: tier T3 needs a TBI0=1 witness state (D2498: TBI0=0 witnesses are nonrealistic)")
            continue
        if rul.get(rid) != "Doug":
            v.append(f"{where}: ruling {rid} is not a tools/rulings.tsv row by Doug"); continue
        if not re.fullmatch(r"[0-9a-f]{9,40}", wc):
            v.append(f"{where}: witness_commit {wc!r} is not a commit hash"); continue
        rev = pins.get(pkg)
        if not rev:
            v.append(f"{where}: package {pkg} is not in lake-manifest.json"); continue
        r = subprocess.run(["git", "-C", os.path.join(root, ".lake", "packages", pkg), "merge-base", "--is-ancestor",
                            wc, rev], capture_output=True, text=True)
        if r.returncode == 0:
            counts[const] = tier
        elif r.returncode == 1 or "not a valid" in r.stderr.lower():
            v.append(f"{where}: witness_commit {wc[:12]} is not in the pinned {pkg} {rev[:12]} history (a branch tip "
                     f"squashed into main is not an ancestor: name the main commit that added the witness; boss D2503)")
        else:
            v.append(f"{where}: cannot tell whether the pinned {pkg} {rev[:9]} contains {wc[:9]} "
                     f"({r.stderr.strip()[:120]})")
    return v, counts


def c_wkind(root, mods):
    return witness_kinds(root, ladder_check(root)[1])


def witness_kinds(root, cur):
    """C-wkind (Doug D2464 K1, ratified D2589, release check; supersedes D2305's claim-level 'recorded or replay only'):
    every claims.tsv row's wkind is joint, recorded or replay when it names a witness, `-` when it does not. A
    joint witness (T3: synthesized, all hypothesis fields together) needs the claim's ladder row to be current
    (C-fidelity clean for that claim). tools/witness-tiers.tsv (boss D2498) is validated here too: the tier of
    each package witness a card proof may cite as an input."""
    v = list(witness_tiers(root)[0])
    try:
        claims = read_tsv(os.path.join(owner_view(root), "tools", "claims.tsv"), CLAIMS_COLS)
    except (OSError, ValueError) as e:
        return [f"C-wkind: {e}"]
    for c in claims:
        thm, st, wit, wk = c[0], c[5], c[6], c[8]
        if wit == "-":
            if wk != "-":
                v.append(f"{thm}: wkind {wk} but the claim names no witness (write -)")
            continue
        if wk not in WKINDS:
            v.append(f"{thm}: wkind {wk!r} is not joint, recorded or replay (D2464)")
        elif wk == "joint" and (citable_status(st) or st == "OPEN") and not cur.get(thm):
            v.append(f"{thm}: wkind joint needs a current tools/ladder.tsv row (see C-fidelity: a valid T1 "
                     f"stamp; Doug D2485: no pending class)")
    return v


# C-release (Doug D2467 versioned releases, sve-v V3; design note d2454-versioned-releases.md §7): consumer tag pinning.
RELEASE_TAG = re.compile(r"v[0-9]+\.[0-9]+(\.[0-9]+)?")


def c_release(root, mods):
    """C-release (Doug D2467): every row of tools/release.tsv (package, tag, rev; locked) pins a git package to a
    QUALIFIED, IMMUTABLE release: (1) the package's lake-manifest.json rev and inputRev and its lakefile.toml
    [[require]] rev all equal the row's rev; (2) if the package repository (the manifest url) has refs/tags/<tag>,
    it peels to exactly that rev (tags v* are immutable there: launch-1's tag-protect hook, D2467 P1). A tag that this
    copy of the package does not have is an INFO line, not a failure (Doug D4616: the commit is the pin); then no
    qualification is shown here, and a tag that was not fetched stays unseen;
    (3) an existing tag is ANNOTATED and its message (release_cut.py's) has exactly one `rev: <rev>` line equal to the
    row and exactly one PASS `osw_qual:` and `phasec_qual:` line each (reviewer-2 M1/M2: the immutable tag is the
    authority, not a writable registry file or an environment override). IsaWitness must have a row once tools/release.tsv
    exists, and the file must be locked (its tools/lock.tsv row); a tree without tools/release.tsv is a pre-release tree (INFO: pinned by rev only), and G-lock keeps a
    locked release.tsv from being dropped."""
    rp = os.path.join(root, "tools", "release.tsv")
    if not os.path.exists(rp):
        if os.path.exists(os.path.join(owner_view(root), "tools", "claim-deploy.tsv")):
            return ["missing tools/release.tsv for deployment anchors"]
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
    seen, missing, away = set(), lacking(root), set()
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
        if pkg in missing and not os.path.isabs(url):       # The pins above are compared all the same.
            away.add(pkg)
            continue
        tag_repo = url if os.path.isabs(url) else os.path.join(root, ".lake", "packages", pkg)
        try:
            has_tag = deployment(root)["tagged"](tag_repo, tag)
        except ValueError as e:
            v.append(f"{pkg}: {e}")
            continue
        if not has_tag:
            info.append(f"INFO {pkg} is pinned to commit {rev[:11]}. This copy of the package has no tag {tag}. That is no error, but without the tag this check can't show that the release passed its tests")
            continue
        t = subprocess.run(["git", "-C", tag_repo, "rev-parse", "--verify", "-q", f"refs/tags/{tag}^{{commit}}"],
                           capture_output=True, text=True)
        if t.returncode or t.stdout.strip() != rev:
            v.append(f"{pkg}: tag {tag} in {tag_repo} " + (f"peels to {t.stdout.strip()[:11]}, not {rev[:11]}"
                     if t.returncode == 0 else "cannot be read"))
            continue
        # reviewer-2 M2: the qualification is read from the IMMUTABLE ANNOTATED TAG (launch-1's release_cut.py writes
        # "rev: <40hex>", "osw_qual: PASS:<log>", "phasec_qual: PASS:<log>" lines; M1: a cell is PASS iff the part
        # before the first ':' is PASS), never from a writable file or an environment override.
        k = subprocess.run(["git", "-C", tag_repo, "cat-file", "-t", f"refs/tags/{tag}"], capture_output=True, text=True)
        if k.stdout.strip() != "tag":
            v.append(f"{pkg}: tag {tag} is not an annotated tag ({k.stdout.strip() or 'unreadable'}): a release is cut "
                     "by release_cut.py as an annotated tag carrying its qualification")
            continue
        body = subprocess.run(["git", "-C", tag_repo, "cat-file", "tag", f"refs/tags/{tag}"], capture_output=True,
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
    if "OSWitness" in missing:
        away.add("OSWitness")
    else:
        deployment(root)["verify"](root)
    if away:
        v.append(NOT_RUN + "this check needs " + ". It also needs ".join(missing[p] for p in DEPS if p in away))
    if "IsaWitness" not in seen:
        v.append("tools/release.tsv has no IsaWitness row (once the file exists, IsaWitness must pin a release)")
    return info + v


# ---------------------------------------------------------------- C-level (D2461 P10; Doug D2487)
DEPLOY_LEVELS = ("chip", "os-deployment")
PROGRAM_SCOPED_KINDS = ("launcher", "program-gate")
HALF_RE = re.compile(r"osw:hosts/gb10/premises\.tsv#([A-Za-z0-9][A-Za-z0-9-]*)")
FACTS_RE = re.compile(r"@facts:([A-Z][A-Za-z0-9]*)\.")


def c_level(root, mods):
    """C-level (D2461 note §3, Doug D2487 enforcing): the premise levels keep deployment facts and program facts
    apart. tools/premises.tsv rows carry a level (model|chip|os-deployment|program|retiring); a program set row
    (tools/programs/<p>/premises.tsv, level program) is the program HALF of a split deployment row when its tie
    names osw:hosts/gb10/premises.tsv#<ID>. Rules, all FAIL:
     L1 every premises.tsv level is valid, and a half names an existing premises.tsv row whose level is chip or
        os-deployment (a split is across levels: a deployment half and a program half).
     L2 a chip/os-deployment row whose statement names a program fact (@facts:<Program>.) has a program half.
     L3 the library of deployment constraints stays program-generic: only a composite entry of kind
        'launcher' or 'program-gate' (PROGRAM_SCOPED_KINDS) may cite (column row) a program-level row, and a
        'program-gate' entry MUST cite a program set row (runtime-arch/ct-m3; kind approved by boss D2493 (Doug): a gate check of one
        program's process or image; the registry keeps it to that program's deploy profile).
     L4 no program set row has the id of a chip/os-deployment premises.tsv row (no deployment fact in a set);
        a set row's own level must be program (program_premises).
     L5 every chip/os-deployment row still in premises.tsv is in the library (a library.tsv entry cites it)
        or is the deployment half of a split: otherwise it is a deployment fact outside the library.
     L6 (reviewer-2 MED-1; model pins are LAWS) a model row names no program fact (@facts:<Program>.) and no
        program set row has its id (a half that names it already fails L1).
    Rows at the retiring level (historically D-TRUSTV/L) are exempt from L2-L6 until removal. L1 still
    checks their level.
    After D2461 P8 the registry's row column names the premises.tsv row an entry backs, so the note's
    prototype reading of L5 (a cited row is a DUPLICATE) no longer applies. A tree without a level column
    (pre-D2461) has nothing to check."""
    t = os.path.join(root, "tools")
    pp = os.path.join(owner_view(root), "tools", "premises.tsv")
    if not os.path.isfile(pp):
        return []
    head = open(pp, encoding="utf-8").readline().rstrip("\n").split("\t")
    if "level" not in head:
        return ["INFO tools/premises.tsv has no level column (pre-D2461): C-level has nothing to check"]
    li, si = head.index("level"), head.index("statement")
    prem = {r[0]: r for r in premise_table(root)}
    sets = program_premises(root)
    v = []
    tie_col = {}    # reviewer-2 LOW-1: each set's tie column by its header name, not a fixed index
    for prog in {p for p, _ in sets.values()}:
        sh = open(os.path.join(owner_view(root), "tools", "programs", prog, "premises.tsv"), encoding="utf-8").readline().rstrip("\n").split("\t")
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
            v.append(f"L1 {', '.join(sids)}: tie names osw:hosts/gb10/premises.tsv#{x}, which is not a premises.tsv row")
        elif prem[x][li] not in DEPLOY_LEVELS:
            v.append(f"L1 {', '.join(sids)}: a program half of {x}, whose level {prem[x][li]!r} is not chip or "
                     "os-deployment (a split is across levels)")
    for pid, r in prem.items():
        facts = sorted(set(FACTS_RE.findall(r[si])))
        if r[li] in DEPLOY_LEVELS and facts and pid not in halves:
            v.append(f"L2 {pid}: {r[li]} row names program facts {facts} and has no program half "
                     "(a set row whose tie names osw:hosts/gb10/premises.tsv#" + pid + ")")
    ch = "id kind generic grades instances row status tier satisfier".split()
    cons = [dict(zip(ch, c)) for c in deployment(root)["composite"](root)[0]]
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
            v.append(f"L5 {pid}: {r[li]} fact outside the library (no library.tsv entry cites it and it is "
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


# ---------------------------------------------------------------- C-ctkernel (D2902/D2904/D2917)

def c_ctkernel(root, mods):
    """C-ctkernel (D2902/D2904/D2917): build every program CT kernel (CertiFFI/Programs/*/ct_kernel/)
    with the pinned clang recipe into a never-tracked temp dir, reject tracked build/listing artifacts,
    and run the fail-closed D2904 narrow DIT + branch + stack listing check."""
    import json, shutil, tempfile
    tool_dir = os.path.join(root, "tools", "ct_kernel")
    builder = os.path.join(tool_dir, "ct_kernel_build.py")
    checker = os.path.join(tool_dir, "ct_listing_check.py")
    dit_tsv = os.path.join(tool_dir, "dit-narrow-signed-d2892.tsv")
    for req in (builder, checker, dit_tsv):
        if not os.path.isfile(req):
            return [f"C-ctkernel: missing required tool file {os.path.relpath(req, root)}"]
    prog_root = os.path.join(root, "CertiFFI", "Programs")
    kernels = []
    if os.path.isdir(prog_root):
        for prog in sorted(os.listdir(prog_root)):
            kdir = os.path.join(prog_root, prog, "ct_kernel")
            if os.path.isfile(os.path.join(kdir, "ct_kernel.h")):
                kernels.append((prog, kdir))
    if not kernels:
        return ["C-ctkernel: no CertiFFI/Programs/*/ct_kernel/ct_kernel.h found"]
    v = []
    infos = []
    for prog, kdir in kernels:
        for fn in sorted(os.listdir(kdir)):
            if fn.endswith((".o", ".a")) or fn in ("listings.json", "listings.txt"):
                v.append(f"C-ctkernel ({prog}): generated artifact must never be tracked: {fn}")
        tmp = tempfile.mkdtemp(prefix="phasec-ctkernel-")
        try:
            rb = subprocess.run(
                [sys.executable, "-I", builder, "--src-dir", kdir, "--out-dir", tmp],
                capture_output=True, text=True, timeout=120,
            )
            if rb.returncode != 0:
                msg = (rb.stderr or rb.stdout).strip()[:400]
                v.append(f"C-ctkernel ({prog}): build failed (rc {rb.returncode}): {msg}")
                continue
            rc = subprocess.run(
                [sys.executable, "-I", checker,
                 "--listings", os.path.join(tmp, "listings.json"),
                 "--dit-table", dit_tsv,
                 "--archive", os.path.join(tmp, "libct_kernel.a")],
                capture_output=True, text=True, timeout=60,
            )
            try:
                data = json.loads(rc.stdout)
            except Exception as exc:
                v.append(f"C-ctkernel ({prog}): invalid checker JSON (rc {rc.returncode}): {exc}")
                continue
            if rc.returncode != 0 or data.get("verdict") != "PASS" or data.get("finding_count", -1) != 0:
                fc = data.get("finding_count")
                fl = str(data.get("findings", []))[:400]
                v.append(f"C-ctkernel ({prog}): listing check FAIL (findings={fc}): {fl}")
            else:
                nf = data.get("functions_checked")
                nw = data.get("words_checked")
                ms = data.get("max_stack_bytes")
                sl = data.get("stack_limit_bytes")
                infos.append(f"INFO C-ctkernel ({prog}): {nf} fns, {nw} words, max_stack {ms}/{sl} B, 0 findings")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)
    return infos + v


# ---------------------------------------------------------------- C-tactic (Doug D2957, D2958)

TACTIC_SCAN_WORDS = ("bv_decide", "native_decide", "ofReduceBool", "skipKernelTC")
TACTIC_SCAN_RE = re.compile(r"(?<![\w'])(bv_decide|native_decide|ofReduceBool|skipKernelTC)(?![\w'!?])")
_TACTIC_IDENT_CH = re.compile(r"[\w'.]")
_TACTIC_CHAR_RE = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|u\{[0-9a-fA-F]+\}|.)|[^\\'\n])'")
_TACTIC_RAW_STR_RE = re.compile(r'r(#*)"')
_TACTIC_HUNK_RE = re.compile(r"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@", re.M)


def scan_lean_banned_tactics(src):
    """Map 1-based line number -> list of banned tactic/axiom tokens in live Lean code.

    Strips `--` line comments, nested `/- ... -/` block/doc comments, char literals, raw strings
    `r#"..."#`, and string literals `"..."`, while still scanning `{...}` code expressions inside
    interpolated strings (`s!"..."`, `m!"..."`, `f!"..."`). Escaped identifiers `«bv_decide»`
    remain visible to `TACTIC_SCAN_RE`.
    """
    if not any(w in src for w in TACTIC_SCAN_WORDS):
        return {}
    hits = {}
    i, n, line, depth = 0, len(src), 1, 0
    buf = []
    interp_braces = []
    in_str = False
    str_interp = False

    def flush(ln):
        if buf:
            toks = [m.group(1) for m in TACTIC_SCAN_RE.finditer("".join(buf))]
            if toks:
                hits.setdefault(ln, []).extend(toks)
            buf.clear()

    while i < n:
        c = src[i]
        if in_str:
            if c == "\\" and i + 1 < n:
                if src[i + 1] == "\n":
                    flush(line); line += 1
                i += 2
                continue
            if str_interp and c == "{":
                if i + 1 < n and src[i + 1] == "{":
                    i += 2
                    continue
                interp_braces.append(0)
                in_str = False
                buf.append(" ")
                i += 1
                continue
            if c == '"':
                in_str = False
                str_interp = False
                buf.append(" ")
                i += 1
                continue
            if c == "\n":
                flush(line); line += 1
            i += 1
            continue
        if depth:
            if src.startswith("/-", i):
                depth += 1; i += 2; continue
            if src.startswith("-/", i):
                depth -= 1; i += 2; continue
            if c == "\n":
                flush(line); line += 1
            i += 1
            continue
        if src.startswith("/-", i):
            depth = 1; buf.append(" "); i += 2; continue
        if src.startswith("--", i):
            j = src.find("\n", i)
            if j < 0:
                break
            flush(line); line += 1; i = j + 1; continue
        if c == "'" and (i == 0 or not _TACTIC_IDENT_CH.match(src[i - 1])):
            m = _TACTIC_CHAR_RE.match(src, i)
            if m:
                buf.append(" "); i = m.end(); continue
        if c == "r" and (i == 0 or not _TACTIC_IDENT_CH.match(src[i - 1])):
            m = _TACTIC_RAW_STR_RE.match(src, i)
            if m:
                close = '"' + m.group(1)
                j = src.find(close, m.end())
                end = n if j < 0 else j + len(close)
                nl = src.count("\n", i, end)
                if nl:
                    flush(line); line += nl
                else:
                    buf.append(" ")
                i = end; continue
        if c == '"':
            in_str = True
            str_interp = (i > 0 and src[i - 1] == "!")
            buf.append(" ")
            i += 1
            continue
        if interp_braces:
            if c == "{":
                interp_braces[-1] += 1
                buf.append(c); i += 1; continue
            if c == "}":
                if interp_braces[-1] > 0:
                    interp_braces[-1] -= 1
                    buf.append(c); i += 1; continue
                interp_braces.pop()
                in_str = True
                str_interp = True
                buf.append(" "); i += 1; continue
        if c == "\n":
            flush(line); line += 1; i += 1; continue
        buf.append(c); i += 1
    flush(line)
    return hits


def _tactic_diff_old_line(hunks, new_ln):
    """Map a 1-based line number in the new file to its 1-based line in base, or None if added/changed."""
    old_cur, new_cur = 1, 1
    for old_s, old_c, new_s, new_c in hunks:
        if new_c == 0:
            if new_ln <= new_s:
                return old_cur + (new_ln - new_cur)
            new_cur = new_s + 1
            old_cur = old_s + old_c
        else:
            if new_ln < new_s:
                return old_cur + (new_ln - new_cur)
            if new_ln < new_s + new_c:
                return None
            new_cur = new_s + new_c
            old_cur = (old_s + 1) if old_c == 0 else (old_s + old_c)
    return old_cur + (new_ln - new_cur)


def _tactic_parse_hunks(diff_text):
    out = []
    for m in _TACTIC_HUNK_RE.finditer(diff_text):
        old_s = int(m.group(1))
        old_c = 1 if m.group(2) is None else int(m.group(2))
        new_s = int(m.group(3))
        new_c = 1 if m.group(4) is None else int(m.group(4))
        out.append((old_s, old_c, new_s, new_c))
    return out


def c_tactic(root, mods):
    """C-tactic (Doug D2957, D2958): reject `bv_decide`, `native_decide`, `ofReduceBool`, and `skipKernelTC`
    (bare or `Lean.`-qualified) in new/changed `.lean` code outside comments and string/char
    literals (also catching lines unmasked from comments/strings and `{...}` inside interpolated
    strings). No path-based test-file exemptions: banned-name lists in Lean string literals and
    Python harnesses pass naturally, while executable Lean test code is checked identically."""
    v = []
    base = default_base(root)
    is_git = subprocess.run(["git", "-C", root, "rev-parse", "--is-inside-work-tree"],
                            capture_output=True, text=True).returncode == 0
    if not is_git:
        if ARGS.base:
            return [f"C-tactic: --base {ARGS.base!r} given, but {root} is not a git worktree"]
        for d, ds, fs in os.walk(root):
            ds[:] = sorted(x for x in ds if x not in (".git", ".lake", "__pycache__"))
            for f in sorted(fs):
                if not f.endswith(".lean"):
                    continue
                full = os.path.join(d, f)
                rel = os.path.relpath(full, root)
                src = open(full, "rb").read().decode("utf-8", "replace")
                hits = scan_lean_banned_tactics(src)
                shown = 0
                for ln, toks in sorted(hits.items()):
                    for tok in toks:
                        if shown < 10:
                            v.append(f"{rel}:{ln}: banned token {tok} in Lean code")
                        shown += 1
                if shown > 10:
                    v.append(f"{rel}: {shown - 10} more banned tactic/axiom hits")
        return v

    chk = subprocess.run(["git", "-C", root, "rev-parse", "--verify", "-q", f"{base}^{{commit}}"],
                         capture_output=True, text=True)
    if chk.returncode != 0:
        return [f"C-tactic: cannot resolve base commit {base!r}"]
    base_sha = chk.stdout.strip()

    ns = subprocess.run(["git", "-C", root, "diff", "--name-status", "--no-renames", "-z",
                         base_sha, "--", "*.lean"], capture_output=True)
    if ns.returncode != 0:
        return [f"C-tactic: git diff failed: {ns.stderr.decode('utf-8', 'replace').strip()[:200]}"]
    toks_z = [x.decode("utf-8", "replace") for x in ns.stdout.split(b"\0") if x]
    pairs = list(zip(toks_z[0::2], toks_z[1::2]))

    untr = subprocess.run(["git", "-C", root, "ls-files", "--others", "--exclude-standard", "-z",
                           "--", "*.lean"], capture_output=True)
    if untr.returncode != 0:
        return [f"C-tactic: git ls-files failed: {untr.stderr.decode('utf-8', 'replace').strip()[:200]}"]
    untracked = [x.decode("utf-8", "replace") for x in untr.stdout.split(b"\0") if x]

    seen = set()
    candidates = []
    for st, rel in pairs:
        if rel.startswith(".lake/") or st[0] not in "AMT":
            continue
        seen.add(rel)
        candidates.append((st[0], rel))
    for rel in sorted(untracked):
        if rel.startswith(".lake/") or rel in seen:
            continue
        candidates.append(("A", rel))

    for st, rel in candidates:
        full = os.path.join(root, rel)
        if not os.path.isfile(full):
            continue
        new_src = open(full, "rb").read().decode("utf-8", "replace")
        new_hits = scan_lean_banned_tactics(new_src)
        if not new_hits:
            continue
        file_bad = []
        if st == "A":
            for ln, toks in sorted(new_hits.items()):
                for tok in toks:
                    file_bad.append(f"{rel}:{ln}: banned token {tok} in added Lean code")
        else:
            old_r = subprocess.run(["git", "-C", root, "cat-file", "blob", f"{base_sha}:{rel}"],
                                   capture_output=True)
            if old_r.returncode != 0:
                old_hits = {}
                hunks = None
            else:
                old_hits = scan_lean_banned_tactics(old_r.stdout.decode("utf-8", "replace"))
                dr = subprocess.run(["git", "-C", root, "diff", "-U0", "--no-color", "--no-ext-diff",
                                     base_sha, "--", rel], capture_output=True, text=True)
                if dr.returncode != 0:
                    return [f"C-tactic: git diff failed for {rel}"]
                hunks = _tactic_parse_hunks(dr.stdout)
            for ln, toks in sorted(new_hits.items()):
                old_ln = None if hunks is None else _tactic_diff_old_line(hunks, ln)
                if old_ln is None:
                    for tok in toks:
                        file_bad.append(f"{rel}:{ln}: banned token {tok} in changed Lean code")
                else:
                    old_cnt = collections.Counter(old_hits.get(old_ln, ()))
                    for tok in toks:
                        if old_cnt[tok] > 0:
                            old_cnt[tok] -= 1
                        else:
                            file_bad.append(f"{rel}:{ln}: banned token {tok} newly exposed in Lean code")
        v.extend(file_bad[:10])
        if len(file_bad) > 10:
            v.append(f"{rel}: {len(file_bad) - 10} more banned tactic/axiom hits")
    return v


# ---------------------------------------------------------------- C-tests

# Script tests that start Lean (five) or read a linked package (fidelity, ruling). C-tests does not run them; it names them on every run.
TESTS_NOT_RUN = tuple(f"tools/test-{n}.py" for n in ("card-aux", "card-selector", "conditional", "fidelity", "image-closure",
                                                   "ret-closure", "ruling"))
TESTS_EXTRA = ("tools/ct_kernel/ct_listing_check_test.py",)     # a test by another name
TEST_SECONDS = 900                                              # for one file, with room for a loaded machine
# Files in which every test skips itself without a built library. A new one is red: a file must not go silent unseen.
TESTS_ALL_SKIPPED = tuple(f"tools/walk_gen/safety/test_{n}.py" for n in ("accept", "accept_struct", "notes_compiled", "struct_claim"))
SKIP_REASON = re.compile(r"build CertiFFI\.[\w.]+ first|needs Lean|no output file")      # any other reason is red


def tool_tests(files):
    """The Python test files of tools/: tools/**/test_*.py (unittest) and tools/**/test-*.py (scripts)."""
    return sorted(f for f in files if f in TESTS_EXTRA or re.fullmatch(r"tools/(?:.*/)?test[_-][^/]*\.py", f))


def unittest_result(out):
    """(what is wrong or None, tests run, {reason: tests skipped}) from the output of `unittest -v` with exit code 0."""
    last = next((l for l in reversed(out.splitlines()) if l.strip()), "no output")
    ran = re.search(r"^Ran (\d+) tests? in ", out, re.M)
    if not ran or not re.match(r"OK\b", last):          # an early exit with code 0 is no pass
        return f"exit code 0, but no result of unittest: {last[:200]}", 0, {}
    if int(ran[1]) == 0:                                # code 5 only since Python 3.12
        return "runs no test", 0, {}
    why = collections.Counter(re.findall(r"\.\.\. skipped ['\"](.*)['\"]$", out, re.M))
    told = re.search(r"skipped=(\d+)", last)
    if sum(why.values()) != (int(told[1]) if told else 0):
        return f"skipped tests without a reason that can be read: {last[:200]}", 0, {}
    other = [w for w in why if not SKIP_REASON.fullmatch(w)]
    return f"skipped for a reason that is not in SKIP_REASON: {other[0]}" if other else None, int(ran[1]), why


def run_test_file(tree, rel):
    """(what is wrong or None, tests run, {reason: tests skipped}) of one test file, in a process group of its own."""
    import signal
    unit = os.path.basename(rel).startswith("test_")
    # The tests of walk_gen name their package walk_gen, all others start from the root of the tree.
    top = "tools" if rel.startswith("tools/walk_gen/") else ""
    name = os.path.relpath(rel, top or ".")[:-3].replace("/", ".")
    cmd = [sys.executable, "-B"] + (["-m", "unittest", "-v", name] if unit else [rel])
    # No Lean and no lake on this PATH: a test that needs them skips itself.
    env = {k: os.environ[k] for k in ("HOME", "TMPDIR") if k in os.environ}
    env.update(PATH="/usr/bin:/bin", LC_ALL="C.UTF-8", PYTHONDONTWRITEBYTECODE="1", PYTHONPATH=os.path.join(tree, top))
    r = subprocess.Popen(cmd, cwd=tree, env=env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, start_new_session=True)
    try:
        out = r.communicate(timeout=TEST_SECONDS)[0].decode("utf-8", "replace")
    except subprocess.TimeoutExpired:
        os.killpg(r.pid, signal.SIGKILL)
        r.communicate()
        return f"no end after {TEST_SECONDS} s", 0, {}
    last = next((l for l in reversed(out.splitlines()) if l.strip()), "no output")
    if r.returncode:
        named = re.findall(r"^(?:ERROR|FAIL): (\S+)", out, re.M)
        return f"exit code {r.returncode}: {', '.join(named[:5]) or last[:200]}", 0, {}
    if unit:
        return unittest_result(out)
    return None if out.strip() else "exit code 0, but no output", 0, {}     # each script says at its end what it checked


def c_tests(root, mods):
    """Every Python test file of tools/ passes, each in its own process, in a copy of the tracked files outside
    the land tree. The copy has no .lake, so no built library and no packages. NOT SHOWN: the tests that skip
    themselves there, the scripts of TESTS_NOT_RUN, whether a script that ends well has tested anything, the tests
    under CertiFFI/Programs, and tools/test-hook-*.sh."""
    import tempfile
    from concurrent.futures import ThreadPoolExecutor
    r = subprocess.run(["git", "-C", root, "ls-files", "-z"], capture_output=True)
    if r.returncode:
        return [f"C-tests: git ls-files failed: {r.stderr.decode('utf-8', 'replace').strip()[:200]}"]
    files = [f for f in r.stdout.decode().split("\0") if f]
    tests = tool_tests(files)
    v = [f"{f}: listed in TESTS_NOT_RUN or TESTS_EXTRA, but not in the tree"
         for f in (*TESTS_NOT_RUN, *TESTS_EXTRA) if f not in files]
    v += [f"{f}: listed in TESTS_ALL_SKIPPED, but not run" for f in TESTS_ALL_SKIPPED if f not in tests or f in TESTS_NOT_RUN]
    run = [f for f in tests if f not in TESTS_NOT_RUN]
    if not run:
        return v + ["C-tests: no test files under tools/"]
    with tempfile.TemporaryDirectory(prefix="c-tests.") as tmp:
        tree = os.path.join(os.path.realpath(tmp), "tree")
        for f in files:
            to = os.path.join(tree, f)
            os.makedirs(os.path.dirname(to), exist_ok=True)
            shutil.copy2(os.path.join(root, f), to, follow_symlinks=False)
        cores = len(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else 1
        with ThreadPoolExecutor(min(4, cores)) as pool:
            found = list(pool.map(lambda f: run_test_file(tree, f), run))
    v += [f"{f}: {bad}" for f, (bad, _, _) in zip(run, found) if bad]
    skipped = sum((collections.Counter(w) for _, _, w in found), collections.Counter())
    count = f"{len(run)} test files, {sum(n for _, n, _ in found)} tests, {sum(skipped.values())} of them skipped"
    v.append((PART if skipped or TESTS_NOT_RUN else "INFO ") + count + f"; {len(TESTS_NOT_RUN)} scripts not run. "
             "They need Lean, a package or our own computer; there is nothing to do for you" * bool(skipped or TESTS_NOT_RUN))
    v += [f"INFO skipped {n}: {why}" for why, n in sorted(skipped.items(), key=lambda x: (-x[1], x[0]))]
    for f, (bad, n, w) in zip(run, found):
        silent = n > 0 and sum(w.values()) == n
        if silent:
            v.append(f"INFO every test skipped, shows nothing here: {f} ({n})")
        if not bad and silent != (f in TESTS_ALL_SKIPPED):
            v.append(f"{f}: " + ("every test skips itself, and the file is not in TESTS_ALL_SKIPPED" if silent
                                 else "is in TESTS_ALL_SKIPPED, but runs tests; drop the row"))
    v += [f"INFO script, green by its exit code and some output alone: {f}" for f in run if not os.path.basename(f).startswith("test_")]
    v += [f"INFO not run (needs Lean or a package): {f}" for f in TESTS_NOT_RUN]
    return v


GATES = [("G-dep", g_dep), ("C-layer", c_layer), ("C-importall", c_importall), ("C-card", c_card), ("C-below", c_below),
         ("C-generic", c_generic), ("C-thin", c_thin), ("C-split", c_split), ("C-claim", c_claim), ("C-fixture", c_fixture), ("G-exec", g_exec),
         ("C-time", c_time), ("G-ledger", g_ledger), ("G-lock", g_lock),
         ("C-srcpin", c_srcpin), ("C-flow", c_flow), ("C-gen", c_gen), ("C-const", c_const),
         ("C-regress", c_regress), ("C-regen", c_regen), ("C-constraint", c_constraint),
         ("C-evidence", c_evidence), ("C-release", c_release), ("C-level", c_level), ("C-ctkernel", c_ctkernel), ("C-tactic", c_tactic),
         ("C-tests", c_tests)]
# Doug D2589: release / claim-review checks. Not run on a land or master update; `gates.py --release` runs them
# (they block a release cut). C-bridge is a coverage report (INFO only).
RELEASE_GATES = [("C-imgbind", c_imgbind), ("C-wkind", c_wkind), ("C-fidelity", c_fidelity), ("C-cover", c_cover),
                 ("C-bridge", c_bridge)]


def needs(no_semantic):
    """What each land check can't judge without. Tried on 30 December 2026 by leaving out one thing at a time.
    Lake itself needs git to look at the packages. Without Lean's part, four checks still read the owners' records.
    C-release compares the pins without any package, and says itself which package it needs for the rest."""
    lean = () if no_semantic else ("git", "lake", "inputs", *DEPS)
    records = ("inputs",) if no_semantic else lean
    replay = ("git", "objdump", "clang", "inputs")
    return {
        "G-dep": ("git", *DEPS), "C-layer": (), "C-importall": DEPS,
        "C-card": lean, "C-below": lean or ("git",), "C-generic": records, "C-thin": lean,
        "C-split": lean, "C-claim": lean or ("git", "inputs", *DEPS), "C-fixture": lean, "G-exec": lean,
        "C-time": (), "G-ledger": records, "G-lock": ("git",),
        "C-srcpin": (), "C-flow": ("objdump", "inputs"), "C-gen": ("inputs",), "C-const": ("readelf", *replay),
        "C-regress": records, "C-regen": replay, "C-constraint": ("git", "inputs", *DEPS),
        "C-evidence": ("git", "objdump", "readelf", "inputs", *DEPS), "C-release": ("git",),
        "C-level": ("git", "inputs", *DEPS), "C-ctkernel": ("objdump", "readelf", "clang"), "C-tactic": ("git",),
        "C-tests": ("git",),
    }


def program(name):
    """Use the same binutils names here and in the ELF checks. A broken installation still gets tried."""
    names = (name,)
    if name in ("objdump", "readelf"):
        if os.environ.get(name.upper()):
            return os.environ[name.upper()]
        names = (name, "g" + name, "aarch64-linux-gnu-" + name, "llvm-" + name)
    for n in names:
        if path := shutil.which(n):
            return path
    if name == "lake" and os.path.lexists(os.path.expanduser("~/.elan/bin/lake")):
        return os.path.expanduser("~/.elan/bin/lake")
    # shutil.which skips broken links and files without execute permission.
    return next((n for n in names for d in os.get_exec_path() if os.path.lexists(os.path.join(d, n))), None)


def lacking(root):
    """What is absent altogether and how to get it. Let the checks judge damaged files and packages, and a package that
    lake-manifest.json does not name: no command brings that one, the repository has forgotten it."""
    try:
        with open(os.path.join(root, "lake-manifest.json"), encoding="utf-8") as f:
            named = {p["name"] for p in json.load(f)["packages"]}
    except (OSError, ValueError, KeyError, TypeError):
        named = set()
    inputs = os.environ.get("CF_REGEN_INPUTS") or os.path.join(
        os.path.expanduser(os.environ.get("CF_INPUTS_DIR", "~/.cache/certiffi-inputs")), "inputs.local")
    rows = [(n, f"the program {n}", program(n), how) for n, how in
            (("git", "Run sudo apt-get install git"), ("objdump", "Run sudo apt-get install binutils"),
             ("readelf", "Run sudo apt-get install binutils"), ("lake", "Install elan as docs/BUILDING.md says"))]
    rows.append(("clang", "the program clang", os.environ.get("CT_KERNEL_CLANG") or program("clang") or program("lake"),
                 "Install elan as docs/BUILDING.md says, Lean brings it"))
    rows.append(("inputs", "the downloaded files", os.path.lexists(inputs), "Run python3 tools/fetch-inputs.py"))
    rows.extend((p, f"the package {p}", os.path.lexists(os.path.join(root, ".lake", "packages", p)), "Run lake env true")
                for p in DEPS if p in named)
    return {key: f"{what}. {how}" for key, what, found, how in rows if not found}


ONLY_LEAN = ("C-split", "C-fixture", "G-exec", "G-ledger")      # with --no-semantic these judge nothing at all


def verdict(info, findings):
    """(OK, NOT RUN or FAILED; did an OK cover only a part?). One finding that is not NOT RUN makes it FAILED."""
    if any(not x.startswith(NOT_RUN) for x in findings):
        return "FAILED", False
    if findings:
        return "NOT RUN", False
    return "OK", any(x.startswith(PART) or "not run (--no-semantic" in x for x in info)


def last_line(count, missing=0, whole=True):
    """`whole`: every check was asked for, with its part that needs a build. Only then a result can be the best one."""
    ok, failed, waits, part, out = (count[k] for k in ("OK", "FAILED", "NOT RUN", "part", "LEFT OUT"))
    text = f"{ok + failed + waits + out} checks: {ok} OK"
    if failed or waits or out:
        text += f", {failed} failed" + (f", {waits} not run" if waits or not out else "") + (f", {out} left out" if out else "")
    text += "." + (f" {part} of the OK ran only in part." if part else "")
    if failed:
        text += " See FAILED and NOT RUN above." if waits else " See FAILED above."
    elif waits:
        more, only = waits - count["elsewhere"], ELSEWHERE + (": elsewhere this is the best result." if whole else ".")
        text += " Nothing was found wrong in what ran. " + (
            f"The one not run {only}" if not more else
            f"What the other {waits} look for is not checked. To run {more} of them, see above." if more < waits else
            f"What the other {waits} look for is not checked; see above what they need." if waits > 1 else
            "What the other one looks for is not checked; see above what it needs.")
    if missing:
        text += " See MISSING at the top for how to run the affected checks."
    return text


def main():
    ap = argparse.ArgumentParser(epilog="exit code: 0 all checks ran and are OK, 1 a check failed, 2 wrong arguments, "
                                        "3 none failed, but some could not run")
    ap.add_argument("--root", default=".")
    ap.add_argument("--only", help="run only these checks (comma-separated names)")
    ap.add_argument("--release", action="store_true", help="Doug D2589: run the release / claim-review checks "
                    "(C-imgbind, C-wkind, C-fidelity, C-cover, C-bridge) instead of the land checks")
    ap.add_argument("--no-semantic", action="store_true", help="tools/landcheck (Doug D2452) without a built "
                    "tree: the semantic parts become INFO lines; never used by the land hook")
    ap.add_argument("--build-log", help="the hook's lake build log (C-time)")
    ap.add_argument("--build-wall", type=float, help="the hook's build wall time in seconds (C-time)")
    ap.add_argument("--base", help="the land base commit (the hook's old master tip; default refs/heads/master): "
                    "C-claim's ruling guard compares WITNESS_EXEMPT_IDS and claim statuses against it")
    ap.add_argument("--write-below", action="store_true", help="drop the rows of tools/layer-leaks.tsv that no longer hold")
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
    gates = RELEASE_GATES if a.release else GATES
    if only and only - {n for n, _ in gates}:
        ap.error("--only: unknown check(s) " + ", ".join(sorted(only - {n for n, _ in gates}))
                 + ("" if a.release else " (release checks need --release)"))
    root = os.path.abspath(a.root)
    t0 = time.perf_counter()
    mods = parse(root)
    print(f"parse: {len(mods)} files {time.perf_counter() - t0:.4f} s")
    if a.write_below:
        write_below(root, mods)
        return
    if a.write_vocab:
        write_vocab(root, mods)
        return
    count, first, missing = collections.Counter(), {}, lacking(root)
    required = {} if a.release else needs(a.no_semantic)
    for key in missing:
        print("MISSING " + missing[key])
    if not mods:
        print(f"no {LIB} sources under {root}"); count["FAILED"] += 1
    for name, fn in gates:
        if only and name not in only:
            continue
        t = time.perf_counter()
        try:
            absent = [missing[k] for k in required.get(name, ()) if k in missing]
            if absent:
                v = [NOT_RUN + "this check needs " + ". It also needs ".join(absent)]
            else:
                v = fn(root, mods)
        except Exception as e:             # fail-closed
            if isinstance(e, ValueError) and str(e).startswith("wrong digest "):
                v = [f"{e}: this file is not the one we recorded. This check says nothing about the proofs. If it belongs to the "
                     "repository, git status shows whether you changed it; if it was downloaded, run python3 tools/fetch-inputs.py"]
            else:
                v = [f"check crashed: {type(e).__name__}: {e}"]
        info = [x for x in v if x.startswith("INFO ")]
        v = [x for x in v if not x.startswith("INFO ")]
        word, part = verdict(info, v)
        if a.no_semantic and word == "OK" and name in ONLY_LEAN:
            word, part, info = "LEFT OUT", False, ["INFO --no-semantic leaves this check out; it needs the compiled library"]
        count[word] += 1
        count["part"] += part
        count["missing"] += any(x.startswith(NOT_RUN) and how in x for x in v for how in missing.values())
        count["elsewhere"] += word == "NOT RUN" and all(ELSEWHERE in x for x in v)
        print(f"{name}: {word}{f', {len(v)} finding' + 's' * (len(v) > 1) + ',' if word == 'FAILED' else ''} {time.perf_counter() - t:.4f} s"
              + (", but it ran only in part" if part else ""))
        for x in info:
            print("  " + x)
        for x in v:                       # nine checks can wait for the same thing: say it once
            print("  " + (x if first.setdefault(x, name) == name or not x.startswith(NOT_RUN) else
                          f"{NOT_RUN}for the same reason as {first[x]}"))
    print(f"total {time.perf_counter() - t0:.4f} s")
    print(last_line(count, count["missing"], whole=not (only or a.no_semantic)))
    sys.exit(1 if count["FAILED"] else 3 if count["NOT RUN"] else 0)


if __name__ == "__main__":
    main()
