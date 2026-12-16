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

Not yet active (no waist): C-card. It lands, enforcing, in the commit that pins ProgramCardV1
(boss, D527 / D1716).
"""
import argparse, os, re, sys, time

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
    # transitive packages: pinned by a required package's own manifest, or a path inside one
    allowed = {}
    for n in reqs:
        sub = os.path.join(root, ".lake", "packages", n, "lake-manifest.json")
        if os.path.exists(sub):
            for p in read_json(sub).get("packages", []):
                allowed[p.get("name")] = (n, p)
    for n, p in pk.items():
        if n in reqs:
            continue
        if n not in allowed:
            v.append(f"manifest: package {n!r} is not required by CertiFFI or by a required package")
            continue
        owner, q = allowed[n]
        if p.get("type") == "git":
            if p.get("rev") != q.get("rev"):
                v.append(f"manifest: {n!r} at {p.get('rev')}, {owner} pins {q.get('rev')}")
        elif p.get("type") == "path":
            d = os.path.normpath(os.path.join(root, p.get("dir", "")))
            if not d.startswith(os.path.normpath(os.path.join(root, ".lake", "packages", owner)) + os.sep):
                v.append(f"manifest: path package {n!r} at {p.get('dir')} is outside {owner}")
        else:
            v.append(f"manifest: package {n!r} has type {p.get('type')!r}")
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



# ---------------------------------------------------------------- semantic checks (one Lean run)

STD3 = ("propext", "Classical.choice", "Quot.sound")
_SEM = {}


def semantic(root, mods):
    """Run tools/semantic.lean.in once over every built CertiFFI module; return
    (lines, error or None). Every local module must have its .olean (build first)."""
    key = root
    if key in _SEM:
        return _SEM[key]
    import shutil, subprocess, tempfile
    olean = lambda m: os.path.join(root, ".lake", "build", "lib", "lean", *m.split(".")) + ".olean"
    missing = [m.name for m in mods if not os.path.exists(olean(m.name))]
    if missing:
        _SEM[key] = ([], "no .olean for " + ", ".join(missing) + " (build first)")
        return _SEM[key]
    with open(os.path.join(root, "tools", "semantic.lean.in"), encoding="utf-8") as f:
        body = f.read()
    try:
        claims, premises = read_claims(root)
    except Exception as e:
        _SEM[key] = ([], f"cannot read the claim registry: {e}")
        return _SEM[key]
    rows = ", ".join('"' + p + '"' for p in premises)
    body += "".join(f"\n#phasec_claim {thm} {shape} [{rows}]\n" for thm, shape in claims)
    lake = shutil.which("lake") or os.path.expanduser("~/.elan/bin/lake")
    with tempfile.TemporaryDirectory(prefix="phasec-sem-") as td:   # nothing is written under root
        gen = os.path.join(td, "PhasecSemantic.lean")
        with open(gen, "w", encoding="utf-8") as f:
            f.write("import Lean\n" + "".join(f"import {m.name}\n" for m in mods) + body)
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
    if err is None:
        for thm, _ in claims:
            if not any(f"SEM CLAIM DONE {thm} " in l for l in out):
                err = f"C-claim check of {thm} did not complete"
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


NAME_RE = re.compile(r"^[A-Za-z_][\w'.]*$")


def read_claims(root):
    """tools/claims.tsv: theorem, statement (the head constant of its conclusion), program, note.
    tools/premises.tsv: parameter (a v1Deploy PROPOSITION parameter name), constant, ledger, decision.
    Both hash-locked by G-lock."""
    claims = read_tsv(os.path.join(root, "tools", "claims.tsv"), 4)
    prem = read_tsv(os.path.join(root, "tools", "premises.tsv"), 4)
    for thm, shape, _, _ in claims:
        if not NAME_RE.match(thm) or not NAME_RE.match(shape):
            raise ValueError(f"claims.tsv: bad name in {thm!r} / {shape!r}")
    for par, const, _, _ in prem:
        if not re.fullmatch(r"[A-Za-z_]\w*", par) or const != "OSWitness.Deploy.v1Deploy":
            raise ValueError(f"premises.tsv: bad row for {par!r} ({const})")
    return [(c[0], c[1]) for c in claims], [p[0] for p in prem]


def c_claim(root, mods):
    """C-claim (burn-3 A3): every registered end-to-end theorem (tools/claims.tsv) has as hypotheses
    only the named trusted premises (Trust, ExecSingleThread, the run admission Executes), v1Deploy
    PROPOSITION parameters with a premises.tsv row, and proof-free data; its conclusion's head is
    the registered statement, defined in CertiFFI.Generic.Card or OSWitness; its closure outside the
    Lean toolchain has no opaque, unsafe, @[extern] or @[implemented_by] constant
    (tools/semantic.lean.in)."""
    return sem_bad(root, mods, "C-claim")


def g_exec(root, mods):
    """G-exec (carried): every axiom in the closure of the CertiFFI constants is one of propext,
    Classical.choice, Quot.sound (sorryAx included in the refusal)."""
    return sem_bad(root, mods, "G-exec")

# ---------------------------------------------------------------- driver

GATES = [("G-dep", g_dep), ("C-layer", c_layer), ("C-importall", c_importall),
         ("C-generic", c_generic), ("C-thin", c_thin), ("C-split", c_split), ("C-claim", c_claim), ("G-exec", g_exec)]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=".")
    ap.add_argument("--only")
    a = ap.parse_args()
    root = os.path.abspath(a.root)
    t0 = time.perf_counter()
    mods = parse(root)
    print(f"parse: {len(mods)} files {time.perf_counter() - t0:.4f} s")
    bad = 0
    if not mods:
        print(f"no {LIB} sources under {root}"); bad += 1
    for name, fn in GATES:
        if a.only and a.only != name:
            continue
        t = time.perf_counter()
        try:
            v = fn(root, mods)
        except Exception as e:             # fail-closed
            v = [f"check crashed: {type(e).__name__}: {e}"]
        print(f"{name}: {'OK' if not v else 'FAIL ' + str(len(v))} {time.perf_counter() - t:.4f} s")
        for x in v:
            print("  " + x)
        bad += len(v)
    print(f"total {time.perf_counter() - t0:.4f} s")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
