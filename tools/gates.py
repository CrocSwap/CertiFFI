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


# ---------------------------------------------------------------- driver

GATES = [("G-dep", g_dep), ("C-layer", c_layer), ("C-importall", c_importall),
         ("C-generic", c_generic_graph)]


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
