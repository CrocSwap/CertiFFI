"""C-evidence runner (Doug D2336; R3, D527 enforcing): run every static evidence check
tools/evidence/check/[A-Z]-*.py and A<n>-*.py and compare their RESULT rows with tools/evidence/results/<program>.tsv.

Required set (reviewer-2 LOW-2): every row listed in tools/evidence/check/required.txt (lock.tsv-pinned) must
be a premise row of tools/premises.tsv (or an A<n>- pipeline cross-check of per-program-manual-steps, e.g.
A6-PINMAP, Doug D2408) and have its check script; a check script for an unlisted row fails.

Cache (D2336 (1); reviewer-2 MED-2): OPT-IN ONLY. Without $PHASEC_EVIDENCE_CACHE every run is a full run, so
the land path, which does not set it, never trusts a cache file (the key is computable and the directory is
user-writable, so an entry is not evidence). With it set (developer runs), the key is a sha256 over every
file under tools/evidence/, tools/facts/*.tsv, tools/images.tsv, the pinned image bytes, the
objdump/readelf/nm versions and the Python version; an entry <key>.json is reused only if it parses, names
the same key and has status OK or FAIL (anything else: full run); a cached FAIL stays FAIL; only a full
run writes an entry.

usage: python3 -I tools/evidence/check/run.py ROOT [--no-cache] [--write-results] [--cheap]
--cheap: only the required set, a re-hash of every image in tools/images.tsv and every file of
check/external.txt against its result row, and the A6-PINMAP check (its scan reaches files outside the inputs) (gates.py C-evidence on a land
whose git diff touches no input); if the tools differ from tools/evidence/toolchain.txt (written by
--write-results), a full run instead.
exit 0 iff every check passes and the results table matches (or a valid cached OK for the same key)."""
import hashlib, json, os, re, subprocess, sys, tempfile

TIMEOUT = 180

def resolve_input(root, p):
    if p.startswith("@inputs/"):
        return os.path.join(os.environ.get("CF_INPUTS_DIR", os.path.expanduser("~/.cache/certiffi-inputs")), p[len("@inputs/"):])
    if not os.path.isabs(p) and not p.startswith("~"):
        cand = os.path.join(root, p)
        return cand if os.path.exists(cand) else os.path.abspath(p)
    return os.path.expanduser(p)

def binutil(name):
    import shutil
    return os.environ.get(name.upper()) or shutil.which(name) or shutil.which("g" + name) or shutil.which("aarch64-linux-gnu-" + name) or name

def files_under(root, rel):
    out = []
    for dp, dns, fns in os.walk(os.path.join(root, rel)):
        dns[:] = sorted(x for x in dns if x != "__pycache__")
        out += [os.path.join(dp, f) for f in sorted(fns) if not f.endswith(".pyc")]
    return out

def image_path(root):
    sha = None
    for l in open(os.path.join(root, "tools", "facts", "signer.tsv")).read().splitlines():
        f = l.split("\t")
        if f[0] == "sha": sha = f[1].removeprefix("0x")
    for l in open(os.path.join(root, "tools", "images.tsv")).read().splitlines()[1:]:
        h, p = l.split("\t")[:2]
        if h == sha: return resolve_input(root, p)
    return None

def toolchain():
    """The tools the checks run, one line each (reviewer-2 LOW-1): a change forces a full run."""
    out = []
    for tool in ("objdump", "readelf", "nm"):
        r = subprocess.run([binutil(tool), "--version"], capture_output=True, text=True)
        out.append(tool + ": " + (r.stdout.splitlines()[0] if r.stdout else "?"))
    return "".join(l + "\n" for l in out + ["python: " + sys.version.split()[0]])

TOOLCHAIN = os.path.join("tools", "evidence", "toolchain.txt")

def input_key(root):
    h = hashlib.sha256(b"c-evidence v1\0")
    paths = files_under(root, "tools/evidence") + sorted(
        os.path.join(root, "tools", "facts", f) for f in os.listdir(os.path.join(root, "tools", "facts")))
    paths.append(os.path.join(root, "tools", "images.tsv"))
    paths += [os.path.join(root, "tools", x) for x in
              ("lock.tsv","claim-deploy.tsv","deploy-programs.tsv","release.tsv","program-profiles.tsv",
               "program-gates.tsv","deploy-params.tsv","premises.tsv","deploy_library.py")]
    paths += files_under(root, "tools/programs")
    img = image_path(root)
    for p in paths + ([img] if img and os.path.isfile(img) else []):
        name = os.path.relpath(p, root) if p != img else "IMAGE"
        h.update(name.encode() + b"\0" + hashlib.sha256(open(p, "rb").read()).digest())
    for tool in ("objdump", "readelf", "nm"):
        r = subprocess.run([binutil(tool), "--version"], capture_output=True, text=True)
        h.update((tool + ":" + r.stdout.splitlines()[0] if r.stdout else tool + ":?").encode() + b"\0")
    h.update(sys.version.encode())
    return h.hexdigest()

def checks(root):
    d = os.path.join(root, "tools", "evidence", "check")
    return sorted(f for f in os.listdir(d) if re.match(r"^[A-Z][0-9]*-[A-Z0-9-]+\.py$", f))

def program_ids(root):
    """D2461 P7 (boss D2473): the ids of the generated program premise sets (tools/program-premises/sets.tsv,
    tools/programs/<program>/premises.tsv), validated by _common.program_sets (reviewer-2 LOW-2: the same
    rules as gates.py program_premises, so a standalone run never takes a stale or unpinned set)."""
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from _common import program_sets
    return set(program_sets(root))

def required(root):
    """Violations of the pinned required set."""
    p = os.path.join(root, "tools", "evidence", "check", "required.txt")
    if not os.path.isfile(p): return ["tools/evidence/check/required.txt missing"]
    req = [l.split("#")[0].strip() for l in open(p).read().splitlines()]
    req = [r for r in req if r]
    try:
        sets = program_ids(root)
    except ValueError as e:
        return [f"program premise sets: {e}"]
    from _common import premise_rows
    prem = set(premise_rows(root)) | sets
    have = {c[:-3] for c in checks(root)}
    # A-item rows (per-program-manual-steps A<n>, e.g. A6-PINMAP, Doug D2408) are pipeline cross-checks, not premises.
    # They are safe without a premise row only because they can only ADD failures: no other check may consume an
    # A-check's result rows as evidence (reviewer-2 LOW-2); lint() fails any check that names another A-row.
    return ([f"required row {r} is not a premise row of tools/premises.tsv or of a program set" for r in req
             if r not in prem and not re.fullmatch(r"A[0-9]+-[A-Z0-9-]+", r)] +
            [f"required row {r} has no check tools/evidence/check/{r}.py" for r in req if r not in have] +
            [f"check {h}.py is for a row not in required.txt" for h in sorted(have - set(req))] + lint(root))

LINT = re.compile(r"expanduser|expandvars|os\.environ|getenv|Path\.home|"
                  r"\b(?:open|listdir|scandir|glob|iglob|join|Path|isfile|exists|isdir)\([^)]*[\"'](?:/[\w.~-]|~)|"
                  r"[\"']\.\.(?:/|[\"'])")

def lint(root):
    """reviewer-2 LOW: a check reads outside the repo only through _common (image() and external_sha()). Every
    tools/evidence/check/*.py except _common.py and run.py must not use expanduser/expandvars, the environment, the
    home directory, or a path-like literal (/x, ~) passed to open, listdir, glob, os.path.join and the like
    (a literal used for matching, such as "/proc/", is fine), or a parent-step literal ".." / "../" anywhere.
    RESIDUAL (accepted, reviewer-2 LOW-2): a path literal bound to a name first (p = "/etc/x"; open(p)) or built by
    string operations passes the lint; review covers it."""
    d = os.path.join(root, "tools", "evidence", "check")
    out = []
    for f in sorted(os.listdir(d)):
        if not f.endswith(".py") or f in ("_common.py", "run.py"): continue
        for n, l in enumerate(open(os.path.join(d, f), encoding="utf-8").read().splitlines(), 1):
            code = l.split("#")[0]
            if LINT.search(code): out.append(f"check {f}:{n} reads outside the repo except through _common: {l.strip()[:80]}")
            for a in re.findall(r"\bA[0-9]+-[A-Z0-9-]+", l):
                if f != a + ".py": out.append(f"check {f}:{n} names the A-row {a}: an A-check's results are not evidence for another check")
    return out

def full_run(root):
    """(violations, result rows)."""
    from concurrent.futures import ThreadPoolExecutor
    def one(c):
        s = os.path.join(root, "tools", "evidence", "check", c)
        try:
            r = subprocess.run([sys.executable, "-I", s, root], cwd=root, capture_output=True, text=True, timeout=TIMEOUT)
        except subprocess.TimeoutExpired:
            return [f"{c}: timed out ({TIMEOUT} s)"], []
        if r.returncode != 0:
            return [f"{c}: exit {r.returncode}: " + " | ".join((r.stdout + r.stderr).strip().splitlines()[-2:])], []
        return [], [l for l in r.stdout.splitlines() if l.startswith(("RESULT\t", "EXTERNAL\t"))]
    v, rows = [], []
    with ThreadPoolExecutor(max_workers=4) as ex:
        for a, b in ex.map(one, checks(root)):
            v += a; rows += b
    ext = sorted(set("\t".join([l.split("\t")[3], l.split("\t")[1], l.split("\t")[2]]) for l in rows if l.startswith("EXTERNAL\t")))
    want = sorted(external(root))
    if not v and ext != want:   # reviewer-2 C1: the external list cannot drift
        v += [f"external.txt differs from the files checks hash: -{sorted(set(want) - set(ext))} +{sorted(set(ext) - set(want))}"]
    return v, sorted(set("\t".join(l.split("\t")[1:4]) for l in rows if l.startswith("RESULT\t")))

def external(root):
    p = os.path.join(root, "tools", "evidence", "check", "external.txt")
    return ["\t".join(l.split("\t")[:3]) for l in open(p, encoding="utf-8").read().splitlines()
            if l and not l.startswith("#")] if os.path.isfile(p) else []

def results_path(root):
    return os.path.join(root, "tools", "evidence", "results", "signer.tsv")

def compare(root, rows):
    p = results_path(root)
    if not os.path.isfile(p): return ["tools/evidence/results/signer.tsv missing (run with --write-results)"]
    want = [l for l in open(p).read().splitlines()[1:] if l]
    if want == rows: return []
    a, b = set(want), set(rows)
    return [f"results table differs: -{len(a - b)} +{len(b - a)}"] + \
           [f"  - {x}" for x in sorted(a - b)[:10]] + [f"  + {x}" for x in sorted(b - a)[:10]]

def main():
    root = os.path.abspath(sys.argv[1]); opts = set(sys.argv[2:])
    if "--write-results" in opts:
        v, rows = full_run(root)
        if v: print("\n".join(v)); sys.exit(1)
        os.makedirs(os.path.dirname(results_path(root)), exist_ok=True)
        open(results_path(root), "w").write("row\tkey\tvalue\n" + "".join(r + "\n" for r in rows))
        open(os.path.join(root, TOOLCHAIN), "w").write(toolchain())
        print(f"wrote {len(rows)} result rows"); return
    rq = required(root)
    if rq:
        print("required set FAIL"); print("\n".join(rq)); sys.exit(1)
    tc = os.path.join(root, TOOLCHAIN)
    if "--cheap" in opts and (not os.path.isfile(tc) or open(tc).read() != toolchain()):
        print("toolchain differs from tools/evidence/toolchain.txt: full run instead of cheap")
        opts = (opts - {"--cheap"}) | {"--no-cache"}
    if "--cheap" in opts:                                    # C-evidence on a land that touches no input
        bad = []
        rows = open(os.path.join(root, "tools", "images.tsv")).read().splitlines()[1:]
        for l in rows:
            h, p = l.split("\t")[:2]
            f = resolve_input(root, p)
            try:
                if hashlib.sha256(open(f, "rb").read()).hexdigest() != h: bad.append(f"image {h[:8]}: {p} hash differs")
            except OSError as e:
                bad.append(f"image {h[:8]}: {p} unreadable: {e.strerror} (run: python3 tools/fetch-inputs.py)")
        if not rows: bad.append("tools/images.tsv lists no image")
        res = {tuple(l.split("\t")[:2]): l.split("\t")[2] for l in open(results_path(root)).read().splitlines()[1:] if l.count("\t") == 2}
        ext = external(root)
        for e in ext:                                        # reviewer-2 C1: out-of-repo records, like images
            p, row, k = e.split("\t")
            try:
                h = hashlib.sha256(open(resolve_input(root, p), "rb").read()).hexdigest()
                if res.get((row, k)) != h: bad.append(f"external {p}: hash differs from result {row} {k}")
            except OSError as err:
                bad.append(f"external {p}: unreadable: {err.strerror} (run: python3 tools/fetch-inputs.py)")
        # A6-PINMAP scans files outside the evidence inputs (docs, card-gen, flow-check, test plants), so a land the
        # diff trigger sends here must still run it (about 0.3 s)
        a6 = os.path.join(root, "tools", "evidence", "check", "A6-PINMAP.py")
        if os.path.isfile(a6):
            r = subprocess.run([sys.executable, "-I", a6, root], cwd=root, capture_output=True, text=True, timeout=TIMEOUT)
            if r.returncode != 0: bad.append("A6-PINMAP: " + " | ".join((r.stdout + r.stderr).strip().splitlines()[-3:]))
            else:
                got = sorted("\t".join(l.split("\t")[1:4]) for l in r.stdout.splitlines() if l.startswith("RESULT\t"))
                if got != sorted("\t".join(k) + "\t" + v for k, v in res.items() if k[0] == "A6-PINMAP"):
                    bad.append("A6-PINMAP: result rows differ from tools/evidence/results: " + "; ".join(got))
        print(f"cheap {'OK' if not bad else 'FAIL'} ({len(rows)} images and {len(ext)} external files re-hashed, A6-PINMAP run, required set OK)")
        for x in bad: print(x)
        sys.exit(1 if bad else 0)
    key = input_key(root)
    cdir = os.environ.get("PHASEC_EVIDENCE_CACHE")
    entry = os.path.join(cdir, key + ".json") if cdir else None
    if cdir and "--no-cache" not in opts:
        try:
            e = json.load(open(entry))
            if e.get("key") == key and e.get("status") in ("OK", "FAIL") and isinstance(e.get("violations"), list):
                print(f"cached {e['status']} {key[:16]}")
                for x in e["violations"]: print(x)
                sys.exit(0 if e["status"] == "OK" and not e["violations"] else 1)
        except Exception:
            pass                                     # missing or corrupt: full run
    v, rows = full_run(root)
    v += [] if v else compare(root, rows)
    status = "OK" if not v else "FAIL"
    try:
        if not cdir: raise OSError("no cache")
        os.makedirs(cdir, exist_ok=True)
        fd, tmp = tempfile.mkstemp(dir=cdir)
        with os.fdopen(fd, "w") as f: json.dump({"key": key, "status": status, "violations": v}, f)
        os.replace(tmp, entry)
    except OSError:
        pass
    print(f"full run {status} {key[:16]} ({len(checks(root))} checks, {len(rows)} result rows)")
    for x in v: print(x)
    sys.exit(0 if not v else 1)

if __name__ == "__main__":
    main()
