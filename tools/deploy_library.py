# SPDX-License-Identifier: Apache-2.0
"""D2501: verify the package before executing any deployment code from it."""
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess
import tomllib


def require(ok, why):
    if not ok:
        raise ValueError("deployment STALE: " + why)


def table(path, header):
    rows = [line.split("\t") for line in path.read_text().splitlines()]
    require(rows and rows[0] == header.split(), f"{path}: wrong header")
    for row in rows[1:]:
        require(len(row) == len(rows[0]) and all(s.strip() for s in row), f"{path}: malformed row")
    return rows[1:]


def git(path, *args):
    result = subprocess.run(["git", "-C", str(path), *args], capture_output=True, text=True, timeout=10)
    require(not result.returncode, f"{path}: git {args[0]} failed")
    return result.stdout.strip()


def verify(root):
    root = Path(root).resolve()
    pkg = root / ".lake/packages/OSWitness"
    lib = pkg / "deploy"
    releases = table(root / "tools/release.tsv", "package tag rev")
    rows = [r for r in releases if r[0] == "OSWitness"]
    require(len(rows) == 1, "need one OSWitness release")
    _, tag, rev = rows[0]
    require(re.fullmatch(r"v[0-9]+\.[0-9]+", tag) and re.fullmatch("[0-9a-f]{40}", rev), "invalid release")
    manifest = json.loads((root / "lake-manifest.json").read_text())
    matches = [p for p in manifest["packages"] if p["name"] == "OSWitness"]
    require(len(matches) == 1 and matches[0]["rev"] == rev == matches[0]["inputRev"], "manifest pin")
    origin = Path(matches[0]["url"])
    require(origin.is_absolute(), "local OSWitness origin required")
    lake = tomllib.loads((root / "lakefile.toml").read_text())
    pins = [p for p in lake["require"] if p["name"] == "OSWitness"]
    require(len(pins) == 1 and pins[0]["rev"] == rev and pins[0]["git"] == str(origin), "lakefile pin")
    ref = "refs/tags/" + tag
    require(git(origin, "rev-parse", "--verify", ref + "^{commit}") == rev, "tag target")
    data = git(origin, "cat-file", "tag", ref).partition("\n\n")[2].splitlines()
    def field(k):
        return [l[len(k)+2:] for l in data if l.startswith(k + ": ")]
    require(field("rev") == [rev], "annotated tag revision")
    for q in ("osw_qual","phasec_qual"):
        require([v.split(":")[0] for v in field(q)] == ["PASS"], q)
    require(Path(git(pkg, "rev-parse", "--show-toplevel")).resolve() == pkg.resolve(), "package root")
    require(git(pkg, "rev-parse", "HEAD") == rev, "package revision")
    require(not git(pkg, "status", "--porcelain", "--ignored", "--untracked-files=all", "--", "deploy"),
            "dirty or ignored deploy files")
    lock = lib / "lock.tsv"
    digest = hashlib.sha256(lock.read_bytes()).hexdigest()
    require(field("deploy_lock_sha") == [digest], "tag deploy lock")
    require(not lib.is_symlink(), "deploy symlink")
    expected = {}
    for kind, rel, sha in table(lock, "kind path sha256"):
        require(kind == "file" and rel not in expected, f"duplicate or invalid lock row {rel}")
        expected[rel] = sha
    actual = {}
    for path in lib.rglob("*"):
        require(not path.is_symlink(), f"symlink {path}")
        if path != lock and not path.is_dir():
            require(path.is_file(), f"not a file {path}")
            actual[str(path.relative_to(lib))] = hashlib.sha256(path.read_bytes()).hexdigest()
    require(expected == actual, "deployment file inventory or hash differs")
    for name in ("catalog.py", "registry.py", "deploy-gate.py", "launch.sh", "relock.py"):
        require("tools/"+name in expected, f"{name} absent from deploy lock")
    return lib, tag, digest


def composite(root):
    lib, tag, digest = verify(root)
    catalog = runpy.run_path(str(lib / "tools/catalog.py"))
    profiles(Path(root) / "tools", tag, digest)
    return catalog["resolve"](lib, root)


def profiles(t, tag, digest):
    rows = table(t / "deploy-programs.tsv", "profile program extends osw_release lock_sha")
    result = {}
    for profile, program, base, release, lock in rows:
        require(profile not in result, "duplicate profile " + profile)
        require((release,lock) == (tag,digest), f"{profile}: OSWitness release or lock changed")
        result[profile] = (program,base,release,lock)
    return result


def bindings(root):
    lib, tag, digest = verify(root)
    t = Path(root) / "tools"
    active = profiles(t, tag, digest)
    library = {r[0] for r in table(lib / "profiles.tsv", "profile constraint note")}
    locks = table(t / "lock.tsv", "kind path sha256")
    def unique(rows, label):
        require(len({r[0] for r in rows}) == len(rows), f"duplicate {label} key")
        return rows
    for name in ("claims.tsv", "ladder.tsv", "claim-deploy.tsv", "fidelity/stamps.tsv"):
        hashes = [sha for kind,path,sha in locks if kind == "file" and path == "tools/"+name]
        require(hashes == [hashlib.sha256((t/name).read_bytes()).hexdigest()], f"{name} lock mismatch")
    claims = {r[0]: r[2] for r in unique(table(t / "claims.tsv",
              "theorem statement program premises note status witness unexercised wkind"), "claim")
              if r[5] == "OPEN" or r[5].split(":")[0] == "PROVED"}
    ladder = {r[0]: r[4] for r in unique(table(t / "ladder.tsv", "claim image_sha model chip stamp audit note"), "ladder")}
    stamps = {r[0]: r for r in unique(table(t / "fidelity/stamps.tsv",
              "id model chip image_sha replay_sha slices_sha coverage result signed date verdict"),"stamp")}
    for claim, img, model, chip, stamp, _, _ in table(t / "ladder.tsv", "claim image_sha model chip stamp audit note"):
        require(stamp in stamps and stamps[stamp][1:4] == [model,chip,img] and stamps[stamp][7] == "PASS",
                f"{claim}: T0 evidence mismatch")
    require(set(claims) == set(ladder), "claim/ladder mismatch")
    anchors = table(t / "claim-deploy.tsv", "claim stamp profile extends osw_release lock_sha requirements_sha")
    seen = set()
    _, requirements, *_ = runpy.run_path(str(lib / "tools/catalog.py"))["resolve"](lib, root)
    params = table(t / "deploy-params.tsv", "profile constraint arg value")
    for claim, stamp, profile, base, release, lock, req in anchors:
        require(claim in claims and claim not in seen, f"unexpected binding {claim}")
        seen.add(claim)
        require(stamp == ladder.get(claim), f"{claim}: T0 stamp changed")
        require(base in library and active.get(profile) == (claims[claim],base,release,lock),
                f"{claim}: profile or release changed")
        ids = sorted(c for p,c,_ in requirements if p == profile)
        values = sorted(r for r in params if r[0] == profile)
        require(req == requirements_sha(ids, values), f"{claim}: requirements or parameters changed")
    require(seen == set(claims), f"missing deployment bindings {sorted(set(claims)-seen)}")
    return anchors


def requirements_sha(ids, params):
    return hashlib.sha256(json.dumps([ids, params], separators=(",",":")).encode()).hexdigest()


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[1]
    bindings(root)
    print(verify(root)[0])


def instance_checks(lib, required):
    """Typecheck the actual signer deployment for every applicable observer field.
    Stock THP is on. Only the host-wide never route requires memory.thp=false."""
    rows = table(lib / "library.tsv", "id kind generic grades instances row status tier satisfier lean sat fal")
    out = ["section", "open CertiFFI.Programs.Signer.Runtime OSWitness.Machine OSWitness.Contract",
           "variable (r : LaunchRecord) (path : List UInt8) (fp : IsaWitness.Std.State → List Buffer)",
           "  (f : ArmFull.Feature → Bool) (exec : RealRun → Prop)"]
    fields = set()
    for row in rows:
        for tie in row[9].split(";"):
            if not tie.startswith("field:"):
                continue
            m = re.fullmatch(r"field:([a-zA-Z][a-zA-Z0-9_.]*)=(true|false)", tie)
            require(m, "invalid field tie " + tie)
            field, value = m.groups()
            if field.startswith("observers.") or row[0] in required:
                fields.add((field, value))
    require(("observers.tracer","false") in fields, "missing tracer obligation")
    for field, value in sorted(fields):
        out.append(f"example : (signerD r path fp f exec).{field} = {value} := rfl")
    return "\n".join(out + ["end", ""])
