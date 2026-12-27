# SPDX-License-Identifier: Apache-2.0
"""D2501: verify the package before executing any deployment code from it."""
import hashlib
import json
import os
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


def tagged(repo, tag):
    """Doug D4616: does this copy of the package have a tag of this name? "No" is only an answer without a word of
    complaint from the package's own repository: a damaged tag, or a folder without a repository of its own (git
    would ask the one around it), is refused. A tag that was never fetched into this copy cannot be seen here."""
    ref = "refs/tags/" + tag
    env = {**os.environ, "GIT_CEILING_DIRECTORIES": str(Path(repo).resolve().parent)}
    r = subprocess.run(["git", "-C", str(repo), "for-each-ref", "--format=%(refname)", ref],
                       capture_output=True, text=True, timeout=10, env=env)
    require(r.returncode == 0 and not r.stderr.strip() and r.stdout.strip() in ("", ref), f"{repo}: tag {tag} cannot be read. The tag may be damaged, or the folder has no git repository of its own")
    return bool(r.stdout.strip())


def verify(root):
    """The package is held by its exact commit (release.tsv, manifest, lakefile, checkout) and by the hash of its
    deployment lock, which every profile and claim row repeats. The release tag may still be missing (Doug D4616):
    then nothing here shows that the package passed its qualification. A tag that exists must agree in full."""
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
    url = matches[0]["url"]
    require(url.startswith("/") or url.startswith("https://"), "OSWitness origin URL required")
    lake = tomllib.loads((root / "lakefile.toml").read_text())
    pins = [p for p in lake["require"] if p["name"] == "OSWitness"]
    require(len(pins) == 1 and pins[0]["rev"] == rev and pins[0]["git"] == url, "lakefile pin")
    tag_repo = Path(url) if url.startswith("/") else pkg
    has_tag = tagged(tag_repo, tag)
    if has_tag:
        ref = "refs/tags/" + tag
        require(git(tag_repo, "rev-parse", "--verify", ref + "^{commit}") == rev, "tag target")
        data = git(tag_repo, "cat-file", "tag", ref).partition("\n\n")[2].splitlines()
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
    if has_tag:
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


def owner_view(root):
    return runpy.run_path(str(Path(root)/"tools/owner_records.py"))["view"](root)


def deployment(t):
    rows = table(t / "deployment.tsv", "program profile runtime instance constraint bridge guard")
    require(len(rows) == 1, "expected one active deployment")
    return rows[0]


def composite(root):
    return projected_composite(owner_view(root))


def projected_composite(root):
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
        require(profile != deployment(t)[1] or program == deployment(t)[0], "reserved profile")
        result[profile] = (program,base,release,lock)
    require(result, "empty profile table")
    return result


def bindings(root):
    return projected_bindings(owner_view(root))


def projected_bindings(root):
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
    require(anchors, "no active claim")
    for claim, _, profile, *_ in anchors:
        if claims[claim] == deployment(t)[0]:
            require(profile == deployment(t)[1], f"{claim}: wrong launcher")
    notes = disclosures(t, lib, anchors, requirements)
    rulings = table(t / "rulings.tsv", "id by date scope note expires")
    require([r for r in rulings if r[0] == "D2522"] == [ruling(notes)], "D2522 ruling mismatch")
    for claim, *_, note in table(t / "ladder.tsv", "claim image_sha model chip stamp audit note"):
        require(note.count("D2522") == 1 and note.endswith(notes[claim]), f"{claim}: stale D2522 disclosure")
    return anchors


# D3338 binds sixteen rows in the OSWitness inventory. Keep the original
# D2522 approval record and its distinct digest for the historical ruling.
OSW_RULING_SHA = "96f4317dac12d9bd19d2b29664cc28e84bc1194d250ab056ad6dfd89dcbed728"
DIGEST = "db32c0b228cae427cc84e7f803f5c16299ec95c84ada0159299fbd9af266883c"


def ruling(notes):
    return ["D2522","Doug","2026-12-18",",".join(sorted(notes)),
            "Temporary untied inventory "+DIGEST+". No meaning or evidence credit.", "-"]


def verify_ruling(data):
    require(hashlib.sha256(data).hexdigest() == OSW_RULING_SHA, "D2522 digest")


def disclosures(t, lib, anchors, requirements):
    verify_ruling((lib / "ruling.tsv").read_bytes())
    library = table(lib/"library.tsv", "id kind generic grades instances row status tier satisfier lean sat fal")
    fields = sorted(k[6:] for k,_ in table(lib/"untied.tsv","name ruling") if k.startswith("field:"))
    refs = runpy.run_path(str(t/"evidence/check/_common.py"))["trust_refs"]
    premises = {r[0]: r for r in table(t/"premises.tsv","id kind constant statement owner evidence verdict level")}
    gates = {r[0]:r[5] for r in table(t/"program-gates.tsv","id kind generic grades instances row status tier satisfier")}
    claims = {r[0]:r for r in table(t/"claims.tsv","theorem statement program premises note status witness unexercised wkind")}
    notes = {}
    for claim, _, profile, *_ in anchors:
        row = claims[claim]
        program = table(t/"programs"/row[2]/"premises.tsv",
                        "id kind constant statement owner evidence verdict level tie relation")
        links = {}
        for pid, *_, ties, relations in program:
            links[pid] = {tie.split("#")[1] for tie, relation in zip(ties.split("|"), relations.split("|"), strict=True)
                          if relation == "external" and tie.startswith("outside:osw:hosts/gb10/premises.tsv#")}
        ids = set(premises) | {r[5] for r in library} | set(links)
        selected = {c for p,c,_ in requirements if p == profile}
        pending = set(row[3].split(",")) | set(refs(row[4], [], ids)) | {gates[c] for c in selected if c in gates}
        cited = set()
        while pending:
            pid = pending.pop()
            if pid in cited:
                continue
            cited.add(pid)
            pending.update(links.get(pid, ()))
            if pid in premises:
                p = premises[pid]
                pending.update(refs(p[3]+" "+p[5], [pid], ids))
        if row[2] == deployment(t)[0]:
            selected.add(deployment(t)[4])
        for cid, _, _, _, _, pid, *_ in library:
            if cid.startswith("CC-"):
                if cid in re.findall(r"\bCC-[A-Z0-9-]+", row[4]):
                    selected.add(cid)
            elif pid != "-" and pid in cited:
                selected.add(cid)
        linked = [r for r in library if r[0] in selected]
        untied = sorted(r[0] for r in linked if r[9] == "untied:D2522")
        notes[claim] = (f"D2522 conservative inventory (profile, launcher, text references and program ties, not logical dependencies). Untied library links {len(untied)}/{len(linked)} ({','.join(untied)}), "
                        f"untied deployment fields {len(fields)}/11 ({','.join(fields)}). No meaning or evidence credit.")
    return notes


def requirements_sha(ids, params):
    return hashlib.sha256(json.dumps([ids, params], separators=(",",":")).encode()).hexdigest()


def program_library(root):
    return projected_program_library(owner_view(root)).resolve()


def projected_program_library(root):
    anchors = projected_bindings(root)
    lib, tag, digest = verify(root)
    t = Path(root)/"tools"
    owners = profiles(t, tag, digest)
    # bindings has already matched every anchor to its active claim's program.
    require(any(row[2] == deployment(t)[1] and owners[row[2]][0] == deployment(t)[0] for row in anchors),
            "no program launcher binding")
    return lib


if __name__ == "__main__":
    print(program_library(Path(__file__).resolve().parents[1]))


def instance_checks(lib, required, runtime, instance):
    """Typecheck the selected deployment for every applicable observer field.
    Stock THP is on. Only the host-wide never route requires memory.thp=false."""
    rows = table(lib / "library.tsv", "id kind generic grades instances row status tier satisfier lean sat fal")
    out = ["section", f"open {runtime} OSWitness.Machine OSWitness.Contract",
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
        out.append(f"example : ({instance} r path fp f exec).{field} = {value} := rfl")
    return "\n".join(out + ["end", ""])
