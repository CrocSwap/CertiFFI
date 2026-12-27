#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Change the versions of IsaWitness and OSWitness that this repository uses.

  tools/pins.py take vN.M [--osw REV] [--isaw REV]
      Take sealed versions from the registry and write them wherever a version stands, with the lock entries. Without REV it is the
      OSWitness that was sealed last, and the IsaWitness that this OSWitness uses. vN.M is the name of the release.
      In a checkout of OSWitness (--root DIR): the IsaWitness that was sealed last, no name.
  tools/pins.py try DIR [--osw DIR]
      For a work copy only: `lake build` uses the IsaWitness in the folder DIR, which nobody has sealed. No file that git knows changes.
  tools/pins.py back
      End `try`.

`take` changes nothing but pins and lock entries. If more has to change, it says so and leaves every file as it was.
After a change of this file run tools/pins_history.py by hand, too: it repeats a real change of versions.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parents[1]
OVERRIDE = ".lake/package-overrides.json"
EVIDENCE = ("claim-deploy.tsv", "deploy-programs.tsv")


class Stop(Exception):
    pass


def git(folder, *args):
    r = subprocess.run(["git", "-C", str(folder), *args], capture_output=True, text=True)
    if r.returncode:
        raise Stop(f"git {' '.join(args)} in {folder}: {r.stderr.strip()}")
    return r.stdout


def registry(root):
    """The sealed versions as (package, rev, folder), the last one sealed first. The land reads the same file."""
    for place in (root, HERE):
        pin = Path(git(place, "rev-parse", "--path-format=absolute", "--git-common-dir").strip()) / "phasec-pkgreg.sha256"
        if pin.is_file():
            break
    else:
        raise Stop(f"no registry of sealed versions here ({pin} is missing)")
    digest, name = pin.read_text().split()[:2]
    data = Path(name).read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise Stop(f"the registry {name} differs from its pin {pin}")
    rows = [line.split("\t") for line in data.decode().splitlines()[1:]]
    return [(r[0], r[1], Path(r[2])) for r in sorted(rows, key=lambda r: float(r[5]), reverse=True)]


def sealed(rows, package, rev=None):
    found = [r for r in rows if r[0] == package and r[1].startswith(rev or "")]
    if not found:
        raise Stop(f"{package} {rev or ''} is not in the registry of sealed versions")
    if rev and len(found) > 1:
        raise Stop(f"{package} {rev} can be {len(found)} sealed versions. Give more characters of the commit")
    return found[0]


def once(pattern, new, text, what):
    text, n = re.subn(pattern, lambda m: m[1] + new + m[2], text, flags=re.M)
    if n != 1:
        raise Stop(f"{what}: found {n} times, expected once")
    return text


def in_lakefile(text, package):
    found = re.findall(rf'^\[\[require\]\]\nname = "{package}"\ngit = "[^"\n]*"\nrev = "([0-9a-f]{{40}})"$', text, re.M)
    if len(found) != 1:
        raise Stop(f"lakefile.toml: {package} with a rev found {len(found)} times, expected once")
    return found[0]


def repin(texts, package, rev):
    """Put `rev` into the texts of lakefile.toml and lake-manifest.json."""
    old = in_lakefile(texts["lakefile.toml"], package)
    texts["lakefile.toml"] = once(rf'(^\[\[require\]\]\nname = "{package}"\ngit = "[^"\n]*"\nrev = "){old}("$)', rev,
                                  texts["lakefile.toml"], f"lakefile.toml, {package}")
    text = texts["lake-manifest.json"]
    at = text.index(f'"name": "{package}"')
    start, end = text.rindex("{", 0, at), text.index("}", at)
    row = text[start:end]
    for key in ("rev", "inputRev"):
        row = once(rf'("{key}": "){old}(")', rev, row, f"lake-manifest.json, {key} of {package}")
    texts["lake-manifest.json"] = text[:start] + row + text[end:]
    return old


def release_revs(text):
    return {r[0]: (r[1], r[2]) for r in (line.split("\t") for line in text.splitlines()[1:])}


def release(text, tag, revs):
    rows = [line.split("\t") for line in text.splitlines()]
    if rows[0] != ["package", "tag", "rev"] or {r[0] for r in rows[1:]} != set(revs):
        raise Stop(f"tools/release.tsv: expected one row each for {' and '.join(sorted(revs))}")
    return "".join("\t".join(r) + "\n" for r in [rows[0]] + [[r[0], tag, revs[r[0]]] for r in rows[1:]])


def evidence(text, name, tag, lock):
    """Put the release and the checksum of OSWitness' deploy/lock.tsv into every row."""
    rows = [line.split("\t") for line in text.splitlines()]
    columns = [rows[0].index("osw_release"), rows[0].index("lock_sha")]
    if len({tuple(r[c] for c in columns) for r in rows[1:]}) != 1:
        raise Stop(f"{name}: the rows don't all stand on the same OSWitness")
    for row in rows[1:]:
        for column, value in zip(columns, (tag, lock)):
            row[column] = value
    return "".join("\t".join(r) + "\n" for r in rows)


def same_requirements(root, store):
    """The rest of the evidence speaks of what OSWitness requires. If that changes, a person has to look."""
    library = runpy.run_path(str(root / "tools/deploy_library.py"))
    library["verify_ruling"]((store / "deploy/ruling.tsv").read_bytes())
    view = Path(library["owner_view"](root))
    needs = runpy.run_path(str(store / "deploy/tools/catalog.py"))["resolve"](store / "deploy", view)[1]
    table = library["table"]
    params = table(view / "tools/deploy-params.tsv", "profile constraint arg value")
    for claim, _, profile, _, _, _, old in table(view / "tools/claim-deploy.tsv", "claim stamp profile extends osw_release lock_sha requirements_sha"):
        if old != library["requirements_sha"](sorted(c for p, c, _ in needs if p == profile), sorted(r for r in params if r[0] == profile)):
            raise ValueError(f"{claim}: requirements_sha changes")


def rows_of(data):
    return {tuple(line.split("\t")[:2]): line for line in data.decode().splitlines()}


def take(root, tag, osw=None, isaw=None, rows=None):
    """Write the versions. Returns {file: (old, new)} in bytes; on any error every file is as before."""
    if git(root, "status", "--porcelain", "--untracked-files=no").strip():
        raise Stop(f"{root} has changes that are not committed. Commit them first, so that this change holds nothing but pins")
    rows = registry(root) if rows is None else rows
    lakefile = (root / "lakefile.toml").read_text()
    inside_osw = re.search(r'^name = "OSWitness"$', lakefile.split("[[")[0], re.M)
    names = ["lakefile.toml", "lake-manifest.json"]
    texts = {n: (root / n).read_text() for n in names}
    if inside_osw:
        if tag or osw:
            raise Stop("OSWitness itself takes only --isaw REV")
        rev = sealed(rows, "IsaWitness", isaw)[1]
        old = repin(texts, "IsaWitness", rev)
        texts["tools/gates.py"] = once(rf'(^ISAWITNESS_PIN = "){old}("$)', rev, (root / "tools/gates.py").read_text(), "ISAWITNESS_PIN in tools/gates.py")
        follow = []
    else:
        if not re.fullmatch(r"v\d+\.\d+(\.\d+)?", tag or ""):
            raise Stop("give the name of the release, like v0.24")
        _, osw, store = sealed(rows, "OSWitness", osw)
        if git(store, "rev-parse", "HEAD").strip() != osw:
            raise Stop(f"{store} does not hold OSWitness {osw}")
        uses = in_lakefile((store / "lakefile.toml").read_text(), "IsaWitness")
        isaw = sealed(rows, "IsaWitness", isaw or uses)[1]
        if isaw != uses:
            raise Stop(f"OSWitness {osw[:12]} uses IsaWitness {uses[:12]}, not {isaw[:12]}. Lake takes one version only")
        index = root / "tools/owner-index.tsv"
        r = subprocess.run([sys.executable, "-B", "tools/owner-draft.py", "."], cwd=root, capture_output=True, text=True)
        if r.returncode or r.stdout != index.read_text():
            raise Stop(f"records.tsv or tools/owner-index.tsv was out of date before this change. Repair and commit that first:\n{r.stdout}{r.stderr}")
        repin(texts, "IsaWitness", isaw)
        repin(texts, "OSWitness", osw)
        texts["tools/release.tsv"] = release((root / "tools/release.tsv").read_text(), tag, {"IsaWitness": isaw, "OSWitness": osw})
        lock = hashlib.sha256((store / "deploy/lock.tsv").read_bytes()).hexdigest()
        tables = [p for n in EVIDENCE for p in sorted(root.glob(f"CertiFFI/Programs/*/Evidence/{n}"))]
        for path in tables:
            name = str(path.relative_to(root))
            texts[name] = evidence(path.read_text(), name, tag, lock)
        # owner-draft.py writes the records of every program, also of one without these tables
        follow = [str(p.relative_to(root)) for p in sorted(root.glob("CertiFFI/Programs/*/Evidence/records.tsv"))] + ["tools/owner-index.tsv", "tools/lock.tsv"]
    before = {n: (root / n).read_bytes() for n in [*texts, *follow]}
    try:
        for name, text in texts.items():
            (root / name).write_bytes(text.encode())
        if follow:
            for command in (["tools/owner-draft.py", "--write", "."], ["tools/relock.py"]):
                r = subprocess.run([sys.executable, "-B", *command], cwd=root, capture_output=True, text=True)
                if r.returncode:
                    raise Stop(f"{command[0]}: {(r.stderr or r.stdout).strip()}")
            try:   # only now: OSWitness compares its own lock with the new rows
                same_requirements(root, store)
            except (ValueError, KeyError) as e:
                raise Stop(f"this OSWitness needs more than new pins: {e}")
        after = {n: (root / n).read_bytes() for n in before}
        for name in follow:   # these three hold checksums. Nothing may move there that was not moved here
            old, new = rows_of(before[name]), rows_of(after[name])
            base = name.rpartition("/")[0]
            other = [k[1] for k in sorted(old.keys() | new.keys()) if len(k) == 2 and old.get(k) != new.get(k)
                     and k[1] not in before and f"{base}/{k[1]}" not in before]
            if other:
                raise Stop(f"{name} was out of date before this change: {', '.join(other[:5])}. Repair and commit that first")
        changed = {line[3:] for line in git(root, "status", "--porcelain", "--untracked-files=no").splitlines()}
        if not changed <= set(before):
            raise Stop(f"other files changed, too: {', '.join(sorted(changed - set(before)))}")
    except BaseException:
        for name, data in before.items():
            (root / name).write_bytes(data)
        raise
    return {n: (before[n], after[n]) for n in before if before[n] != after[n]}


def show(changes):
    for name, (old, new) in sorted(changes.items()):
        print(name)
        old, new = old.decode().splitlines(), new.decode().splitlines()
        for a, b in zip(old, new):
            if a != b:
                print(f"  - {a}\n  + {b}")
    lines = sum(a != b for old, new in changes.values() for a, b in zip(old.decode().splitlines(), new.decode().splitlines()))
    print(f"{len(changes)} files, {lines} lines" if changes else "Nothing to change: these versions stand here already")


def checkout(folder, package):
    folder = Path(folder).resolve()
    lakefile = folder / "lakefile.toml"
    if not lakefile.is_file() or not re.search(rf'^name = "{package}"$', lakefile.read_text().split("[[")[0], re.M):
        raise Stop(f"{folder} is no checkout of {package}")
    if not (folder / ".lake/build/lib/lean").is_dir():
        raise Stop(f"{folder} is not built. Run `lake build` there first: all of {package} takes hours, and here Lake would start it without asking")
    return folder


def entry(package, folder, config="lakefile.toml"):
    return {"type": "path", "scope": "", "name": package, "manifestFile": "lake-manifest.json", "inherited": False, "dir": str(folder), "configFile": config}


def trial(root, isaw, osw=None):
    if (root / ".lake/phasec-prep-owned").exists() or git(root, "rev-parse", "--abbrev-ref", "HEAD").strip() in ("master", "main"):
        raise Stop(f"{root} is no work copy: lands are built here. Make one with `git worktree add`")
    isaw = checkout(isaw, "IsaWitness")
    packages = [entry("IsaWitness", isaw), entry("IsaWitnessModel", isaw / "model"),
                entry("IsaWitnessRuntime", isaw / "model/runtime", "lakefile.lean")]
    if osw:
        packages.append(entry("OSWitness", checkout(osw, "OSWitness")))
    version = json.loads((root / "lake-manifest.json").read_text())["version"]
    (root / ".lake").mkdir(exist_ok=True)
    (root / OVERRIDE).write_text(json.dumps({"version": version, "packages": packages}, indent=1) + "\n")
    print(f"`lake build` in {root} now uses {isaw}, commit {git(isaw, 'rev-parse', 'HEAD')[:12]}, NOT SEALED")
    if not osw:
        print("OSWitness is still the sealed one, and nobody can write there. If Lake wants to build it again, give your own checkout with --osw DIR")
    print(f"The pins are as before, so this can't be landed: the land refuses a checkout with {OVERRIDE}, and a version that is not in the registry.\n"
          "When IsaWitness is sealed: `tools/pins.py back`, then `tools/pins.py take`")


def back(root):
    if (root / OVERRIDE).exists():
        (root / OVERRIDE).unlink()
        print(f"{root} uses the versions of lake-manifest.json again")
    else:
        print("Nothing to do: no other version is in use here")


def main():
    cli = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    cli.add_argument("--root", type=Path, default=Path("."), help="the checkout, if it is not this folder")
    sub = cli.add_subparsers(dest="what", required=True)
    p = sub.add_parser("take")
    p.add_argument("tag", nargs="?")
    p.add_argument("--osw")
    p.add_argument("--isaw")
    p = sub.add_parser("try")
    p.add_argument("dir")
    p.add_argument("--osw")
    sub.add_parser("back")
    opts = cli.parse_args()
    root = opts.root.resolve()
    try:
        if opts.what == "take":
            show(take(root, opts.tag, opts.osw, opts.isaw))
        elif opts.what == "try":
            trial(root, opts.dir, opts.osw)
        else:
            back(root)
    except (Stop, OSError) as e:
        sys.exit(f"NOTHING CHANGED: {e}")


if __name__ == "__main__":
    main()
