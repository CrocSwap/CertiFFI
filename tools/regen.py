#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check the owner registries and reproduce generated files from local inputs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

CATALOG = "tools/regen.tsv"
PROGRAMS = "CertiFFI/Programs"


def require(ok, why):
    if not ok:
        raise ValueError(why)


def safe(root, name):
    require(re.fullmatch(r"[\w.+@/-]+", name, re.ASCII)
            and not any(p in ("", ".", "..") for p in name.split("/")), f"unsafe path {name!r}")
    path = root / name
    require(path.resolve() == path and not path.is_symlink(), f"linked path {name}")
    return path


def digest(path):
    require(path.is_file() and path.stat().st_nlink == 1 and path.stat().st_size
            and not path.stat().st_mode & 0o111,
            f"missing, empty, executable or linked output {path}")
    return hashlib.sha256(path.read_bytes()).hexdigest()


def rows(path, header):
    require(path.is_file(), f"missing {path}")
    raw = path.read_bytes().decode("utf-8")
    require(raw.startswith(header + "\n") and raw.endswith("\n") and "\r" not in raw,
            f"bad header or newline in {path}")
    data = [line.split("\t") for line in raw[:-1].split("\n")[1:]]
    require(data and all(len(r) == len(header.split("\t")) for r in data), f"bad rows in {path}")
    return data


def manifests(root):
    found = {}
    for p in sorted(root.glob(PROGRAMS + "/*/Inputs/regen.tsv")):
        owner = p.parents[1].name
        name = str(p.relative_to(root))
        require(re.fullmatch("[A-Za-z][A-Za-z0-9_]*", owner)
                and safe(root, name).is_file(), f"invalid manifest {name}")
        found[owner] = name
    require(found, "no owner manifests")
    return found


def catalog_text(root):
    pins = [hashlib.sha256(owner.encode() + b"\0" + (root / manifest).read_bytes()).hexdigest()
            for owner, manifest in manifests(root).items()]
    return "sha256\n" + "".join(pin + "\n" for pin in sorted(pins))


def registry(root):
    catalog = safe(root, CATALOG)
    require(catalog.is_file() and catalog.read_bytes() == catalog_text(root).encode(),
            "stale, duplicate or unregistered manifest in " + CATALOG)
    result = {}
    for owner, manifest in manifests(root).items():
        prefix = f"{PROGRAMS}/{owner}/"
        require(re.fullmatch("[A-Za-z][A-Za-z0-9_]*", owner)
                and manifest == prefix + "Inputs/regen.tsv", "invalid owner manifest path")
        driver = prefix + "Checks/generate.py"
        require(safe(root, driver).is_file(), f"missing generator {driver}")
        outputs = {}
        for script, name, sha in rows(safe(root, manifest), "generator\tpath\tsha256"):
            require(script == driver, f"unknown generator {script}")
            safe(root, name)
            require(name[len(prefix):].split("/")[0] not in ("Inputs", "Checks", "Evidence")
                    or name.startswith(prefix + "Inputs/facts/"), f"reserved output {name}")
            require(name.startswith(prefix) and (re.fullmatch(
                r"(?:[A-Za-z]\w*/)*[A-Za-z]\w*\.lean", name[len(prefix):])
                or re.fullmatch(r"Inputs/facts/[A-Za-z]\w*\.tsv", name[len(prefix):])),
                f"unexpected output path {name}")
            require(name not in outputs and re.fullmatch("[0-9a-f]{64}", sha),
                    f"duplicate output or invalid digest {name}")
            outputs[name] = sha
        require(list(outputs) == sorted(outputs), f"unsorted {manifest}")
        recipe = safe(root, prefix + "Inputs/recipe.json")
        require(json.loads(recipe.read_bytes())["outputs"] == list(outputs),
                f"recipe and {manifest} disagree")
        result[driver] = outputs
    return result


def untracked(root, names):
    git = ["git", "-C", str(root)]
    top = subprocess.run(git + ["rev-parse", "--show-toplevel"], capture_output=True, text=True)
    if top.returncode or Path(top.stdout.strip()).resolve() != root:
        require(not os.path.lexists(root / ".git"), "cannot read Git index")
        return  # Exported archive. The admission hook checks the commit separately.
    tracked = subprocess.check_output(git + ["ls-files", "-z"]).split(b"\0")
    bad = names.intersection(map(os.fsdecode, tracked))
    require(not bad, f"tracked generated outputs: {sorted(bad)[:3]}")
    ignored = subprocess.run(git + ["check-ignore", "-z", "--stdin"], check=True,
                             input=b"".join(os.fsencode(n) + b"\0" for n in names), stdout=subprocess.PIPE)
    require(names == set(map(os.fsdecode, ignored.stdout.split(b"\0")[:-1])), "unignored output")


def default_inputs_path():
    env = os.getenv("CF_REGEN_INPUTS")
    if env:
        return Path(env)
    cand = Path(os.getenv("CF_INPUTS_DIR", str(Path.home() / ".cache" / "certiffi-inputs"))).expanduser() / "inputs.local"
    if cand.is_file() and not cand.is_symlink():
        return cand.resolve()
    return Path("inputs.local")


def input_args(path):
    if not path.is_absolute() and path == Path("inputs.local"):
        path = default_inputs_path()
    require(path.is_absolute() and path.is_file() and not path.is_symlink(),
            "use an absolute path to a regular inputs.local via --inputs or CF_REGEN_INPUTS (or run: python3 tools/fetch-inputs.py)")
    flags = {}
    for line in path.read_text().splitlines():
        key, value = line.split("\t")
        require(re.fullmatch(r"--[a-z][a-z0-9-]*", key) and key not in flags
                and key != "--out" and Path(value).is_absolute(), f"invalid input {key}")
        flags[key] = value
    require(flags, "empty input list")
    return [f"{key}={value}" for key, value in flags.items()]


def staged(tree, expected):
    seen = set()
    dirs = {d for name in expected for d in Path(name).parents}
    require(tree.is_dir() and not tree.is_symlink(), "missing or linked output tree")
    for item in tree.rglob("*"):
        rel = item.relative_to(tree)
        require(not item.is_symlink(), f"linked output {rel}")
        if item.is_dir():
            require(rel in dirs, f"extra directory {rel}")
        else:
            name = str(rel)
            require(name in expected, f"extra output {name}")
            require(digest(item) == expected[name], f"wrong generated digest {name}")
            seen.add(name)
    require(seen == set(expected), f"missing generated outputs: {sorted(set(expected) - seen)[:3]}")


def reproduce(root, drivers, args, install):
    verify_inputs(root)
    with tempfile.TemporaryDirectory() as tmp:
        pending = {}
        for i, (script, outputs) in enumerate(drivers.items()):
            tree = Path(tmp) / str(i)
            subprocess.run([sys.executable, "-I", "-B", str(root / script), *args, "--out", str(tree)],
                           cwd=tmp, check=True, timeout=120, stdout=sys.stderr)
            staged(tree, outputs)
            for name, sha in outputs.items():
                target = safe(root, name)
                if install and not target.exists():
                    pending[name] = (tree / name, sha)
                else:
                    require(digest(target) == sha and target.read_bytes() == (tree / name).read_bytes(),
                            f"stale generated output {name}")
        # No writes until every owner and every existing output has passed. Link
        # a complete temporary file into place, refusing to replace an existing file.
        for name, (source, sha) in pending.items():
            dest = safe(root, name)
            dest.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.NamedTemporaryFile(dir=dest.parent) as f:
                f.write(source.read_bytes())
                f.flush()
                require(digest(Path(f.name)) == sha, f"install failed {name}")
                os.link(f.name, dest)


def inventory(root):
    """All owner inputs/checks and tool scripts, excluding only reproducible outputs."""
    drivers = registry(root)
    names = {n for outputs in drivers.values() for n in outputs}
    untracked(root, names)
    required = {CATALOG, "tools/regen.py", "tools/relock.py", "tools/lockmerge.py",
                "tools/landcheck", ".gitignore"}
    # C-flow and C-srcpin execute scripts in Spec directly.
    scripts = ("tools", PROGRAMS + "/*/Spec")
    for pattern in (*scripts, PROGRAMS + "/*/Checks", PROGRAMS + "/*/Inputs"):
        for base in root.glob(pattern):
            safe(root, str(base.relative_to(root)))
            for p in base.rglob("*"):
                rel = str(p.relative_to(root))
                require(not p.is_symlink(), f"linked lock input {rel}")
                if p.is_dir() or rel in names:
                    continue
                if "__pycache__" in p.parts and p.suffix == ".pyc":
                    continue
                if pattern not in scripts or p.suffix in (".py", ".sh", ".in"):
                    require(p.is_file(), f"not a regular lock input {rel}")
                    required.add(rel)
    for path in root.glob(PROGRAMS + "/*/.gitignore"):
        required.add(str(path.relative_to(root)))
    for path in root.glob(PROGRAMS + "/*/Evidence/records.tsv"):
        required.add(str(path.relative_to(root)))
    return names, required


def lock_rows(root, canonical=True):
    data = rows(safe(root, "tools/lock.tsv"), "kind\tpath\tsha256")
    if canonical:
        require(data == sorted(data), "unsorted lock.tsv")
    seen = set()
    for kind, name, sha in data:
        require((kind == "file" and re.fullmatch("[a-f0-9]{64}", sha))
                or (kind == "frozen" and sha == "-"), f"bad lock row {name}")
        safe(root, name.rstrip("/") if kind == "frozen" else name)
        require(name not in seen and name != "tools/lock.tsv", f"invalid or duplicate lock row {name}")
        seen.add(name)
    return data


def verify_inputs(root):
    """Check the locked local generators and recipes before running an owner script."""
    generated, required = inventory(root)
    locked = {name: sha for kind, name, sha in lock_rows(root) if kind == "file"}
    require(not generated.intersection(locked), "generated path locked as a source")
    # Deleted scripts no longer appear in a directory scan.
    required.update(name for name in locked if name.endswith((".py", ".sh")))
    for name in sorted(required):
        require(name in locked, f"unlocked generator input {name}")
        path = safe(root, name)
        require(path.is_file() and hashlib.sha256(path.read_bytes()).hexdigest() == locked[name],
                f"changed generator input {name}")


def main():
    cli = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    cli.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    cli.add_argument("--inputs", type=Path, default=os.getenv("CF_REGEN_INPUTS", "inputs.local"))
    mode = cli.add_mutually_exclusive_group(required=True)
    for name in ("install", "check", "inventory", "catalog"):
        mode.add_argument("--" + name, action="store_true")
    opt = cli.parse_args()
    root = opt.root.resolve()
    if opt.catalog:
        print(catalog_text(root), end="")
        return
    if opt.inventory:
        names, required = inventory(root)
        print(json.dumps([sorted(names), sorted(required)]))
        return
    drivers = registry(root)
    names = {n for outputs in drivers.values() for n in outputs}
    untracked(root, names)
    reproduce(root, drivers, input_args(opt.inputs), opt.install)
    print(f"Verified {len(names)} generated outputs")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, subprocess.SubprocessError) as exc:
        sys.exit(f"regen: {exc}")
