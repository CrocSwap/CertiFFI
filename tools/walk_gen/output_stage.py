# SPDX-License-Identifier: Apache-2.0
"""Stage targets and quarantine unchanged obsolete outputs from a previous run."""
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

from .encodings import require
from .output_plan import checked_path


def _plain(path):
    require(path.resolve() == path and not path.is_symlink() and
            (not path.exists() or (path.is_file() and path.stat().st_nlink == 1)),
            f"unsafe path {path}")
    return path


def _digest(data):
    return hashlib.sha256(data).hexdigest()


def stage(plan, roots, *, incoming, root, work, baseline):
    """Never retire a file just because a smaller target omits it.

    Only previous ledger entries outside both the current registry and the
    prebuild inventory are eligible. Check all inputs before changing files.
    """
    files = plan.select(roots, incoming=incoming)
    base = Path(*plan.inputs.function.split("."))
    require(work.resolve() == work and root / ".lake" in work.parents, "unsafe staging directory")
    ledger = _plain(work / "staged.json")
    modules = _plain(work / "modules")
    known = json.loads(ledger.read_text()) if ledger.exists() else {}
    require(isinstance(known, dict), "invalid staging ledger")
    tracked = set(subprocess.check_output(["git", "ls-files", "-z"], cwd=root, text=True).split("\0"))
    target = {}
    for name, src in files.items():
        rel = str(base / checked_path(name))
        require(rel not in tracked, f"tracked destination {rel}")
        path = _plain(root / rel)
        raw = src.encode()
        if rel in baseline:
            require(path.is_file() and path.read_bytes() == raw, f"prebuild mismatch {rel}")
        elif path.exists():
            old = path.read_bytes()
            require(old == raw or _digest(old) == known.get(rel), f"refusing to overwrite local change {rel}")
        target[rel] = raw

    current = {str(base / name) for name in plan.registered()}
    retired = []
    for rel in sorted(known.keys() - current - set(baseline)):
        path = checked_path(rel)
        require(base in path.parents and rel not in tracked and
                str(path.parent.relative_to(base)) in ("Card/CTKernel/Standalone", "Card/CTKernel", "CTKernel/Gen"),
                f"unsafe retired module {rel}")
        src = _plain(root / rel)
        if src.exists():
            require(_digest(src.read_bytes()) == known[rel], f"modified obsolete module {rel}")
            retired.append(rel)
        del known[rel]

    work.mkdir(parents=True, exist_ok=True)
    if retired:
        archive = Path(tempfile.mkdtemp(prefix="retired-", dir=work))
        for rel in retired:
            dest = archive / rel
            dest.parent.mkdir(parents=True, exist_ok=True)
            (root / rel).rename(dest)
    for rel, raw in target.items():
        path = root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        if not path.exists() or path.read_bytes() != raw:
            path.write_bytes(raw)
        known[rel] = _digest(raw)
    ledger.write_text(json.dumps(known, sort_keys=True) + "\n")
    modules.write_text("".join(rel[:-5].replace("/", ".") + "\n" for rel in target))
    return files, retired
