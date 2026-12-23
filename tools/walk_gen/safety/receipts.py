# SPDX-License-Identifier: Apache-2.0
"""Static listing evidence. Direct destinations do not discharge loop or call contracts."""

from hashlib import sha256
import json
from pathlib import Path
import re

from ..encodings import decode, require
from ..kernel_encodings import ALL_ENCODINGS
from ..render import flow, module, operand


def _targets(row, pc, i):
    return tuple((pc + 4 * (j - i)) % (1 << 64) for j in row.targets)


def claims(row, pc, i):
    """i is a word index in the extent, not the extent ID on the wire."""
    require(0 <= pc < 1 << 64 and pc % 4 == 0 and i >= 0, "invalid word address")
    fields = " ".join(map(str, row.fields))
    result = {("word", 0, "decode"): f"decode {row.word:08x} as {row.tag} {fields}".rstrip()}
    if row.flow in ("jump", "call", "branch"):
        # A call's second address is the link. It is not an immediate edge.
        for j, addr in enumerate(_targets(row, pc, i)[:2 if row.flow == "branch" else 1]):
            result["edge", j, "target"] = f"edge {j} from {pc:016x} to {addr:016x}"
    return result


def _fact(name, extent, i, row):
    # A constant listing is used only at this one index. A missing decode
    # anywhere else in the extent therefore cannot earn any coverage.
    base = extent["va"]
    pc = base + 4 * i
    op = operand(row)
    text = (f"⟨{base:#x}#64, {extent['size'] // 4}, fun _ => {row.word:#010x}#32, "
            f"fun _ => {op}, fun _ => {flow(row)}⟩")
    valid = f"Text.ValidAt {text} {i}"
    if row.flow in ("jump", "call", "branch"):
        targets = " ".join(f"{a:#x}#64" for a in _targets(row, pc, i))
        dest = f"Op.destinations {pc:#x}#64 ({op}) = .{row.flow} {targets}"
        return (f"theorem {name} :\n    {valid} ∧\n    {dest} := by\n"
                "  constructor\n  · constructor <;> decide +kernel\n  · decide +kernel\n")
    return f"theorem {name} :\n    {valid} := by\n  constructor <;> decide +kernel\n"


def _local(root, name):
    root = Path(root).resolve()
    require(not Path(name).is_absolute(), "absolute artifact")
    path = (root / name).resolve(strict=True)
    require(root in path.parents and path.is_file(), "artifact outside run root")
    return path


def _json(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False)


def render(manifest, tool, root):
    """Return the exact module, source and proposed sites from this pinned input."""
    require(manifest["v"] == 1 and re.fullmatch("[0-9a-f]{64}", tool), "invalid version or tool")
    data = _local(root, manifest["elf"]).read_bytes()
    require(sha256(data).hexdigest() == manifest["sha256"], "ELF digest mismatch")
    ns = "CertiFFI.Programs.Corpus.Gen"
    label = "V" + sha256(_json([manifest, tool]).encode()).hexdigest()
    facts, sites, seen = [], [], set()
    for extent in manifest["extents"]:
        idx, start, base, size = (extent[k] for k in ("i", "file", "va", "size"))
        require(all(type(n) is int and n >= 0 for n in (idx, start, base, size))
                and size > 0 and size % 4 == base % 4 == 0 and idx not in seen
                and base + size <= 1 << 64 and start + size <= len(data), "invalid extent")
        seen.add(idx)
        for off in range(0, size, 4):
            i = off // 4
            word = int.from_bytes(data[start + off:start + off + 4], "little")
            try:
                row = decode("extent", i, word, encodings=ALL_ENCODINGS, allow_dit_sys=True)
            except ValueError:
                continue
            name = f"site{idx}_{off}"
            facts.append(_fact(name, extent, i, row))
            for (kind, index, goal), claim in claims(row, base + off, i).items():
                sites.append((dict(v=1, id=manifest["id"], type="row", i=idx, off=off,
                                   word=f"{word:08x}", kind=kind, index=index, guard="all",
                                   goal=goal, shape=row.tag, claim=claim),
                              f"{ns}.{label}.{name}"))
    source = module(ns, label, ["CertiFFI.Card.Walk.Listing"], "\n".join(facts))
    return f"{ns}.{label}", source, sites


def _metadata(name, source, manifest, tool):
    return dict(module=name, source=sha256(source.encode()).hexdigest(),
                tool=tool, manifest=sha256(_json(manifest).encode()).hexdigest(),
                command=["lake", "build", name])


def _proven(sites, manifest, tool, log, digest):
    return [dict(site, sha256=manifest["sha256"], tool=tool, status="proved", reason="",
                 depends=[], evidence=dict(decl=decl, log=log, sha256=digest))
            for site, decl in sites]


def _key(row):
    return tuple(row[k] for k in ("id", "i", "off", "kind", "index", "guard", "goal"))


def join(rows, manifest, tool, path, root):
    """Reconstruct every proposed fact and match a keeper-produced Lake transcript.

    The keeper runs the trusted builder in a private checkout. Digests bind its
    outputs to this invocation. They cannot authenticate an untrusted builder.
    """
    name, source, sites = render(manifest, tool, root)
    from .wire import _unique
    receipts = [json.loads(line, object_pairs_hook=_unique)
                for line in Path(path).read_text(encoding="utf-8").splitlines()]
    if not receipts:
        require(not sites, "missing proof rows")
        return list(rows)
    log = receipts[0]["evidence"]["log"]
    data = _local(root, log).read_bytes()
    header, transcript = data.split(b"\n", 1)
    require(header == _json(_metadata(name, source, manifest, tool)).encode(),
            "proof bundle mismatch")
    require(re.fullmatch(rb"Build completed successfully \([0-9]+ jobs?\)\.",
                         transcript.rstrip().split(b"\n")[-1]), "incomplete Lake build")
    expected = _proven(sites, manifest, tool, log, sha256(data).hexdigest())
    require(_json(receipts) == _json(expected), "unexpected proof rows")
    proofs = {_key(r): r for r in expected}
    result, seen = [], set()
    for row in rows:
        key = _key(row)
        require(key not in seen, "duplicate wire key")
        seen.add(key)
        proof = proofs.pop(key, None)
        if proof is None:
            result.append(row)
            continue
        replacement = dict(row, status="proved", reason="", depends=[], evidence=proof["evidence"])
        require(row["status"] == "gap" and row["evidence"] is None
                and _json(dict(replacement, tool=tool, sha256=manifest["sha256"])) == _json(proof),
                "wire row does not match checked input")
        result.append(replacement)
    require(not proofs, "evidence absent from driver inventory")
    return result


def build(manifest, tool, root, checkout):
    """Run in a dedicated real checkout. Keep failed logs and emit no rows on error."""
    import subprocess

    name, source, sites = render(manifest, tool, root)
    meta = _metadata(name, source, manifest, tool)
    lean = Path(checkout).joinpath(*name.split(".")).with_suffix(".lean")
    lean.parent.mkdir(parents=True, exist_ok=True)
    if lean.exists():
        require(lean.read_bytes() == source.encode(), "module name collision")
    else:
        with lean.open("xb") as f:
            f.write(source.encode())
    stem = name.split(".")[-1]
    with (Path(root) / (stem + ".lean")).open("xb") as out:
        out.write(source.encode())
    logfile = Path(root) / (stem + ".log")
    with logfile.open("xb") as output:
        output.write((_json(meta) + "\n").encode())
        output.flush()
        subprocess.run(meta["command"], cwd=checkout, stdout=output,
                       stderr=subprocess.STDOUT, check=True)
    digest = sha256(logfile.read_bytes()).hexdigest()
    path = Path(root) / (stem + ".jsonl")
    with path.open("x") as out:
        for receipt in _proven(sites, manifest, tool, logfile.name, digest):
            print(_json(receipt), file=out)
    return path
