# SPDX-License-Identifier: Apache-2.0
"""One v1 variant per invocation. Report candidates separately from checked receipts."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import sys

from ..encodings import decode, require
from ..kernel_encodings import ALL_ENCODINGS


def _unique(items):
    result = dict(items)
    require(len(result) == len(items), "duplicate JSON key")
    return result


def _nat(x):
    return type(x) is int and x >= 0


def validate(m, root, tool):
    require(m.get("v") == 1 and type(m["v"]) is int, "expected manifest v1")
    require(isinstance(m["id"], str) and m["id"], "missing variant id")
    require(re.fullmatch("[0-9a-f]{64}", tool), "invalid tool digest")
    name = Path(m["elf"])
    path = (root / name).resolve()
    require(not name.is_absolute() and path.is_relative_to(root), "ELF outside run root")
    data = path.read_bytes()
    require(hashlib.sha256(data).hexdigest() == m["sha256"], "ELF digest mismatch")
    require(data[:7] == b"\x7fELF\x02\x01\x01", "expected little-endian ELF64")
    typ, machine, version, entry, phoff, shoff = struct.unpack_from("<HHIQQQ", data, 16)
    require((typ, machine, version) == (2, 183, 1), "expected linked AArch64 executable")
    phsize, phnum, shsize, shnum = struct.unpack_from("<HHHH", data, 54)
    require(phsize == 56 and shsize == 64 and shnum, "invalid ELF header sizes")
    segments = []
    for j in range(phnum):
        kind, flags, off, va, _, size = struct.unpack_from("<IIQQQQ", data, phoff + j * phsize)
        if kind == 1 and flags & 1:
            require(off + size <= len(data), "truncated executable segment")
            segments.append((off, va, size))
    sections = [struct.unpack_from("<IIQQQQIIQQ", data, shoff + j * shsize)
                for j in range(shnum)]
    for _, kind, flags, _, _, size, _, target, _, _ in sections:
        if kind in (4, 9) and size:
            require(target and target < shnum and not sections[target][2] & 4,
                    "unresolved text relocation")
    require(isinstance(m["extents"], list) and m["extents"], "missing function extents")
    seen, ranges = {}, []
    for e in m["extents"]:
        i, f, v, n = (e[k] for k in ("i", "file", "va", "size"))
        require(all(map(_nat, (i, f, v, n))) and i not in seen, "invalid extent")
        require(n and (n | f | v) % 4 == 0 and v+n <= 2**64, "invalid instruction range")
        require(any(0 <= f-a == v-b and f+n <= a+c for a, b, c in segments),
                "extent outside executable mapping")
        seen[i] = v, n
        ranges.append((v, v+n))
    ranges.sort()
    require(all(a[1] <= b[0] for a, b in zip(ranges, ranges[1:])), "overlapping extents")
    i, off = m["entry"]
    require(_nat(i) and i in seen and _nat(off) and off % 4 == 0 and off < seen[i][1]
            and seen[i][0]+off == entry, "entry mismatch")
    return path, data


def operands(text):
    """GNU aliases, outer commas only. A post-index offset is its own operand."""
    level = start = 0
    result = []
    for i, c in enumerate(text):
        if c in "[{":
            level += 1
        elif c in "]}":
            level -= 1
            require(level >= 0, "unbalanced operands")
        elif c == "," and not level:
            result.append(text[start:i].strip())
            start = i+1
    require(level == 0, "unbalanced operands")
    if text.strip():
        result.append(text[start:].strip())
    return result


def listing(path):
    # Use the same pinned GNU spelling as the census. No external listing input.
    proc = subprocess.run(["objdump", "-dw", str(path)], text=True, capture_output=True,
                          env=dict(os.environ, LC_ALL="C"), check=True)
    result = {}
    for line in proc.stdout.splitlines():
        match = re.match(r"\s*([0-9a-f]+):\s+([0-9a-f]{8})\s+(\S+)(.*)", line)
        if match:
            addr, raw, op, args = match.groups()
            pc = int(addr, 16)
            require(pc not in result, "duplicate disassembly address")
            args = re.split(r"//|;|<", args, maxsplit=1)[0].strip()
            result[pc] = int(raw, 16), op, operands(args)
    return result


def census(m, data, asm, claims):
    for extent in m["extents"]:
        for off in range(0, extent["size"], 4):
            i = off // 4
            pc = extent["va"] + off
            w, = struct.unpack_from("<I", data, extent["file"] + off)
            raw, op, args = asm[pc]
            require(raw == w, "disassembly word mismatch")
            base = dict(v=1, id=m["id"], type="row", i=extent["i"], off=off,
                        word=f"{w:08x}", guard="all", status="gap", evidence=None)
            try:
                decoded = decode(str(extent["i"]), i, w, encodings=ALL_ENCODINGS,
                                 allow_dit_sys=True)
            except ValueError:
                decoded = None
            base["shape"] = decoded.tag if decoded else "unknown"
            facts = claims(decoded, pc, i) if decoded else {}
            dep = [m["id"], extent["i"], off, "word", 0, "all", "decode"]

            def gap(kind, index, goal, claim, reason):
                key = kind, index, goal
                needs = [] if kind in ("word", "function") else [dep]
                return dict(base, kind=kind, index=index, goal=goal,
                            claim=facts.get(key, claim), reason=reason, depends=needs)

            yield gap("word", 0, "decode", f"decode {w:08x} at {pc:016x}",
                      "no checked decoding receipt" if decoded else "undecodable")
            if not off:
                yield gap("function", 0, "frame", f"preserve frame at {pc:016x}",
                          "no ABI supplied" if m.get("abi") is None else "missing frame proof")
            for j, expr in enumerate(args):
                yield gap("operand", j, "transfer", f"{op} operand {j} transfer {expr}",
                          "missing checked operand transfer")
            if op == "ret":
                yield gap("return", 0, "resume", f"restore frame and resume from {pc:016x}",
                          "missing return and restoration evidence")
            call = op in ("bl", "blr")
            indirect = op in ("br", "blr")
            branch = op.startswith("b.") or op in ("cbz", "cbnz", "tbz", "tbnz")
            if call or branch or op in ("b", "br"):
                reason = "missing exhaustive indirect target set" if indirect else "missing edge proof"
                for j in range(2 if branch else 1):
                    yield gap("edge", j, "target", f"edge {j} from {pc:016x}", reason)
                if not call and not indirect:
                    dst = int(args[-1].split()[0], 16)
                    if extent["va"] <= dst <= pc:
                        yield gap("loop", 0, "target", f"loop invariant at {pc:016x} to {dst:016x}",
                                  "missing checked cursor invariant")
            if call:
                for goal in ("target", "arguments", "frame", "resume", "entry", "alias"):
                    yield gap("call", 0, goal, f"call {goal} at {pc:016x}",
                              reason if indirect else f"missing child {goal} proof")
            if op.startswith(("ld", "st")):
                lanes = 2 if op.startswith(("ldp", "stp", "ldnp", "stnp")) else 1
                for j in range(lanes):
                    for goal in ("span", "alignment", "permission"):
                        yield gap("access", j, goal, f"{op} lane {j} {goal} at {pc:016x}",
                                  "missing reached-state access evidence")


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--tool", required=True)
    parser.add_argument("--receipts", type=Path)
    args = parser.parse_args()
    m = {}
    rows = []
    reason = ""
    try:
        root = args.manifest.resolve().parent
        obj = json.loads(args.manifest.read_text(encoding="utf-8"), object_pairs_hook=_unique)
        require(isinstance(obj, dict), "expected one manifest object")
        m = obj
        path, data = validate(m, root, args.tool)
        from . import receipts
        rows = list(census(m, data, listing(path), receipts.claims))
        if args.receipts is not None:
            rows = receipts.join(rows, m, args.tool, args.receipts, root)
    except Exception as err:
        reason = f"{type(err).__name__}: {err}"
        print(reason, file=sys.stderr)
        rows = []
    receipt = dict(v=1, type="receipt", id=m.get("id"), sha256=m.get("sha256"),
                   tool=args.tool, status="error" if reason else "ok", reason=reason, rows=len(rows))
    with args.out.open("x", encoding="utf-8") as out:
        for r in (receipt, *rows):
            print(json.dumps(r, sort_keys=True), file=out)
    return int(bool(reason))
