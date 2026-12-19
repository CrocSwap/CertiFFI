# SPDX-License-Identifier: Apache-2.0
"""Instantiate the launch proofs from a verified image and its launch observation."""
import re
import struct
from pathlib import Path


def one(pattern, text):
    matches = re.findall(pattern, text, flags=re.MULTILINE)
    if len(matches) != 1:
        raise ValueError("expected one launch field")
    return matches[0]


def fields(img, observation, rseq):
    log = observation.decode("utf-8")
    base = int(one(r"^mode E lb ([0-9a-f]+)$", log), 16)
    off, sp = (int(v, 16) for v in one(
        r"^launch pc lb\+([0-9a-f]+) sp ([0-9a-f]+) pstate [0-9a-f]+$", log))
    if off != img.entry or base % 4096 or sp % 16 or not (0 < sp < 2**48):
        raise ValueError("invalid launch record")
    pc = base + off
    va = pc & -4096
    if not (0 < pc < 2**48 and pc % 4 == 0 and pc - va + 16 <= 4096):
        raise ValueError("invalid entry")
    page = bytearray(4096)
    filled = bytearray(4096)
    for seg in img.loads:
        addr = seg["vaddr"]
        start = max(addr, va - base)
        end = min(addr + seg["filesz"], va - base + 4096)
        if end <= start:
            continue
        i = start + base - va
        j = i + end - start
        if any(filled[i:j]) or not (seg["flags"] & 1):
            raise ValueError("unexpected mapping in entry page")
        page[i:j] = img.read(start, j-i)
        filled[i:j] = bytes([1]) * (j-i)
    raw = img.read(off, 16)
    if not all(filled[pc-va:pc-va+16]) or page[pc-va:pc-va+16] != raw:
        raise ValueError("entry not covered by executable load")
    words = struct.unpack("<4I", raw)
    # The three cycles use HINT #0 and two 64-bit MOVZs clearing FP and LR.
    hint = (0b1101010100 << 22) | (0b000011001 << 13) | 31
    movz = (1 << 31) | (2 << 29) | (0b100101 << 23)
    if words[:3] != (hint, movz | 29, movz | 30):
        raise ValueError("unsupported entry instruction or operand")
    pieces = [int.from_bytes(page[i:i+32], "little") for i in range(0, 4096, 32)]
    if b"".join(piece.to_bytes(32, "little") for piece in pieces) != page:
        raise ValueError("bad page packing")
    values = dict(base=base, entry=pc, page=va, pageNo=va//4096, sp=sp,
                  offset=off, pageOffset=va-base)
    for label in ("vvar", "vdso", "stack"):
        lo, hi = one(rf"^E map ([0-9a-f]+)-([0-9a-f]+) .*\[{label}\]$", log)
        lo, hi = int(lo, 16), int(hi, 16)
        if not 0 < lo < hi <= 2**48:
            raise ValueError("invalid launch mapping")
        if label == "stack":
            if not lo <= sp < hi:
                raise ValueError("SP outside stack")
            values.update(stackLo=lo, stackHi=hi)
        else:
            values[label] = lo
    # The closed satisfiability example combines observations from two distinct runs.
    area = one(r"^RSEQ registration \(pre-seal=True\): area=0x([0-9a-f]+) len=32 flags=0 ",
               rseq.decode("utf-8"))
    values["rseqArea"] = int(area, 16)
    if not 0 < values["rseqArea"] < 2**48 or values["rseqArea"] % 32:
        raise ValueError("bad rseq registration")
    values["paddingEnd"] = pc - va - 1
    for k in range(4):
        slot = (va >> (39 - 9*k)) & 511
        values[f"index{k}"] = slot
        values[f"slot{k}"] = k * 4096 + slot * 8
        values[f"pc{k}"] = pc + 4*k
        values[f"word{k}"] = words[k]
    for k, v in enumerate(raw):
        values[f"within{k}"] = pc-va + k
        values[f"byte{k}"] = v
        values[f"pa{k}"] = 0x20000 + pc-va + k
    result = {name: hex(v) for name, v in values.items()}
    result["pieces"] = ",\n  ".join(map(hex, pieces))
    return result


def generate(img, observation, rseq, out):
    root = Path(__file__).resolve().parents[1] / "Inputs" / "launch"
    values = fields(img, observation, rseq)
    for template in sorted(root.rglob("*.lean.in")):
        dst = out / template.relative_to(root).with_suffix("")
        dst.parent.mkdir(parents=True, exist_ok=True)
        text = re.sub(r"@@(\w+)@@", lambda m: values[m[1]], template.read_text())
        if "@@" in text:
            raise ValueError("malformed launch substitution")
        with dst.open("x") as f:
            f.write(text)
