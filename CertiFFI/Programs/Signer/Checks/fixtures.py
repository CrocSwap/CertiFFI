# SPDX-License-Identifier: Apache-2.0
"""Fill signer proof templates from the verified waypoint, ELF symbols and synthetic cases."""
from pathlib import Path
import re
import waypoint


def pair(load, mode, imm7, rt2, rn, rt):
    return (0b10101 << 27 | mode << 23 | load << 22 | (imm7 & 127) << 15 |
            rt2 << 10 | rn << 5 | rt)


def single(size, load, unsigned, reg, mode, imm9, rn, rt):
    return (size << 30 | 0b111 << 27 | unsigned << 24 | load << 22 |
            reg << 21 | (imm9 & 511) << 12 | mode << 10 | rn << 5 | rt)


def system(read, op0, op1, crn, crm, op2, rt):
    return (0b1101010100 << 22 | read << 21 | op0 << 19 | op1 << 16 |
            crn << 12 | crm << 8 | op2 << 5 | rt)


def synthetic():
    # These isolated cases have no dependency on a particular binary.
    return {
        "nop": system(0, 0, 3, 2, 0, 0, 31),
        "ditOff": system(0, 3, 3, 4, 2, 0, 31),
        "ditOn": system(0, 0, 3, 4, 1, 2, 31),
        "ditWrite": system(0, 3, 3, 4, 2, 5, 16),
        "ditRead": system(1, 3, 3, 4, 2, 5, 16),
        "svc": (0b11010100 << 24) | 1,
        "branchLink": (0b100101 << 26) | 2,
        "isc0": pair(1, 2, 1, 9, 0, 8),
        "isc42": (0b000101 << 26) | 4,
        "addZero": 0b10010001 << 24,
        "irqPair": pair(1, 2, 2, 9, 0, 8),
        "writeReady": single(3, 0, 1, 0, 0, 10, 0, 8),
        "SynLdpPost": pair(1, 1, 2, 9, 0, 8),
        "SynLdpPostSp": pair(1, 1, 2, 30, 31, 29),
        "SynLdpSp": pair(1, 2, 2, 9, 31, 8),
        "SynLdr1": single(3, 1, 1, 0, 2, 2, 0, 9),
        "SynLdr32": single(2, 1, 0, 1, 2, 39, 0, 9),
        "SynLdrImmPost": single(3, 1, 0, 0, 1, 16, 0, 9),
        "SynLdrImmPre": single(3, 1, 0, 0, 3, -16, 0, 9),
        "SynLdrPostSp": single(3, 1, 0, 0, 1, 16, 31, 9),
        "SynLdrReg": single(3, 1, 0, 1, 2, 39, 0, 9),
        "SynLdrRegU": single(3, 1, 0, 1, 2, 37, 0, 9),
        "SynLdrSp": single(3, 1, 1, 0, 2, 2, 31, 9),
        "SynLdur": single(3, 1, 0, 0, 0, -16, 0, 9),
        "SynLdurSp": single(3, 1, 0, 0, 0, -16, 31, 9),
        "SynLdurU": single(3, 1, 0, 0, 0, -15, 0, 9),
        "SynStpOff": pair(0, 2, 8, 9, 0, 8),
        "SynStpPre": pair(0, 3, -8, 9, 31, 8),
        "SynStpPreX": pair(0, 3, 8, 9, 1, 8),
        "SynStr1": single(3, 0, 1, 0, 0, 3, 0, 7),
        "SynStrImmPost": single(3, 0, 0, 0, 1, 16, 0, 7),
        "SynStrImmPre": single(3, 0, 0, 0, 3, -16, 0, 7),
        "SynStrPreSp": single(2, 0, 0, 0, 3, -16, 31, 7),
        "SynStrReg": single(3, 0, 0, 1, 2, 45, 0, 7),
        "SynStrRegN": single(3, 0, 0, 1, 2, 45, 0, 7),
        "SynStrSp": single(3, 0, 1, 0, 0, 3, 31, 7),
        "SynStur": single(3, 0, 0, 0, 0, -16, 0, 7),
    }


def fields(img, wp):
    values = synthetic()
    for prefix, sym in [("ltb", waypoint.COMPARE)]:
        words = img.words(sym)[1]
        values.update({prefix + str(i): w for i, w in enumerate(words)})
    for key, value in list(values.items()):
        for i, b in enumerate(value.to_bytes(4, "little")):
            values[f"{key}_byte{i}"] = b
    pc = wp["base"] + wp["off"]
    values.update(cardPC=pc, cardOff=wp["off"], arg0=wp["x"][0], arg1=wp["x"][1])
    _, _, leaves = waypoint.layout(wp["pages"])
    for key in ("cardPC", "arg0", "arg1"):
        va = values[key]
        values[key + "Pa"] = leaves[va & -4096] + va % 4096
    # Synthetic examples reuse page bases only. Offsets are local test choices.
    for index, (base, _) in enumerate(wp["pages"][:3]):
        offsets = ([0, 72, 73, 74, 75, 80, 92], [0, 256, 312, 320, 344, 352, 376, 384],
                   [0, 256, 320, 328, 336, 360])[index]
        for offset in offsets:
            values[f"page{index}_{offset}"] = base + offset
    return values


def kit_fields(img, base):
    """Use the current image entry and instruction with the verified launch base."""
    entry, words = img.words("signer_arena_seal_mark")
    size = img.sym("signer_arena_seal_mark", func=True)[1]
    span = max(seg["vaddr"] + seg["memsz"] for seg in img.loads)
    if (entry % 4 or size != 4 * len(words) or len(words) < 3
            or sum(seg["vaddr"] <= entry and entry + size <= seg["vaddr"] + seg["filesz"]
                   and bool(seg["flags"] & 1) for seg in img.loads) != 1):
        raise ValueError("invalid current image function extent")
    if base <= 0 or base % 4096 or base + span >= (1 << 55) or entry + size > span:
        raise ValueError("invalid current image placement")
    first = words[0]
    if first & 0x9f000000 != 0x90000000:
        raise ValueError("missing entry ADRP")
    return dict(kitBase=base, kitSpan=span, kitEntry=entry, kitDisplacement=size - 8,
                kitRd=first & 31, kitHi=(first >> 5) & 524287, kitLo=(first >> 29) & 3)


def clone_fields(img):
    """Require exactly one MOVZ X8,#220 followed by SVC #0 in executable _Fork."""
    start, words = img.words("_Fork")
    mov = 0xd2800000 | (220 << 5) | 8
    pairs = [i for i, pair in enumerate(zip(words, words[1:])) if pair == (mov, 0xd4000001)]
    if len(pairs) != 1:
        raise ValueError("expected one clone instruction pair in _Fork")
    i = pairs[0]
    pc = start + 4 * i
    if not any(seg["flags"] & 1 and seg["vaddr"] <= pc
               and pc + 8 <= seg["vaddr"] + seg["filesz"] for seg in img.loads):
        raise ValueError("clone instructions outside executable file data")
    return dict(clonePC=pc, cloneMov=words[i], cloneSvc=words[i + 1])


def seal_fields(img):
    """Resolve the wrapper return, literal loads, and relocated callback slots."""
    import factsloc
    call, = factsloc.bls(img, "main", "__wrap_secp256k1_ecdsa_sign")
    main, code = img.words("main")
    create, init = img.words("secp256k1_context_create")

    def address(pc, words, hi, lo, scale, op):
        adrp, use = words[hi], words[lo]
        if (adrp & 0x9f000000 != 0x90000000 or use >> 22 != op
                or adrp & 31 != (use >> 5) & 31):
            raise ValueError("unexpected seal ADRP or consumer")
        imm = ((adrp >> 5 & ((1 << 19) - 1)) << 2) | (adrp >> 29 & 3)
        pages = imm - (1 << 21) if imm >= 1 << 20 else imm
        addr = ((pc + hi * 4) & -4096) + pages * 4096 + (use >> 10 & 4095) * scale
        img.read(addr, 16)
        return addr

    src = [address(main, code, hi, lo, 16, 0x3dc00000 >> 22)
           for hi, lo in ((4, 7), (5, 8), (9, 11), (10, 13))]
    ctx, first, second = [address(create, init, i, i + 1, 1, 0x91000000 >> 22)
                          for i in (9, 23, 26)]
    if second != first + 16 or img.read(ctx, 192) is None:
        raise ValueError("unexpected context initializer")
    segment = img.loads[2]
    count = sum(segment["vaddr"] <= va < segment["vaddr"] + segment["memsz"]
                for va in img.relative)
    return dict(wrapperReturn=call + 4, messageLo=src[0], messageHi=src[1],
                dataLo=src[2], dataHi=src[3], contextInit=ctx, callback1=first,
                callback2=second, target1=img.relative[first], target2=img.relative[second],
                relroCount=count)



def _render_syn_tables(pages):
    tabs, slots, leaves = waypoint.layout(pages)
    items = sorted(slots.items())
    out = ["/-- Descriptor value at each table slot (0 off `slots`). -/",
           "def slot (a : Nat) : Nat :="]
    for i, (a, v) in enumerate(items):
        kw = "if" if i == 0 else "else if"
        out.append(f"  {kw} a = {a:#x} then {v:#x}")
    out.append("  else 0")
    out.append("")
    out.append("def slots : List Nat :=")
    out.append("  [" + ", ".join(f"{a:#x}" for a, _ in items) + "]")
    out.append("")
    out.append("/-- The table pages `(level, PA)`; the root is at PA 0. -/")
    out.append("def tabs : List (Nat × Nat) :=")
    out.append("  [" + ", ".join(f"({l}, {pa:#x})" for l, pa in tabs) + "]")
    out.append("")
    out.append("/-- The leaf pages: code, then data. -/")
    out.append("def leaves : List Nat :=")
    out.append("  [" + ", ".join(f"{leaves[va]:#x}" for va, _ in pages) + "]")
    out.append("")
    out.append(f"def tabEnd : Nat := {len(tabs) * 4096:#x}")
    return "\n".join(out)

def generate(img, raw, base, stage):
    wp = waypoint.parse(img, raw, base)
    values = fields(img, wp)
    values.update(kit_fields(img, base))
    values.update(seal_fields(img))
    values.update(clone_fields(img))
    root = Path(__file__).resolve().parents[1] / "Inputs" / "fixtures"
    templates = sorted(p for p in root.rglob("*") if p.is_file())
    if not templates or any(not p.name.endswith(".lean.in") for p in templates):
        raise ValueError("missing or unexpected fixture templates")

    def fill(m):
        key, fmt = m.groups()
        if key == "record" and not fmt:
            return waypoint.render(wp)
        if key == "syn_rw_tables" and not fmt:
            return _render_syn_tables([(wp["pages"][0][0], "r-xp"), (wp["pages"][1][0], "rw-p")])
        if key == "syn_ro_tables" and not fmt:
            return _render_syn_tables([(wp["pages"][0][0], "r-xp"), (wp["pages"][2][0], "r--p")])
        if fmt not in ("x", "02x", "08x", "X", "02X", "08X", "d"):
            raise ValueError("bad fixture format")
        return format(values[key], fmt)

    for template in templates:
        dest = stage / template.relative_to(root).with_suffix("")
        text = re.sub(r"@@(\w+)(?::(\w+))?@@", fill, template.read_text())
        if "@@" in text:
            raise ValueError("bad fixture placeholder")
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open("x") as out:
            out.write(text)
