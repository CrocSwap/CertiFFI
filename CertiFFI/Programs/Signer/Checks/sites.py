# SPDX-License-Identifier: Apache-2.0
"""Resolve proof-site terms from verified signer inputs, including historical witnesses."""

import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

from factsloc import bls, bl_target, resolve

CHECKS = Path(__file__).resolve().parent
BASE = CHECKS.parent / "Inputs"
CARD = Path("CertiFFI/Programs/Signer/Function/Card/LessThanBit")
PROOFS = {CARD / "CT0Words.lean": "gen_ct0words.py",
          CARD / "CT0AsmWords.lean": "gen_ct0asm.py"}
TEMPLATES = BASE / "templates"
ISC = "lp_secp256k1_Secp256k1_Scalar_isCanonical"
LTB = "lp_secp256k1_Secp256k1_Words_lessThanBit"
MOD = "lp_secp256k1_Secp256k1_Words_scalarModulus"
ALLOC = "lean_alloc_small_object_core"
FREE = "lean_free_object"
DEC = "lean_dec_ref_cold"
TOKEN = re.compile(r"@site\{([a-zA-Z0-9_]+)(:dec)?\}")


def require(ok, why):
    if not ok:
        raise ValueError(why)


def function(img, name, length):
    entry, size, _ = img.sym(name, func=True)
    pc, words = img.words(name)
    require(entry == pc and pc % 4 == 0 and size == 4 * length and len(words) == length,
            f"unexpected function extent {name}")
    require(sum(p["vaddr"] <= pc and pc + size <= p["vaddr"] + p["filesz"]
                and bool(p["flags"] & 1) for p in img.loads) == 1,
            f"not uniquely executable {name}")
    require(b"".join(w.to_bytes(4, "little") for w in words) == img.read(pc, size),
            f"word round trip {name}")
    return pc, words


def instruction_fields(w):
    """Extract register, shift and immediate fields for the form encoders in the proofs."""
    if w >> 26 in (5, 37):
        v = w & ((1 << 26) - 1)
        return f"{hex(v) if v > 9 else v}#26"
    if w >> 24 == 84:
        positions = [(5, 19), (0, 4)]
    elif w >> 22 == 0b1101011001:
        positions = [(5, 5)]
    elif w >> 25 & 31 == 20:
        positions = [(31, 1), (15, 7), (10, 5), (5, 5), (0, 5)]
    elif w >> 24 & 63 == 57:
        positions = ([(30, 1)] if w >> 30 != 1 else []) + [(10, 12), (5, 5), (0, 5)]
    elif w >> 24 & 31 == 16:
        positions = [(29, 2), (5, 19), (0, 5)]
    elif w >> 24 & 31 == 17:
        positions = [(31, 1), (0, 5), (5, 5), (10, 12), (22, 1)]
    elif w >> 23 & 63 == 37:
        positions = [(31, 1), (21, 2), (5, 16), (0, 5)]
    elif w >> 23 & 63 in (36, 38):
        positions = [(31, 1), (22, 1), (16, 6), (10, 6), (5, 5), (0, 5)]
    elif w >> 24 & 31 in (10, 11):
        positions = [(31, 1), (22, 2), (16, 5), (10, 6), (5, 5), (0, 5)]
    elif w >> 21 & 255 == 0b11010100:
        return (f"{{ sf := {w >> 31}#1, Rm := {w >> 16 & 31}#5, cond := {w >> 12 & 15}#4, "
                f"Rn := {w >> 5 & 31}#5, Rd := {w & 31}#5 }}")
    else:
        raise ValueError("unsupported canonical operand form")
    args = []
    for pos, width in positions:
        v = w >> pos & ((1 << width) - 1)
        fmt = hex(v) if (width == 7 and v >= 64) or (width in (16, 19) and v > 9) else str(v)
        args.append(f"{fmt}#{width}")
    return "⟨" + ", ".join(args) + "⟩"


def canonical(img):
    pc, words = function(img, ISC, 57)
    vals = {"entry": pc}
    vals.update({f"firstByte{i}": b for i, b in enumerate(img.read(pc, 4))})
    vals.update({f"word{i}": w for i, w in enumerate(words)})
    calls = {25: ("alloc", ALLOC), 35: ("less", LTB), 41: ("free", FREE), 55: ("cold", DEC)}
    require([i for i, w in enumerate(words) if w >> 26 == 37] == list(calls),
            "unexpected direct calls")
    for index, (key, symbol) in calls.items():
        target = img.sym(symbol, func=True)[0]
        require(bl_target(words[index], pc + index * 4) == target, f"{key} call target")
        vals[key] = target
        vals[key + "Delta"] = (target - pc) % (1 << 64)
        vals[key + "Imm"] = words[index] % (1 << 26)
    adrp, load = words[27], words[29]
    require(adrp >> 31 and adrp >> 24 & 31 == 16 and adrp & 31 == 10,
            "expected page address in x10")
    require(load >> 22 == 997 and (load >> 5 & 31) == 10 and load & 31 == 10,
            "expected unsigned 64-bit load via x10 into x10")
    hi = adrp >> 5 & ((1 << 19) - 1)
    lo = adrp >> 29 & 3
    delta = (hi << 2) + lo
    if delta >= 1 << 20:
        delta -= 1 << 21
    site = pc + 4 * 27
    page = (site // 4096 + delta) * 4096
    scaled = load >> 10 & 4095
    got = resolve(img, ("gotrel", MOD))
    require(page + 8 * scaled == got, "modulus GOT operand")
    vals.update(adrpPC=site, page=page, pageHi=hi, pageLo=lo, scaled=scaled,
                within=8 * scaled, got=got, gotEnd=got + 8)
    calls = bls(img, "__wrap_secp256k1_ecdsa_sign", "secp256k1_ecdsa_sign")
    require(len(calls) == 2, "unexpected wrapper call count")
    seals = bls(img, "__wrap_secp256k1_ecdsa_sign", "v1_seal")
    require(len(seals) == 1 and calls[0] < seals[0] < calls[1], "expected a sealed call")
    vals["seal"] = calls[1] + 4
    vals["saved"] = vals["seal"] + 72
    return vals


def probes():
    """Independent synthetic replacements at the first instruction of historical witnesses."""
    def pair(wide, load, mode, base, delta):
        unit = 8 if wide else 4
        require(delta % unit == 0 and -64 <= delta // unit < 64, "pair stride")
        return ((int(wide) << 31) | (0b101 << 27) | (mode << 23) | (int(load) << 22)
                | ((delta // unit & 127) << 15) | (9 << 10) | (base << 5) | 8)

    def single(load, offset):
        return (0b1111100100 << 22) | (int(load) << 22) | ((offset // 8) << 10) | 8

    words = dict(branchLink=(0b100101 << 26) | 2, load=single(True, 8),
                 store=single(False, 320), pairPost=pair(True, True, 1, 0, 16),
                 pairOff=pair(True, False, 2, 0, 320), pairPre=pair(True, False, 3, 0, 320),
                 pairNarrow=pair(False, False, 2, 0, 32), pairSp=pair(True, False, 3, 31, 320))
    return {**words, **{f"{key}Byte{i}": b for key, w in words.items()
                       for i, b in enumerate(w.to_bytes(4, "little"))}}


def compare_effect(words, a, b):
    """Check the comparison fragment on a concrete pair, decoding its operands separately."""
    mask = (1 << 64) - 1
    regs, loads = {}, set()
    for i, w in enumerate(words):
        dst, rn, rm, shift = w & 31, w >> 5 & 31, w >> 16 & 31, w >> 10 & 63
        if i == len(words) - 1:
            require(w >> 10 == 0b1101011001011111000000 and rn == 30 and dst == 0, "return")
            continue
        if w >> 22 == 0b1010100101:  # LDP, signed offset with no writeback
            imm, rt2 = w >> 15 & 127, w >> 10 & 31
            require(rn in (0, 1) and imm in (1, 3) and (rn, imm) not in loads, "pair source")
            require(8 <= dst <= 14 and 8 <= rt2 <= 14 and dst != rt2, "pair destinations")
            loads.add((rn, imm))
            for r, j in [(dst, imm - 1), (rt2, imm)]:
                regs[r] = ((a, b)[rn] >> (64 * j)) & mask
            continue
        require(rn in regs, "undefined comparison operand")
        x = regs[rn]
        if i == len(words) - 2:
            require(w >> 22 == 0b1101001101 and dst == 0 and (w >> 16 & 63) == shift == 63,
                    "extract sign")
            regs[dst] = x >> shift
            continue
        require(8 <= dst <= 14 and rm in regs, "comparison register")
        y = regs[rm]
        opcode = w >> 21
        if opcode == 0b10001011100 and shift == 63:  # ADD with arithmetic shift
            value = x - (y >> 63)
        else:
            require(shift == 0, "unexpected logical shift")
            ops = {0b11001011000: x - y, 0b10001010000: x & y, 0b10001010001: x & ~y,
                   0b10101010000: x | y, 0b10101010001: x | ~y}
            require(opcode in ops, "unexpected comparison instruction")
            value = ops[opcode]
        regs[dst] = value & mask
    require(len(loads) == 4 and regs.get(0) == int(a < b), "comparison effect")


def operands(w, i):
    """Bit slices in the order of the respective form constructor."""
    if i == 34:
        fields = [(5, 5)]
    elif i == 33:
        fields = [(31, 1), (22, 1), (16, 6), (10, 6), (5, 5), (0, 5)]
    elif w >> 22 == 0b1010100101:
        fields = [(31, 1), (15, 7), (10, 5), (5, 5), (0, 5)]
    else:
        fields = [(31, 1), (22, 2), (16, 5), (10, 6), (5, 5), (0, 5)]
    args = [f"{w >> bit & ((1 << width) - 1)}#{width}" for bit, width in fields]
    return "⟨" + ", ".join(args) + "⟩"


def alu_form(word):
    """Lean form for the comparison's non-memory operations, after operand validation."""
    if word >> 22 == 0b1101001101:
        return "Bitfield.Ubfm"
    forms = {0b10001011100: "AddSubShift.Add", 0b11001011000: "AddSubShift.Sub",
             0b10001010000: "LogicalShift.And", 0b10001010001: "LogicalShift.Bic",
             0b10101010000: "LogicalShift.Orr", 0b10101010001: "LogicalShift.Orn"}
    require(word >> 21 in forms, "unexpected ALU form")
    return forms[word >> 21]


def comparison(img, v1, result):
    pc, words = function(img, LTB, 35)
    old_pc, prior = function(v1, LTB, 35)
    require(words == prior, "different comparison bodies")
    tests = [0, 1, (1 << 256) - 2]
    for n in range(63, 256, 64):
        tests.extend([(1 << n) - 1, 1 << n, (1 << (n + 1)) - 1])
    for a in tests:
        for b in tests:
            compare_effect(words, a, b)
    alu = {f"form{i}": alu_form(w) for i, w in enumerate(words[:-1]) if w >> 22 != 0b1010100101}
    require(len(alu) == 30, "arithmetic and logic word count")
    result.update(alu)
    loads = [i for i, w in enumerate(words[:-1]) if w >> 22 == 0b1010100101]
    require(len(loads) == 4, "comparison LDP count")
    result.update({f"pairIndex{j}": i for j, i in enumerate(loads)})
    result.update({f"fields{i}": operands(w, i) for i, w in enumerate(words)})
    result.update({f"ltb{i}": w for i, w in enumerate(words)})
    result.update({f"ltbByte{i}": b for i, b in enumerate(img.read(pc, 4))})
    for tag, addr in (("live", pc), ("old", old_pc)):
        seal = result[tag + "_seal"]
        base = (128 - addr) % (1 << 64)
        result[tag + "_ltbBase"] = base
        result[tag + "_ltbSaved"] = (base + seal) % (1 << 64)
    result["ltbLR"] = 128 + result["old_seal"]


def runtime(img, v1, result):
    """Bind the historical allocation, push and decrement paths and the current free path."""
    def code(tag, image, name, length, count):
        pc, words = function(image, name, length)
        result[tag + "Entry"] = pc
        result.update({f"{tag}Word{i}": w for i, w in enumerate(words[:count])})
        return pc, words

    alloc, a = code("alloc", v1, ALLOC, 33, 33)
    current, b = function(img, ALLOC, 33)
    require(a[:32] == b[:32], "allocation warm path changed")
    push, _ = code("push", v1, "lean_byte_array_push", 31, 31)
    dec, d = code("dec", v1, DEC, 80, 80)
    mf, m = code("decMi", v1, "mi_free", 33, 30)
    dec_v2, dv2 = code("decV2", img, DEC, 80, 80)
    free, f = code("free", img, FREE, 41, 29)
    other, n = code("freeMi", img, "mi_free", 33, 21)
    require(d[66] >> 26 == 37 and bl_target(d[66], dec + 4 * 66) == mf, "decrement BL")
    require(dv2[66] >> 26 == 37 and bl_target(dv2[66], dec_v2 + 4 * 66) == other, "decrement v2 BL")
    dec_callers = [
        ("lp_secp256k1_Secp256k1_Scalar_isCanonical", 1),
        ("lp_secp256k1___private_Secp256k1_ECDSA_0__Secp256k1_ECDSA_highBit", 2),
        ("lp_secp256k1_Secp256k1_FE_add", 1),
        ("lp_secp256k1_Secp256k1_FE_half", 1),
        ("lp_secp256k1_Secp256k1_FE_mul", 1),
    ]
    dec_sites = []
    for sym, expected_n in dec_callers:
        cs = bls(img, sym, DEC)
        require(len(cs) == expected_n, f"expected {expected_n} BLs to {DEC} in {sym}")
        dec_sites.extend(cs)
    for idx_s, spc in enumerate(dec_sites):
        w = int.from_bytes(img.read(spc, 4), "little")
        require(w >> 26 == 37 and bl_target(w, spc) == dec_v2, f"decrement site {idx_s} BL")
        result[f"decSite{idx_s}Word"] = w
    require(f[28] >> 26 == 5 and bl_target(f[28] | (1 << 31), free + 4 * 28) == other, "free B")
    require(m[6:8] == n[6:8], "shared mi_free register loads")
    result.update(allocShift=alloc - current, decGap=(mf - dec) // 4)
    # Only the push fixture still uses the synthetic W11 placement.
    base = 0xaaaad5a40000
    offset = push % 4096
    require(offset + 31 * 4 <= 4096, "fixture crosses a page")
    result.update(pushVa=base + push, pushVpn=(base + push) // 4096,
                  pushPa=32 * 4096 + offset, pushEnd=32 * 4096 + offset + 31 * 4)
    for tag, image, pc, words in (("dec", v1, mf, m), ("free", img, other, n)):
        adrp, load = words[0], words[3]
        require(adrp & 0x9f00001f == 0x90000008 and load & 0xffc003ff == 0xf9400108,
                "mi_free adrp/ldr registers")
        hi, lo = adrp >> 5 & 524287, adrp >> 29 & 3
        delta = (hi << 2) + lo
        delta -= (delta >> 20) << 21
        page = (pc // 4096 + delta) * 4096
        scaled = load >> 10 & 4095
        slot, size, _ = image.sym("_mi_page_map")
        require(size == 8 and page + 8 * scaled == slot, "mi_free page map")
        for name, value in dict(Page=page, PageHi=hi, PageLo=lo, Disp=delta * 4096,
                                Scaled=scaled, Offset=8 * scaled, Slot=slot, Limit=slot + 8,
                                MapVa=base + page, MapVpn=(base + page) // 4096).items():
            result[tag + name] = value


def loop_caller(img, result):
    """Resolve the direct caller, return instruction and two immutable arguments."""
    name = "lp_secp256k1_Secp256k1_PublicInverse_"
    calls = bls(img, name + "inverse", name + "loop")
    require(len(calls) == 1, "expected one direct loop call in inverse")
    pc = calls[0]
    entry, size, _ = img.sym(name + "inverse", func=True)
    require(entry <= pc - 36 and pc + 8 <= entry + size, "loop caller extent")
    ins = [int.from_bytes(img.read(pc + 4 * i, 4), "little") for i in range(-9, 2)]
    require(ins[9] >> 26 == 37 and bl_target(ins[9], pc) == result["loopEntry"],
            "loop BL target")
    result["loopReturn"] = pc + 4
    result["loopResume"] = ins[10]
    require(ins[4] & 0xffe0001f == 0x52800000, "loop counter MOVZ W0")
    result["loopCounter"] = ins[4] >> 5 & 0xffff
    for r, i in [(5, 0), (6, 2)]:
        adrp, add = ins[i:i + 2]
        require(adrp & 0x9f00001f == 0x90000000 | r and
                add & 0xffc003ff == 0x91000000 | r << 5 | r,
                f"expected ADRP/ADD X{r} for loop argument")
        imm = ((adrp >> 5 & ((1 << 19) - 1)) << 2) | (adrp >> 29 & 3)
        delta = imm - (1 << 21) if imm >= 1 << 20 else imm
        addr = ((pc + 4 * (i - 9)) // 4096 + delta) * 4096 + (add >> 10 & 4095)
        require(sum(p["vaddr"] <= addr and addr + 40 <= p["vaddr"] + p["filesz"]
                    and p["flags"] == 4 for p in img.loads) == 1,
                f"X{r} must be in read-only data")
        data = img.read(addr, 40)
        require(data[:8] == bytes([0, 0, 0, 0, 40, 0, 0, 0]), "persistent object header")
        result[f"loopX{r}"] = addr
        result[f"fieldsLoopX{r}"] = ", ".join(f"0x{b:02x}" for b in data)


def entry_refs(img):
    """Propose BL and ADRP rows. The Lean scan also checks for other transfers."""
    entry = img.sym(LTB, func=True)[0]
    executable = [seg for seg in img.loads if seg["flags"] & 1]
    require(len(executable) == 1, "expected one executable load")
    seg = executable[0]
    pc, size = seg["vaddr"], seg["filesz"]
    require(pc % 4 == size % 4 == 0, "unaligned executable load")
    data = img.read(pc, size)
    rows = []
    for j in range(0, size, 4):
        w = int.from_bytes(data[j:j+4], "little")
        address = pc + j
        if w & 0x9f000000 == 0x90000000:
            imm = ((w >> 5 & ((1 << 19) - 1)) << 2) | (w >> 29 & 3)
            if (address >> 12) + ((imm ^ (1 << 20)) - (1 << 20)) != entry >> 12:
                continue
        elif bl_target(w, address) != entry:
            continue
        rows.append(f"  ({address:#x}, {w:#010x})")
    return ",\n".join(rows)


def values(img, v1):
    from walker_tables import free_indices
    result = probes()
    result["fieldsFreeIndices"] = free_indices(img)
    result["fieldsEntryRefs"] = entry_refs(img)
    loop, words = function(img, "lp_secp256k1_Secp256k1_PublicInverse_loop", 846)
    result["loopEntry"] = loop
    result["loopCount"] = len(words)
    loop_caller(img, result)
    # Small rows keep individual Lean reductions below the default recursion depth.
    result["fieldsLoopWords"] = ",\n".join(
        "  #[" + ", ".join(f"0x{w:08x}#32" for w in words[i:i + 32]) + "]"
        for i in range(0, len(words), 32))
    for tag, image in (("old", v1), ("live", img)):
        result.update({tag + "_" + k: v for k, v in canonical(image).items()})
    for i in [*range(43), *range(46, 53)]:
        result[f"fieldsIsc{i}"] = instruction_fields(result[f"live_word{i}"])
    comparison(img, v1, result)
    for key in ("old_word0", "ltb0", "load", "store", "pairPost", "pairOff", "pairPre", "pairSp"):
        result["fieldsProbe_" + key] = instruction_fields(result[key])
    runtime(img, v1, result)
    # The fields used by the four runtime cards are decoded from their bound words.
    for key in (
        "decMiWord0", "decMiWord1", "decMiWord13", "decMiWord14", "decMiWord15",
        "decMiWord16", "decMiWord17", "decMiWord18", "decMiWord2", "decMiWord3",
        "decMiWord4", "decMiWord5", "decMiWord9", "decWord0", "decWord1", "decWord19",
        "decWord2", "decWord20", "decWord21", "decWord22", "decWord24", "decWord25",
        "decWord26", "decWord3", "decWord30", "decWord31", "decWord5", "decWord67",
        "decWord72", "decWord73", "freeMiWord0", "freeMiWord13", "freeMiWord14",
        "freeMiWord15", "freeMiWord16", "freeMiWord18", "freeMiWord3", "freeMiWord9",
        "freeWord0", "freeWord1", "freeWord2", "freeWord20", "freeWord22", "pushWord19",
        "pushWord2", "pushWord20", "pushWord28", "pushWord4", "pushWord6",
    ):
        result["fieldsRuntime_" + key] = instruction_fields(result[key])
    return result


def render(source, data):
    def term(m):
        n = data[m[1]]
        if isinstance(n, str):
            require(not m[2] and m[1].startswith(("fields", "form")), "operand format")
            return n
        return str(n) if m[2] else hex(n)
    text, count = TOKEN.subn(term, source)
    require(count > 0 and "@site" not in text, "missing or malformed site binding")
    return text


def outputs():
    for line in (BASE / "sites.list").read_text().splitlines():
        require(re.fullmatch(r"CertiFFI/Programs/Signer/(?:\w+/)*\w+\.lean", line),
                f"invalid generated module {line}")
        yield Path(line)


def generate(img, out, v1):
    # Validate both roles even when called directly, over the bytes used by the locators.
    def unique(rows):
        require(len(rows) == len(dict(rows)), "duplicate recipe key")
        return dict(rows)

    pins = json.loads((BASE / "recipe.json").read_bytes(), object_pairs_hook=unique)
    require(pins["sha256"] != pins["sha256_v1"], "identical signer roles")
    require(hashlib.sha256(img.d).hexdigest() == pins["sha256"], "signer v2 pin")
    require(hashlib.sha256(v1.d).hexdigest() == pins["sha256_v1"], "signer v1 pin")
    data = values(img, v1)
    files = list(outputs())
    require(files and len(set(files)) == len(files), "empty or duplicate site modules")
    expected = {TEMPLATES / p.with_suffix(".lean.in") for p in files if p not in PROOFS}
    require(not TEMPLATES.is_symlink() and all(not p.is_symlink() for p in TEMPLATES.rglob("*")),
            "linked template input")
    require(expected == {p for p in TEMPLATES.rglob("*") if p.is_file()}, "template set")
    require(PROOFS.keys() <= set(files) and CARD / "CT0WAlu.lean" in files, "missing CT0 source or proof")
    for rel in files:
        if rel in PROOFS:
            continue
        src = TEMPLATES / rel.with_suffix(".lean.in")
        dst = out / rel
        require(dst.resolve() == out.resolve() / rel, "linked site output")
        dst.parent.mkdir(parents=True, exist_ok=True)
        with dst.open("x", encoding="utf-8") as f:
            f.write(render(src.read_text(encoding="utf-8"), data))
    # The proof choices depend on the per-index forms in the regenerated ALU table.
    for rel, script in PROOFS.items():
        dst = out / rel
        require(dst.resolve() == out.resolve() / rel, "linked CT0 output")
        proof = subprocess.check_output([sys.executable, "-I", CHECKS / script,
                                         out / CARD / "CT0WAlu.lean",
                                         CHECKS.parents[3] / CARD / "CT0WLdpClose.lean"])
        with dst.open("xb") as f:
            f.write(proof)
