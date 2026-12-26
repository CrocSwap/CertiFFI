# SPDX-License-Identifier: Apache-2.0
"""Architectural AArch64 encoding registry and static word decoder for walk_gen."""

from dataclasses import dataclass
from typing import Optional


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


# Standard AArch64 field layouts matching IsaWitness Fields constructors.
SF, RD, RN, RM, RA = (31, 1), (0, 5), (5, 5), (16, 5), (10, 5)
RT = RD
IMM = [SF, RD, RN, (10, 12), (22, 1)]
REL = [(29, 2), (5, 19), RD]
SHIFT = [SF, (22, 2), RM, (10, 6), RN, RD]
WIDE = [SF, (21, 2), (5, 16), RD]
MASK = [SF, (22, 1), (16, 6), (10, 6), RN, RD]
PAIR = [SF, (15, 7), RA, RN, RD]
UNSIGNED = [(30, 1), (10, 12), RN, RD]
UNSCALED = [(30, 1), (12, 9), RN, RD]
BYTE_INDEXED = [RM, (13, 3), (12, 1), RN, RT]
INDEXED = [(30, 1), *BYTE_INDEXED]
INDEXED_SIGNED = frozenset({"ldrsbReg", "ldrshReg", "ldrswReg"})
INDEXED_LOADS = INDEXED_SIGNED | {"ldrReg", "ldrbReg", "ldrhReg"}
INDEXED_TRANSFERS = INDEXED_LOADS | {"strReg", "strbReg", "strhReg"}
# Post-index loads: tag, bits read, form name and whether the value is sign-extended.
POST_LOADS = {"ldrbPost": (8, "Ldrb", False), "ldrhPost": (16, "Ldrh", False),
              "ldrsbPost": (8, "Ldrsb", True), "ldrshPost": (16, "Ldrsh", True), "ldrswPost": (32, "Ldrsw", True)}
# Other single transfers that also write their base register.
WRITEBACK = frozenset(("strbPost", "strhPost", "ldrPre", "ldrbPre", "ldrhPre", "strbPre", "strhPre"))
SMALL = [(10, 12), RN, RT]
COMPARE = [SF, (5, 19), RT]
INDEX = [(12, 9), RN, RT]

# Base 36 architectural forms shared with CertiFFI.Card.Walk.Listing.Op.
RULES = (
    ("ldp", 0x29400000, PAIR),
    ("ldpPost", 0x28C00000, PAIR),
    ("stp", 0x29000000, PAIR),
    ("stpPre", 0x29800000, PAIR),
    ("orn", 0x2A200000, SHIFT),
    ("bic", 0x0A2 << 20, SHIFT),
    ("andShift", 0x0A << 24, SHIFT),
    ("orr", 0x2A000000, SHIFT),
    ("subShift", 0x4B000000, SHIFT),
    ("subsShift", 0x6B000000, SHIFT),
    ("addShift", 0x0B << 24, SHIFT),
    ("ubfm", 0x53000000, MASK),
    ("andsImm", 0x72000000, MASK),
    ("andImm", 0x12 << 24, MASK),
    ("ret", 0xD65F0000, [RN]),
    ("condBranch", 0x54000000, [(5, 19), (0, 4)]),
    ("strU", 0xB9000000, UNSIGNED),
    ("ldrU", 0xB9400000, UNSIGNED),
    ("ldrhU", 0x79400000, SMALL),
    ("strhU", 0x79000000, SMALL),
    ("ldrbU", 0x39400000, SMALL),
    ("strbU", 0x39000000, SMALL),
    ("ldrhPost", 0x78400400, INDEX),
    ("ldrbPost", 0x38400400, INDEX),
    ("strbPost", 0x38000400, INDEX),
    ("ldrReg", 0xB8600800, INDEXED),
    ("addImm", 0x11 << 24, IMM),
    ("subsImm", 0x71000000, IMM),
    ("subImm", 0x51000000, IMM),
    ("movz", 0x52800000, WIDE),
    ("bl", 0x94000000, [(0, 26)]),
    ("jump", 0x14 << 24, [(0, 26)]),
    ("adrp", 0x90000000, REL),
    ("csinc", 0x1A800400, [SF, (16, 5), (12, 4), RN, RT]),
    ("cbz", 0x34000000, COMPARE),
    ("cbnz", 0x35000000, COMPARE),
    ("mrs", 0xD5300000, [(19, 1), (16, 3), (12, 4), (8, 4), (5, 3), RT]),
)


def opcode_mask(layout):
    mask = (1 << 32) - 1
    for start, size in layout:
        bits = ((1 << size) - 1) << start
        require(size > 0 and mask & bits == bits, "overlapping or invalid field")
        mask ^= bits
    return mask


def compile_encodings(rules):
    return tuple((name, base, opcode_mask(layout), layout) for name, base, layout in rules)


ENCODINGS = compile_encodings(RULES)


@dataclass(frozen=True)
class Row:
    word: int
    tag: str
    fields: tuple
    flow: str
    # Word indices relative to this listing. Out-of-range edges remain
    # signed, including branches into another function or a cold suffix.
    targets: tuple
    # BLR has a known link, but no static successor (including the link).
    link: Optional[int] = None


def target_gaps(rows):
    """Identify every unresolved register transfer, including BR/BLR X30."""
    return tuple(f"{r.tag.upper()}[{i}] Rn={r.fields[0]} open target-set gap"
                 + (f" (resume {r.link})" if r.tag == "blr" else "")
                 for i, r in enumerate(rows) if r.tag in ("br", "blr"))


def require_targets(rows, symbol):
    gaps = target_gaps(rows)
    if gaps:
        raise ValueError(f"{symbol}: " + ", ".join(gaps))


def signed(x, bits):
    return x - (1 << bits) if x >> (bits - 1) else x


def edges(i, tag, fields):
    if tag in ("br", "blr"):
        return ("jumpReg" if tag == "br" else "callReg"), ()
    if tag == "ret":
        return "indirect", ()
    if tag in ("jump", "bl"):
        target = i + signed(fields[0], 26)
        return ("call", (target, i + 1)) if tag == "bl" else ("jump", (target,))
    if tag in ("tbz", "tbnz"):
        return "branch", (i + signed(fields[2], 14), i + 1)
    if tag in ("cbz", "cbnz", "condBranch"):
        disp = fields[0 if tag == "condBranch" else 1]
        return "branch", (i + signed(disp, 19), i + 1)
    return "next", (i + 1,)


# Compilers add these for branch protection.
PROTECTION = {0xD503233F: "paciasp", 0xD503237F: "pacibsp", 0xD50323BF: "autiasp", 0xD50323FF: "autibsp", 0xD65F0BFF: "retaa",
              0xD65F0FFF: "retab", 0xD503241F: "bti", 0xD503245F: "bti c", 0xD503249F: "bti j", 0xD50324DF: "bti jc"}
# `certify` refuses these too, but tools/open_door/paths.py has a step for them.
BY_HAND = {word for word, name in PROTECTION.items() if name.split()[0] in ("paciasp", "autiasp", "bti")}


def protection(word):
    """What to say about an instruction of branch protection, or an empty text."""
    name = PROTECTION.get(word)
    why = ("The tool gives no pass for a function with it, because the theorem about interrupted runs does not cover it yet. "
           "For a proof by hand, tools/open_door/paths.py writes its step." if word in BY_HAND else "The tool has no step for it.")
    return name and (f"{name}, which the compiler adds for branch protection. {why} If you can compile the function "
                     "yourself, -mbranch-protection=none leaves it out; but that is another program, without this protection. "
                     'Read "Branch protection" in docs/MATRIX.md first.') or ""


def decode(symbol, i, word, encodings=ENCODINGS, allow_dit_sys=False):
    where = f"{symbol}[{i}] {word:#010x}"
    hits = [(tag, base, layout) for tag, base, mask, layout in encodings
            if word & mask == base]
    require(hits or not protection(word), f"instruction {i} of {symbol} is {protection(word)}")
    require(0 <= word < 1 << 32 and len(hits) == 1,
            f"unsupported or ambiguous walker form at {where}")
    tag, base, layout = hits[0]
    fields = tuple((word >> start) % (1 << width) for start, width in layout)
    require(base + sum(x << start for x, (start, _) in zip(fields, layout)) == word,
            f"encoder mismatch at {where}")
    if tag == "mrs":
        ok_tpidr = fields[:-1] == (1, 3, 13, 0, 2) and fields[-1] < 31
        ok_dit = allow_dit_sys and fields[:-1] == (1, 3, 4, 2, 5) and fields[-1] < 31
        require(ok_tpidr or ok_dit, f"unsupported system register at {where}")
    if tag in ("msr", "msrImm", "sb"):
        require(allow_dit_sys, f"system/envelope form {tag} disallowed at {where}")
    if tag == "bicsShift":
        require(fields[0] or fields[3] < 32, f"reserved W shift at {where}")
    if tag == "rev":
        # A64 REV: sf == opcLow (sf=0,opcLow=0 -> REV32-width W; sf=1,opcLow=1 -> REV64 X).
        require(fields[0] == fields[1], f"non-REV encoding (sf!=opcLow) at {where}")
    if tag in INDEXED_TRANSFERS:
        # UXTW, LSL, SXTW, SXTX. Byte transfers have shift zero for either S bit.
        require(fields[-4] & 2 != 0, f"reserved register offset at {where}")
    if tag in ("addExtend", "addsExtend", "subExtend", "subsExtend"):
        require(fields[3] <= 4, f"reserved extended shift at {where}")
    if tag in POST_LOADS or tag in WRITEBACK:
        # The writeback must not target the transfer register.
        require(fields[-2] != fields[-1] or fields[-2] == 31,
                f"writeback overlap at {where}")
    flow, targets = edges(i, tag, fields)
    return Row(word, tag, fields, flow, targets, link=i + 1 if tag == "blr" else None)
