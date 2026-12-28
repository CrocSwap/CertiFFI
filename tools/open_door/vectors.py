# SPDX-License-Identifier: Apache-2.0
"""Vector loads and stores, MOVI and integer vector ADD, for proofs by hand only. The tool that writes certificates does not use this file and
refuses these instructions as before.

Six forms: LDR and STR at a fixed offset, LDUR and STUR, LDP and STP at a fixed offset, for registers of 1 to 16 bytes (pairs: 4 to
16). The library has a step theorem for each, with the name of the form (SimdSteps.lean). A seventh form is MOVI, which fills a register with a constant
and touches no memory (SimdMoves.lean). The eighth is vector ADD (SimdAdd.lean), with one sum per lane."""
from dataclasses import dataclass

from ..walk_gen.encodings import Row, signed
from ..walk_gen.render import operand as scalar_operand
from ..walk_gen.safety.step_table import TABLE
from ..walk_gen.safety.transfer import memory as scalar_memory

ONE = lambda width, start: ((30, 2), (23, 1), (start, width), (5, 5), (0, 5))       # size, high, imm, rn, rt
TWO = ((30, 2), (15, 7), (10, 5), (5, 5), (0, 5))                                   # opc, imm, rt2, rn, rt
# tag: fixed bits, their mask, the fields in the order of the library, the constructor in Lean
FORMS = {
    "ldrU": (0x3D400000, 0x3F400000, ONE(12, 10), ".vec (.ldrU {})"),
    "strU": (0x3D000000, 0x3F400000, ONE(12, 10), ".vec (.strU {})"),
    "ldur": (0x3C400000, 0x3F600C00, ONE(9, 12), ".vec (.ldur {})"),
    "stur": (0x3C000000, 0x3F600C00, ONE(9, 12), ".vec (.stur {})"),
    "ldpV": (0x2D400000, 0x3FC00000, TWO, ".ldpV {}"),
    "stpV": (0x2D000000, 0x3FC00000, TWO, ".stpV {}"),
}
# MOVI: q, op, a, b, c, mode_hi, mode_lo, d, e, f, g, h, rd. ORR, BIC, MVNI and FMOV with a constant have the same fixed bits, see `constant`.
MOVI = (0x0F000400, 0x9FF80C00, ((30, 1), (29, 1), (18, 1), (17, 1), (16, 1), (13, 3), (12, 1), (9, 1), (8, 1), (7, 1), (6, 1), (5, 1), (0, 5)), ".plain {}")
# ADD vector only. Bit 29 distinguishes SUB, bit 28 excludes scalar ADD.
ADD = (0x0E208400, 0xBF20FC00, ((30, 1), (22, 2), (16, 5), (5, 5), (0, 5)), ".plain {}")
PREFIX = "vector "      # So that no other part of the tool takes the tag for that of an ordinary instruction.


@dataclass(frozen=True)
class VectorRow(Row):
    """An instruction as `decode` of walk_gen gives it, but its data registers are vector registers."""

    @property
    def form(self):
        return self.tag.removeprefix(PREFIX)


class Entry:
    """What `step_table.TABLE` gives for an ordinary instruction."""
    mode, flags_in, flags_out = "vector", False, False

    @staticmethod
    def reads(row, mem):
        return frozenset([mem[0]] if mem else [])

    @staticmethod
    def writes(row, mem):
        return frozenset()


def is_vector(row):
    return isinstance(row, VectorRow)


def is_constant(row):
    return is_vector(row) and row.form == "movi"


def bytes_of(form, fields):
    """The bytes of one register, or None if the encoding is reserved."""
    if form.endswith("pV"):
        return {0: 4, 1: 8, 2: 16}.get(fields[0])
    size, high = fields[:2]
    return 1 << size if high == 0 else 16 if size == 0 else None


def constant(fields):
    """What MOVI writes into the lower 128 bits of the register, or None if these fields are another instruction. The kernel computes it again."""
    q, op, a, b, c, high, low, d, e, f, g, h, _ = fields
    mode, byte = high << 1 | low, int(f"{a}{b}{c}{d}{e}{f}{g}{h}", 2)
    if mode < 12 and low or mode < 14 and op or mode == 15:
        return None
    if mode < 8:
        part, bits = byte << 8 * high, 32
    elif mode < 12:
        part, bits = byte << 8 * (high - 4), 16
    elif mode < 14:
        part, bits = (byte + 1 << 8 * (low + 1)) - 1, 32
    elif op:
        part, bits = sum(0xFF << 8 * k for k in range(8) if byte >> k & 1), 64
    else:
        part, bits = byte, 8
    return sum(part << k for k in range(0, 128 if q else 64, bits))


def decode(i, word):
    """The instruction, or None if it is none of the eight forms."""
    for form, (base, mask, layout, _) in (FORMS | {"movi": MOVI, "add": ADD}).items():
        if word & mask != base:
            continue
        fields = tuple(word >> start & (1 << width) - 1 for start, width in layout)
        assert base + sum(x << start for x, (start, _) in zip(fields, layout)) == word
        if form == "add":
            if fields[:2] == (0, 3):  # 1d is reserved
                return None
            return VectorRow(word, PREFIX + form, fields, "next", (i + 1,))
        if form == "movi":
            return None if constant(fields) is None else VectorRow(word, PREFIX + form, fields, "next", (i + 1,))
        if bytes_of(form, fields) is None or form == "ldpV" and fields[2] == fields[4]:
            return None
        return VectorRow(word, PREFIX + form, fields, "next", (i + 1,))
    return None


def registers(row):
    if row.form == "add":
        q, size, rm, rn, rd = row.fields
        arrangement = f"{(8 << q) >> size}{'bhsd'[size]}"
        return [f"v{r}.{arrangement}" for r in (rd, rn, rm)]
    if row.form == "movi":
        return [f"v{row.fields[-1]}"]
    letter = {1: "b", 2: "h", 4: "s", 8: "d", 16: "q"}[bytes_of(row.form, row.fields)]
    return [f"{letter}{r}" for r in ([row.fields[4], row.fields[2]] if row.form.endswith("pV") else [row.fields[4]])]


def memory(row):
    """As in transfer.py: base, bytes, registers, offset, write-back, or None. The access is given as one piece, without an ordinary register."""
    if not is_vector(row):
        return scalar_memory(row)
    if row.form in ("movi", "add"):
        return None
    each, pair = bytes_of(row.form, row.fields), row.form.endswith("pV")
    imm = row.fields[1] if pair else row.fields[2]
    offset = signed(imm, 7) * each if pair else imm * each if row.form.endswith("U") else signed(imm, 9)
    return row.fields[3], each * (2 if pair else 1), (31,), offset, None


def is_store(row):
    return row.form.startswith("st") if is_vector(row) else row.tag.startswith("st")


def operand(row):
    if is_vector(row) and row.form == "add":
        return ADD[3].format(f"0x{row.word:08x}#32")
    if is_constant(row):
        return MOVI[3].format(f"0x{row.word:08x}#32")
    return FORMS[row.form][3].format("⟨" + ", ".join(map(str, row.fields)) + "⟩") if is_vector(row) else scalar_operand(row)


SIZE = {1: "byte", 2: "half", 4: "single", 8: "double", 16: "quad"}


def step(i, row):
    """The theorem about one step of this instruction, for the file that `paths` writes. The state before it is `x`, any state."""
    if row.form == "movi":
        return constant_step(i, row)
    if row.form == "add":
        return add_step(i, row)
    pair, (base, size, _, offset, _) = row.form.endswith("pV"), memory(row)
    each, first = size // (2 if pair else 1), row.fields[4]
    at = f"(Simd.address x {base} + BitVec.ofInt 64 ({offset}))"
    if is_store(row):
        after = f"Simd.withStore x .{SIZE[each]} {first} {at}"
        after = f"Simd.withStore ({after}) .{SIZE[each]} {row.fields[2]} ({at} + BitVec.ofNat 64 {each})" if pair else after
        values, perm = "", f"(perm : {'Access.WriteGrant' if pair else 'WriteNormalOK'} E s {at} {size})"
    elif pair:
        after = f"Simd.withLoad (Simd.withLoad x {first} d) {row.fields[2]} e"
        values = f" (d e : BitVec ({each} * 8))"
        perm = f"(perm : ReadOK s x.core.V {at} {each} d)\n    (perm2 : ReadOK s x.core.V ({at} + BitVec.ofNat 64 {each}) {each} e)"
    else:
        after, values, perm = f"Simd.withLoad x {first} d", f" (d : BitVec ({each} * 8))", f"(perm : ReadOK s x.core.V {at} {size} d)"
    stack = f"\n    (stack : stackOK x.core.sp {base})" if base == 31 else ""
    given = " ".join(["stack" if base == 31 else "(fun h => absurd h (by decide))", *(["d", "e"] if pair and values else ["d"] if values else []), "span perm",
                      *(["perm2"] if pair and values else [])])
    two = " (by decide)" if row.form == "ldpV" else ""
    fields = ", ".join(map(str, row.fields))
    return f"""namespace vector{i}
theorem step {{img : Image}} {{plan : AccessPlan}} {{E : Env}}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (x : Simd.Snap){values}{stack}
    (span : SpanAt P {at} {size} 1)
    {perm} :
    SimdRecord.Contract plan E P 1 (site img {i}) (site img {i + 1})
      (Simd.atSnap s x) (Simd.atSnap s ({after})) :=
  SimdRecord.{row.form} (sz := .{SIZE[each]}) ⟨{fields}⟩ ⟨good, det, l.planAt {i} (by decide), l.code {i} (by decide), ⟨_, l.code {i + 1} (by decide)⟩,
    by simp [Layout.pc, BitVec.add_assoc], by decide +kernel⟩ x rfl{two} (by decide +kernel) (by decide +kernel) rfl {given}

end vector{i}
"""


def constant_step(i, row):
    value, fields = f"0x{constant(row.fields):x}#128", ", ".join(map(str, row.fields))
    return f"""namespace vector{i}
theorem step {{img : Image}} {{plan : AccessPlan}} {{E : Env}}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (x : Simd.Snap) :
    SimdRecord.Contract plan E P 1 (site img {i}) (site img {i + 1})
      (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x {row.fields[-1]} ({value}))) :=
  SimdRecord.movi ⟨{fields}⟩ (by decide +kernel) ⟨good, det, l.planAt {i} (by decide), l.code {i} (by decide), ⟨_, l.code {i + 1} (by decide)⟩,
    by simp [Layout.pc, BitVec.add_assoc], by decide +kernel⟩ x (by decide +kernel) (by decide +kernel) rfl _ (by decide +kernel)

end vector{i}
"""


def add_step(i, row):
    """The generated file needs the import of SimdAdd.lean."""
    fields = "⟨" + ", ".join(map(str, row.fields)) + "⟩"
    return f"""namespace vector{i}
theorem step {{img : Image}} {{plan : AccessPlan}} {{E : Env}}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (x : Simd.Snap) :
    SimdRecord.Contract plan E P 1 (site img {i}) (site img {i + 1})
      (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x {row.fields[-1]} (IsaWitness.Release.Export.TwoRunSimdSteps.addV x.v {fields}))) :=
  SimdRecord.add {fields} ⟨good, det, l.planAt {i} (by decide), l.code {i} (by decide), ⟨_, l.code {i + 1} (by decide)⟩,
    by simp [Layout.pc, BitVec.add_assoc], by decide +kernel⟩ x (by decide +kernel) (by decide +kernel) (by decide +kernel)

end vector{i}
"""


def entry_of(row):
    return Entry if is_vector(row) else TABLE.get(row.tag)
