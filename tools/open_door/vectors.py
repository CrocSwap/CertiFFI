# SPDX-License-Identifier: Apache-2.0
"""Vector instructions, for proofs by hand only. The tool that writes certificates does not use this file and refuses these instructions as before.

Loads and stores (FORMS): LDR and STR at a fixed offset, LDUR and STUR, LDP and STP at a fixed offset, and LDR, STR, LDP and STP that move the
pointer before or after the access, LDR and STR with a register as offset; for registers of 1 to 16 bytes (pairs: 4 to 16). The library has a
step theorem for each (STEPS). MOVI fills a register with a constant (SimdMoves.lean), ADD has one sum per lane (SimdAdd.lean). The instructions
that work on registers only are in vector_forms.py.

FCMP and FCMPE compare two doubles, or a double with zero, and write only the flags (SimdCompare.lean). SCVTF Dd, Dn turns the signed
integer of 64 bits in a vector register into a double (SimdConvert.lean). These steps and SCALAR_FP need FPCR = 0.

LD1 to LD4, ST1 to ST4, and some rare instructions on ordinary registers, which stand alone like these, are in more_forms.py."""
from dataclasses import dataclass

from ..walk_gen.encodings import Row, signed
from ..walk_gen.render import operand as scalar_operand
from ..walk_gen.safety.step_table import TABLE
from ..walk_gen.safety.transfer import memory as scalar_memory
from . import more_forms, vector_forms

ONE = lambda width, start: ((30, 2), (23, 1), (start, width), (5, 5), (0, 5))       # size, high, imm, rn, rt
TWO = ((30, 2), (15, 7), (10, 5), (5, 5), (0, 5))                                   # opc, imm, rt2, rn, rt
INDEX = ((30, 2), (23, 1), (16, 5), (13, 3), (12, 1), (5, 5), (0, 5))                 # size, high, rm, option, scale, rn, rt
# tag: fixed bits, their mask, the fields in the order of the library, the constructor in Lean
FORMS = {
    "ldrU": (0x3D400000, 0x3F400000, ONE(12, 10), ".vec (.ldrU {})"),
    "strU": (0x3D000000, 0x3F400000, ONE(12, 10), ".vec (.strU {})"),
    "ldur": (0x3C400000, 0x3F600C00, ONE(9, 12), ".vec (.ldur {})"),
    "stur": (0x3C000000, 0x3F600C00, ONE(9, 12), ".vec (.stur {})"),
    "ldpV": (0x2D400000, 0x3FC00000, TWO, ".ldpV {}"),
    "stpV": (0x2D000000, 0x3FC00000, TWO, ".stpV {}"),
    "ldrPost": (0x3C400400, 0x3F600C00, ONE(9, 12), ".ldrVPost {}"),
    "strPost": (0x3C000400, 0x3F600C00, ONE(9, 12), ".strVPost {}"),
    "ldrPre": (0x3C400C00, 0x3F600C00, ONE(9, 12), ".vec (.ldrPre {})"),
    "strPre": (0x3C000C00, 0x3F600C00, ONE(9, 12), ".vec (.strPre {})"),
    "ldpPost": (0x2CC00000, 0x3FC00000, TWO, ".ldpVPost {}"),
    "stpPost": (0x2C800000, 0x3FC00000, TWO, ".vec (.stpPost {})"),
    "ldpPre": (0x2DC00000, 0x3FC00000, TWO, ".vec (.ldpPre {})"),
    "stpPre": (0x2D800000, 0x3FC00000, TWO, ".vec (.stpPre {})"),
    "ldrReg": (0x3C600800, 0x3F600C00, INDEX, ".vec (.ldrReg {})"),
    "strReg": (0x3C200800, 0x3F600C00, INDEX, ".strVReg {}"),
}
# The step theorems have other names than the forms where the library uses the name of the form for ordinary registers.
STEPS = {form: form if form in ("ldrU", "strU", "ldur", "stur", "ldpV", "stpV") else form[:3] + "V" + form[3:] for form in FORMS}
# MOVI: q, op, a, b, c, mode_hi, mode_lo, d, e, f, g, h, rd. ORR, BIC, MVNI and FMOV with a constant have the same fixed bits, see `constant`.
MOVI = (0x0F000400, 0x9FF80C00, ((30, 1), (29, 1), (18, 1), (17, 1), (16, 1), (13, 3), (12, 1), (9, 1), (8, 1), (7, 1), (6, 1), (5, 1), (0, 5)), ".plain {}")
# ADD vector only. Bit 29 distinguishes SUB, bit 28 excludes scalar ADD.
ADD = (0x0E208400, 0xBF20FC00, ((30, 1), (22, 2), (16, 5), (5, 5), (0, 5)), ".plain {}")
# FCMP and FCMPE for doubles: rm, rn, with zero. Bit 4 is set for FCMPE. Single and half precision have other bits 23 and 22.
COMPARE = {"fcmp": 0x1E602000, "fcmpe": 0x1E602010}
COMPARE_MASK, COMPARE_FIELDS = 0xFFE0FC17, ((16, 5), (5, 5), (3, 1))
# SCVTF Dd, Dn: rn, rd. The integer of 64 bits stands in a vector register.
CONVERT, CONVERT_MASK, CONVERT_FIELDS = 0x5E61D800, 0xFFFFFC00, ((5, 5), (0, 5))
# Result, then operands in assembly order. Bits outside the mask are Rn, Rd and (for binary operations) Rm.
SCALAR_FP = {
    (0x1E220000, 0xFFFFFC00): ("scvtf", "sw"),
    (0x1E620000, 0xFFFFFC00): ("scvtf", "dw"),
    (0x9E220000, 0xFFFFFC00): ("scvtf", "sx"),
    (0x9E620000, 0xFFFFFC00): ("scvtf", "dx"),
    (0x1E230000, 0xFFFFFC00): ("ucvtf", "sw"),
    (0x1E630000, 0xFFFFFC00): ("ucvtf", "dw"),
    (0x9E230000, 0xFFFFFC00): ("ucvtf", "sx"),
    (0x9E630000, 0xFFFFFC00): ("ucvtf", "dx"),
    (0x1E624000, 0xFFFFFC00): ("fcvt", "sd"),
    (0x1E22C000, 0xFFFFFC00): ("fcvt", "ds"),
    (0x1E202800, 0xFFE0FC00): ("fadd", "sss"),
    (0x1E602800, 0xFFE0FC00): ("fadd", "ddd"),
    (0x1E203800, 0xFFE0FC00): ("fsub", "sss"),
    (0x1E603800, 0xFFE0FC00): ("fsub", "ddd"),
    (0x1E201800, 0xFFE0FC00): ("fdiv", "sss"),
    (0x1E601800, 0xFFE0FC00): ("fdiv", "ddd"),
}
PREFIX = "vector "      # So that no other part of the tool takes the tag for that of an ordinary instruction.
SINGLE = "single "      # The same for the rare instructions on ordinary registers.


@dataclass(frozen=True)
class ApartRow(Row):
    """An instruction as `decode` of walk_gen gives it, but it stands in no way, and `step` writes its theorem."""

    @property
    def form(self):
        return self.tag.removeprefix(PREFIX).removeprefix(SINGLE)


@dataclass(frozen=True)
class VectorRow(ApartRow):
    """Its data registers are vector registers."""


@dataclass(frozen=True)
class SingleRow(ApartRow):
    """It uses ordinary registers only, see SINGLES in more_forms.py."""


@dataclass(frozen=True)
class ScalarFpRow(VectorRow):
    letters: str = ""


class Entry:
    """What `step_table.TABLE` gives for an ordinary instruction."""
    mode, flags_in, flags_out = "vector", False, False

    @staticmethod
    def reads(row, mem):
        """The ordinary registers that it reads."""
        if isinstance(row, ScalarFpRow) and row.letters[1] in "xw":
            return frozenset([row.fields[0]]) - {31}
        if has_more(row):
            return more_forms.reads(row.form, row.fields)
        if mem:
            return frozenset([mem[0], *([row.fields[2]] if indexed(row) and row.fields[2] != 31 else [])])
        return vector_forms.reads(row.form, row.fields)

    @staticmethod
    def writes(row, mem):
        """The ordinary registers that it writes."""
        if has_more(row):
            return more_forms.writes(row.form, row.fields)
        if mem:
            return frozenset([] if mem[4] is None else [mem[0]])
        return vector_forms.writes(row.form, row.fields)


class SingleEntry(Entry):
    mode = "single"


def is_vector(row):
    return isinstance(row, VectorRow)


def is_single(row):
    return isinstance(row, SingleRow)


def is_apart(row):
    """No way goes through it: a vector instruction or a single one."""
    return isinstance(row, ApartRow)


def has_more(row):
    return is_apart(row) and (row.form in more_forms.SINGLES or row.form in more_forms.STRUCTURES)


def is_compare(row):
    """An instruction that writes the flags and no vector register."""
    return is_vector(row) and row.form in COMPARE


def is_convert(row):
    return is_vector(row) and row.word & CONVERT_MASK == CONVERT


def is_pair(form):
    return form[:3] in ("ldp", "stp")


def indexed(row):
    return row.form in ("ldrReg", "strReg")


def moves_base(form):
    return form in FORMS and form.endswith(("Pre", "Post"))


def is_constant(row):
    return is_vector(row) and row.form == "movi"


def bytes_of(form, fields):
    """The bytes of one register, or None if the encoding is reserved."""
    if is_pair(form):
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
    """The instruction, or None if it is none of the forms here."""
    for (base, mask), (form, letters) in SCALAR_FP.items():
        if word & mask == base:
            fields = (word >> 5 & 31, word & 31)
            if len(letters) == 3:
                fields = (word >> 16 & 31, *fields)
            return ScalarFpRow(word, PREFIX + form, fields, "next", (i + 1,), letters=letters)
    if word & CONVERT_MASK == CONVERT:
        return VectorRow(word, PREFIX + "scvtf", tuple(word >> start & (1 << width) - 1 for start, width in CONVERT_FIELDS), "next", (i + 1,))
    for form, base in COMPARE.items():
        if word & COMPARE_MASK == base:
            fields = tuple(word >> start & (1 << width) - 1 for start, width in COMPARE_FIELDS)
            return None if fields[2] and fields[0] else VectorRow(word, PREFIX + form, fields, "next", (i + 1,))    # With zero, Rm should be 0.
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
            if constant(fields) is None:
                break                   # one of the other constants
            return VectorRow(word, PREFIX + form, fields, "next", (i + 1,))
        if bytes_of(form, fields) is None or form.startswith("ldp") and fields[2] == fields[4] or form in ("ldrReg", "strReg") and not fields[3] & 2:
            return None
        return VectorRow(word, PREFIX + form, fields, "next", (i + 1,))
    if (found := vector_forms.decode(word)) is not None:
        return VectorRow(word, PREFIX + found[0], found[1], "next", (i + 1,))
    if (found := more_forms.decode(word)) is not None:
        name, fields, vector = found
        return (VectorRow if vector else SingleRow)(word, (PREFIX if vector else SINGLE) + name, fields, "next", (i + 1,))
    return None


def registers(row):
    if isinstance(row, ScalarFpRow):
        return [letter + ("zr" if letter in "xw" and r == 31 else str(r))
                for letter, r in zip(row.letters, reversed(row.fields))]
    if has_more(row):
        return more_forms.registers(row.form, row.fields)
    if is_convert(row):
        rn, rd = row.fields
        return [f"d{rd}", f"d{rn}"]
    if is_compare(row):
        rm, rn, zero = row.fields
        return [f"d{rn}"] if zero else [f"d{rn}", f"d{rm}"]
    if row.form == "add":
        q, size, rm, rn, rd = row.fields
        arrangement = f"{(8 << q) >> size}{'bhsd'[size]}"
        return [f"v{r}.{arrangement}" for r in (rd, rn, rm)]
    if row.form == "movi":
        return [f"v{row.fields[-1]}"]
    if row.form not in FORMS:
        return vector_forms.registers(row.form, row.fields)
    letter = {1: "b", 2: "h", 4: "s", 8: "d", 16: "q"}[bytes_of(row.form, row.fields)]
    return [f"{letter}{r}" for r in ([row.fields[4], row.fields[2]] if is_pair(row.form) else [row.fields[-1]])]


def memory(row):
    """As in transfer.py: base, bytes, registers, offset, write-back, or None. The access is given as one piece, without an ordinary register."""
    if not is_apart(row):
        return scalar_memory(row)
    if has_more(row):
        return more_forms.memory(row.form, row.fields)
    if row.form not in FORMS:
        return None
    each, pair = bytes_of(row.form, row.fields), is_pair(row.form)
    if indexed(row):
        return row.fields[5], each, (31,), None, None
    imm = row.fields[1] if pair else row.fields[2]
    offset = signed(imm, 7) * each if pair else imm * each if row.form.endswith("U") else signed(imm, 9)
    return row.fields[3], each * (2 if pair else 1), (31,), 0 if row.form.endswith("Post") else offset, offset if moves_base(row.form) else None


def width(row):
    """The alignment that the listing gives for this instruction, as `Claim.align` of the library has it."""
    return more_forms.align(row.form, row.fields) if has_more(row) else 1


def is_store(row):
    if has_more(row):
        return more_forms.is_store(row.form)
    return row.form in FORMS and row.form.startswith("st") if is_vector(row) else row.tag.startswith("st")


def operand(row):
    if has_more(row):
        return more_forms.operand(row.form, row.fields)
    if is_vector(row) and row.form not in FORMS:
        return f".plain 0x{row.word:08x}#32"
    return FORMS[row.form][3].format("⟨" + ", ".join(map(str, row.fields)) + "⟩") if is_vector(row) else scalar_operand(row)


SIZE = {1: "byte", 2: "half", 4: "single", 8: "double", 16: "quad"}


def step(i, row):
    """The theorem about one step of this instruction, for the file that `paths` writes. The state before it is `x`, any state."""
    if has_more(row):
        return more_forms.step(i, row.form, row.fields)
    if row.form == "movi":
        return constant_step(i, row)
    if row.form == "add":
        return add_step(i, row)
    if is_compare(row):
        return compare_step(i, row)
    if isinstance(row, ScalarFpRow):
        return scalar_fp_step(i, row)
    if is_convert(row):
        return convert_step(i, row)
    if row.form not in FORMS:
        return register_step(i, row)
    pair, (base, size, _, offset, back) = is_pair(row.form), memory(row)
    each, first = size // (2 if pair else 1), row.fields[-1]
    fields = ", ".join(map(str, row.fields))
    at = f"(Simd.address x {base} + BitVec.ofInt 64 ({offset}))"
    if indexed(row):
        at = f"(Simd.address x {base} + Simd.{row.form[:3]}Index x ⟨{fields}⟩ .{SIZE[each]})"
    if row.form.endswith("Post"):
        at = f"(Simd.address x {base})"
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
    two = " (by decide)" if row.form.startswith("ldp") else ""
    known, off = " (by decide +kernel) (by decide +kernel) rfl", ""
    if back is not None:
        off = f" (off := BitVec.ofInt 64 ({back}))"
        after = f"Simd.withBase ({after}) true {base} (Simd.address x {base} + BitVec.ofInt 64 ({back}))"
    if indexed(row):
        known = " (by decide +kernel) (by decide +kernel)"
    return f"""namespace vector{i}
theorem step {{img : Image}} {{plan : AccessPlan}} {{E : Env}}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (x : Simd.Snap){values}{stack}
    (span : SpanAt P {at} {size} 1)
    {perm} :
    SimdRecord.Contract plan E P 1 (site img {i}) (site img {i + 1})
      (Simd.atSnap s x) (Simd.atSnap s ({after})) :=
  SimdRecord.{STEPS[row.form]} (sz := .{SIZE[each]}){off} ⟨{fields}⟩ ⟨good, det, l.planAt {i} (by decide), l.code {i} (by decide), ⟨_, l.code {i + 1} (by decide)⟩,
    by simp [Layout.pc, BitVec.add_assoc], by decide +kernel⟩ x rfl{two}{known} {given}

end vector{i}
"""


def register_step(i, row):
    """The generated file needs the import of the file with this step, see `imports`."""
    after, before, checks = vector_forms.call(row.form, row.fields)
    return f"""namespace vector{i}
theorem step {{img : Image}} {{plan : AccessPlan}} {{E : Env}}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (x : Simd.Snap) :
    SimdRecord.Contract plan E P 1 (site img {i}) (site img {i + 1})
      (Simd.atSnap s x) (Simd.atSnap s ({after})) :=
  SimdRecord.{"«bif»" if row.form == "bif" else row.form} {before} ⟨good, det, l.planAt {i} (by decide), l.code {i} (by decide), ⟨_, l.code {i + 1} (by decide)⟩,
    by simp [Layout.pc, BitVec.add_assoc], by decide +kernel⟩ x {checks}

end vector{i}
"""


def imports(rows):
    """The library files with the steps of these instructions, without SimdSteps.lean, which every such file needs. SimdAdd.lean imports all files `Step...`,
    so that a generated file needs no other import than before. For SimdCompare.lean, `paths` writes OpStepSigned.lean, which also imports SimdConvert.lean."""
    names = set()
    for row in filter(is_apart, rows):
        if has_more(row):
            names |= more_forms.imports([row.form])
        elif isinstance(row, ScalarFpRow):
            names.add("SimdArithmetic")
        elif row.form in FORMS:
            names |= {"SimdAdd"} if moves_base(row.form) or indexed(row) else set()
        else:
            names.add("SimdMoves" if row.form == "movi" else "SimdCompare" if is_compare(row) or is_convert(row) else "SimdAdd")
    return "".join(f"public import CertiFFI.Card.Entry.CallSafety.{name}\n" for name in sorted(names))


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


def compare_step(i, row):
    """The generated file needs SimdCompare.lean, which OpStepSigned.lean imports. `atFp` is `Simd.atSnap` and FPCR = 0: with another FPCR the flags can differ."""
    rm, rn, zero = row.fields
    right = "0#64" if zero else f"(readDouble x.v {rm})"
    return f"""namespace vector{i}
open IsaWitness.Release.Export.FpValue in
/-- The flags are those of the comparison of two doubles. They reach a later branch, but no step of a `path` may forget them on the way. -/
theorem step {{img : Image}} {{plan : AccessPlan}} {{E : Env}}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (x : Simd.Snap) :
    SimdRecord.Contract plan E P 1 (site img {i}) (site img {i + 1})
      (SimdRecord.atFp s x) (SimdRecord.atFp s (SimdRecord.compared x (compareFlags (readDouble x.v {rn}) {right}))) :=
  SimdRecord.{row.form}DFormula (w := 0x{row.word:08x}#32) ⟨1, {rm}, {rn}, {zero}⟩ ⟨good, det, l.planAt {i} (by decide), l.code {i} (by decide), ⟨_, l.code {i + 1} (by decide)⟩,
    by simp [Layout.pc, BitVec.add_assoc], by decide +kernel⟩ x (by decide +kernel) (by decide +kernel) rfl

end vector{i}
"""


def convert_step(i, row):
    """The generated file needs SimdConvert.lean, which OpStepSigned.lean imports. The rounding follows FPCR, so FPCR = 0 is needed here, too."""
    rn, rd = row.fields
    return f"""namespace vector{i}
open IsaWitness.Release.Export.FpValue in
/-- The signed integer of 64 bits in the source as the nearest double; a tie goes to the even one. The upper half of the register becomes 0. -/
theorem step {{img : Image}} {{plan : AccessPlan}} {{E : Env}}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (x : Simd.Snap) :
    SimdRecord.Contract plan E P 1 (site img {i}) (site img {i + 1})
      (SimdRecord.atFp s x) (SimdRecord.atFp s (SimdRecord.scalarResult x {rd} (doubleOfInt (readDouble x.v {rn}).toInt))) :=
  SimdRecord.scvtfVecDFormula (w := 0x{row.word:08x}#32) ⟨1, {rn}, {rd}⟩ ⟨good, det, l.planAt {i} (by decide), l.code {i} (by decide), ⟨_, l.code {i + 1} (by decide)⟩,
    by simp [Layout.pc, BitVec.add_assoc], by decide +kernel⟩ x (by decide +kernel) (by decide +kernel) rfl

end vector{i}
"""


def scalar_fp_step(i, row):
    """FPCR zero. Each formula returns the low lane, with all higher bits cleared by scalarResult."""
    n, d = row.fields[-2:]
    fmt = row.letters[0].upper()
    ft = int(fmt == "D")
    word = f"(w := 0x{row.word:08x}#32)"
    name = f"{row.form}{fmt}Formula"
    if row.letters[1] in "xw":
        sf = int(row.letters[1] == "x")
        call = f"{name} {word} ⟨{sf}, {ft}, {n}, {d}⟩"
        size = "doubleword" if sf else "word"
        cast = "toInt" if row.form == "scvtf" else "toNat"
        convert = "doubleOfInt" if ft else "floatOfInt"
        answer = f"{convert} (intSrc .{size} x.core.g {n}).{cast}"
    elif row.form == "fcvt":
        call = (f"{name} {word} ⟨⟨{1 - ft}, {ft}, {n}, {d}⟩, "
                "by unfold IsaWitness.Forms.Impl.Forms.ScalarFP.Fcvt.reservedFree; decide +kernel⟩")
        answer = f"floatToDouble (readFloat .single x.v {n})" if ft else f"doubleToFloat (readDouble x.v {n})"
    else:
        m = row.fields[0]
        call = f"{name} {word} ⟨{ft}, {m}, {n}, {d}⟩"
        read, kind = ("readDouble", "double") if ft else ("readFloat .single", "float")
        op = {"fadd": "Add", "fsub": "Sub", "fdiv": "Div"}[row.form]
        answer = f"{kind}{op} ({read} x.v {n}) ({read} x.v {m})"
    return f"""namespace vector{i}
open IsaWitness.Release.Export.FpValue IsaWitness.Release.Export.FpValueSingle in
theorem step {{img : Image}} {{plan : AccessPlan}} {{E : Env}}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (x : Simd.Snap) :
    SimdRecord.Contract plan E P 1 (site img {i}) (site img {i + 1})
      (SimdRecord.atFp s x) (SimdRecord.atFp s (SimdRecord.scalarResult x {d} ({answer}))) :=
  SimdRecord.{call} ⟨good, det, l.planAt {i} (by decide), l.code {i} (by decide), ⟨_, l.code {i + 1} (by decide)⟩,
    by simp [Layout.pc, BitVec.add_assoc], by decide +kernel⟩ x (by decide +kernel) (by decide +kernel) rfl

end vector{i}
"""


def entry_of(row):
    return Entry if is_vector(row) else SingleEntry if is_single(row) else TABLE.get(row.tag)
