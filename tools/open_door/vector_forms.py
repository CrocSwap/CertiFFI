# SPDX-License-Identifier: Apache-2.0
"""The vector instructions that touch no memory, for `vectors`: arithmetic, comparisons, shifts, logic, reordering, single elements, FMOV.
Each has a step theorem `SimdRecord.NAME` in the library. A row gives one correct word, its fields in the order of the library, and which values
of the fields exist. Lean checks all of it again: the encoding, the decoding and the permitted values."""
from dataclasses import dataclass
from typing import Callable

Q, SIZE, RM, RN, RD = (30, 1), (22, 2), (16, 5), (5, 5), (0, 5)
IMM5, IMMH, IMMB = (16, 5), (19, 4), (16, 3)
THREE, TWO = (Q, SIZE, RM, RN, RD), (Q, SIZE, RN, RD)
ELEMENT = (Q, SIZE, (21, 1), (20, 1), (16, 4), (11, 1), RN, RD)       # one element as the second factor: l, m, rm, h
BITS = ((18, 1), (17, 1), (16, 1)), ((9, 1), (8, 1), (7, 1), (6, 1), (5, 1), (0, 5))        # a b c, d e f g h rd of a constant
SIMD, COMPARE, SHIFT, REST = (f"IsaWitness.Release.Export.TwoRun{x}." for x in ("SimdSteps", "Compare", "Shift", "VectorRest"))
DECIDE = "(by decide +kernel)"


@dataclass(frozen=True)
class Form:
    word: int                                   # a correct word of this form
    layout: tuple                               # (first bit, width) of each field, in the order of the library
    file: str                                   # the library file with the step
    space: str                                  # the namespace of the value function
    ok: Callable = lambda *fields: True         # which fields exist
    value: str = ""                             # the function for the new register, if it is not NAMEV
    of: str = "x.v"                             # what that function reads
    proofs: int = 3
    apart: bool = False                         # the fields come with a proof that the word is no constant
    reads: bool = False                         # reads the general register Rn
    writes: bool = False                        # writes the general register Rd, and no vector register

    @property
    def mask(self):
        return 0xFFFFFFFF ^ sum((1 << width) - 1 << start for start, width in self.layout)

    @property
    def base(self):
        return self.word & self.mask


no_1d = lambda q, size, *_: (q, size) != (0, 3)
to_4s = lambda q, size, *_: size < 3
across = lambda q, size, *_: size < 3 and (q, size) != (0, 2)
only_d = lambda size, *_: size == 3
same = lambda q, immh, *_: immh > 0 and (q or immh < 8)
other = lambda q, immh, *_: 0 < immh < 8
one = lambda immh, *_: immh >= 8
low = lambda imm5: next((k for k in range(4) if imm5 >> k & 1), None)       # which size an element has: 0 to 3 for B, H, S, D

FORMS = {}


def add(names, words, layout, file, space, ok=lambda *f: True, **more):
    for name, word in zip(names.split(), words, strict=True):
        assert name not in FORMS
        FORMS[name] = Form(word, layout, file, space, ok, **more)


add("sub addp", (0x6EA18400, 0x4EA0BC00), THREE, "StepArith", SIMD, no_1d)
add("neg", (0x6EA0B800,), TWO, "StepArith", SIMD, no_1d)
add("addv", (0x4EB1B820,), TWO, "StepArith", SIMD, across)
add("subD", (0x7EE28420,), THREE[1:], "StepArith", SIMD, only_d)
add("negD addpD", (0x7EE0B820, 0x5EF1B820), TWO[1:], "StepArith", SIMD, only_d)
add("zip1 zip2 uzp1 uzp2 trn1 trn2", (0x4E803800, 0x4E807800, 0x4E801800, 0x4E805800, 0x4E802800, 0x4E806800), THREE, "StepPermute", SIMD, no_1d)
add("rev16", (0x4E201800,), TWO, "StepPermute", SIMD, lambda q, size, *_: size < 1)
add("rev32", (0x6E600800,), TWO, "StepPermute", SIMD, lambda q, size, *_: size < 2)
add("rev64", (0x4EA00800,), TWO, "StepPermute", SIMD, to_4s)
add("ext", (0x6E002000,), (Q, RM, (11, 4), RN, RD), "StepPermute", SIMD, lambda q, rm, by, *_: q or by < 8)
add("tbl", (0x4E0363E0,), (Q, RM, (13, 2), RN, RD), "StepPermute", SIMD, proofs=2)
add("cmeqReg cmhi cmhs cmgtReg cmgeReg cmtst", (0x6EA18C00, 0x6EA13400, 0x6EA13C00, 0x4EA13400, 0x4EA13C00, 0x4EA18C00), THREE, "StepCompare", COMPARE, no_1d)
add("cmeqZero cmgtZero cmgeZero cmltZero cmleZero", (0x4EA09800, 0x4EA08800, 0x6EA08800, 0x4EA0A800, 0x6EA09800), TWO, "StepCompare", COMPARE, no_1d)
add("umaxVector uminVector smaxVector sminVector", (0x6EA16400, 0x6EA16C00, 0x4EA16400, 0x4EA16C00), THREE, "StepCompare", COMPARE, to_4s)
add("umaxv uminv", (0x6EB0A800, 0x6EB1A800), TWO, "StepCompare", COMPARE, across)
add("cmeqRegScalar cmhiScalar cmhsScalar cmgtRegScalar cmgeRegScalar cmtstScalar",
    (0x7EE18C00, 0x7EE13400, 0x7EE13C00, 0x5EE13400, 0x5EE13C00, 0x5EE18C00), THREE[1:], "StepCompare", COMPARE, only_d)
add("cmeqZeroScalar cmgtZeroScalar cmgeZeroScalar cmltZeroScalar cmleZeroScalar",
    (0x5EE09800, 0x5EE08800, 0x7EE08800, 0x5EE0A800, 0x7EE09800), TWO[1:], "StepCompare", COMPARE, only_d)
add("shlVector ushrVector sshrVector usraVector ssraVector", (0x4F235400, 0x6F3F0400, 0x4F3F0400, 0x6F3D1420, 0x4F3D1420),
    (Q, IMMH, IMMB, RN, RD), "StepShift", SHIFT, same, apart=True)
add("ushll sshll shrn", (0x2F0AA420, 0x4F0AA420, 0x4F0D8420), (Q, IMMH, IMMB, RN, RD), "StepShift", SHIFT, other, apart=True)
add("xtn", (0x0E212820,), TWO, "StepShift", SHIFT, to_4s)
add("uaddl uaddw saddl saddw", (0x2E220020, 0x6E221020, 0x4E220020, 0x0E221020), THREE, "StepShift", SHIFT, to_4s)
add("shlScalar ushrScalar sshrScalar usraScalar ssraScalar", (0x5F435420, 0x7F7D0420, 0x5F7D0420, 0x7F7D1420, 0x5F7D1420),
    (IMMH, IMMB, RN, RD), "StepShift", SHIFT, one)
add("eor and orrReg bicReg orn bsl bit bif", (0x6E211C00, 0x4E211C40, 0x4EA11C40, 0x4E611C40, 0x4EE11C40, 0x6E611C40, 0x6EA11C40, 0x6EE11C40),
    (Q, RM, RN, RD), "StepBits", SIMD, proofs=2)
add("not", (0x6E205840,), (Q, RN, RD), "StepBits", SIMD, proofs=2)
add("dupGeneral", (0x4E080C20,), (Q, IMM5, RN, RD), "StepElement", SIMD, lambda q, imm5, *_: low(imm5) is not None and (q or low(imm5) < 3),
    value="dupG", of="x.core.g", reads=True)
add("dupVector", (0x4E180400,), (Q, IMM5, RN, RD), "StepElement", SIMD, lambda q, imm5, *_: low(imm5) is not None and (q or low(imm5) < 3), value="dupV")
add("dupScalar", (0x5E180400,), (IMM5, RN, RD), "StepElement", SIMD, lambda imm5, *_: low(imm5) is not None, value="dupS")
add("insVector", (0x6E131C00,), (IMM5, (11, 4), RN, RD), "StepElement", SIMD, lambda imm5, *_: low(imm5) is not None)
add("insGeneral", (0x4E181C20,), (IMM5, RN, RD), "StepElement", SIMD, lambda imm5, *_: low(imm5) is not None, of="x.v x.core.g", reads=True)
add("umov", (0x4E183C00,), (Q, IMM5, RN, RD), "StepElement", SIMD, lambda q, imm5, *_: low(imm5) in ((3,) if q else (0, 1, 2)), value="umovX", writes=True)
add("smov", (0x4E032C00,), (Q, IMM5, RN, RD), "StepElement", SIMD, lambda q, imm5, *_: low(imm5) in ((0, 1, 2) if q else (0, 1)), value="smovX", writes=True)
add("cnt", (0x4E205820,), TWO, "StepVectorRest", REST, lambda q, size, *_: size < 1)
add("clz uaddlp", (0x6EA04820, 0x6EA02820), TWO, "StepVectorRest", REST, to_4s)
add("absVec", (0x4EA0B820,), TWO, "StepVectorRest", REST, no_1d)
add("smaxv sminv uaddlv saddlv", (0x4EB0A820, 0x4EB1A820, 0x6EB03820, 0x4EB03820), TWO, "StepVectorRest", REST, across)
add("ushl sshl", (0x6EA24420, 0x4EA24420), THREE, "StepVectorRest", REST, no_1d)
add("mulVec mla mls", (0x4EA29C20, 0x4EA29420, 0x6EA29420), THREE, "StepVectorRest", REST, to_4s)
add("umull smull umlal smlal", (0x6EA2C020, 0x4EA2C020, 0x6EA28020, 0x4EA28020), THREE, "StepVectorRest", REST, to_4s)
add("umaxp uminp smaxp sminp", (0x6EA2A420, 0x6EA2AC20, 0x4EA2A420, 0x4EA2AC20), THREE, "StepVectorRest", REST, to_4s)
add("mulElt mlaElt mlsElt umullElt smullElt umlalElt smlalElt",
    (0x4FA28820, 0x6FA20820, 0x6FA24820, 0x6FA2A820, 0x4FA2A820, 0x6FA22820, 0x4FA22820), ELEMENT, "StepVectorRest", REST, lambda q, size, *_: size in (1, 2))
add("absD", (0x5EE0B820,), TWO[1:], "StepVectorRest", REST, only_d)
add("ushlD sshlD", (0x7EE24420, 0x5EE24420), THREE[1:], "StepVectorRest", REST, only_d)

# FMOV: sf, ftype, one bit of rmode, to a vector register, rn, rd. The three widths are W and S, X and D, X and the upper half.
WIDTH = {(0, 0, 0): "single", (1, 1, 0): "double", (1, 2, 1): "top"}
PRECISION = {0: "single", 1: "double"}
GENERAL = Form(0x9E660000, ((31, 1), (22, 2), (19, 1), (16, 1), RN, RD), "StepFmov", SIMD, lambda sf, ftype, r, *_: (sf, ftype, r) in WIDTH)
COPY = Form(0x1E604020, ((22, 2), RN, RD), "StepFmov", SIMD, lambda ftype, *_: ftype in PRECISION)
IMMEDIATE = Form(0x1E6E1000, ((22, 2), (13, 8), RD), "StepFmov", SIMD, lambda ftype, *_: ftype in PRECISION)
MOVES = {"fmovGen": GENERAL, "fmov": COPY, "fmovImm": IMMEDIATE}

# Constants beside MOVI, all with its fixed bits: q, op, a, b, c, mode without its last bit, that bit, d, e, f, g, h, rd.
CONSTANT = (0x0F000400, 0x9FF80C00, ((30, 1), (29, 1), *BITS[0], (13, 3), (12, 1), *BITS[1]))


def constant_form(fields):
    """Which of these instructions a word with the fixed bits of MOVI is, or None for MOVI and for reserved ones."""
    q, op, *_, high, last = fields[:7]
    mode = high << 1 | last
    if mode == 15:
        return "fmovS" if op == 0 else "fmovD" if q else None
    if last and mode < 12:
        return "bicImm" if op else "orrImm"
    return ("mvniMsl" if mode == 13 else "mvni") if op and mode < 14 else None


def decode(word):
    """The name and the fields, or None."""
    for name, form in (FORMS | MOVES).items():
        if word & form.mask == form.base:
            fields = tuple(word >> start & (1 << width) - 1 for start, width in form.layout)
            if form.ok(*fields):
                return name, fields
    base, mask, layout = CONSTANT
    if word & mask == base:
        fields = tuple(word >> start & (1 << width) - 1 for start, width in layout)
        if name := constant_form(fields):
            return name, fields
    return None


def file(name):
    return "StepFmov" if name.startswith("fmov") else FORMS[name].file if name in FORMS else "StepBits"


def reads(name, fields):
    """The general registers that it reads."""
    if name == "fmovGen" and fields[3] or name in FORMS and FORMS[name].reads:
        return frozenset([fields[-2]]) - {31}
    return frozenset()


def writes(name, fields):
    """The general registers that it writes."""
    if name == "fmovGen" and not fields[3] or name in FORMS and FORMS[name].writes:
        return frozenset([fields[-1]]) - {31}
    return frozenset()


def registers(name, fields):
    """The registers that it uses, for the reader: first the one that it writes."""
    letters = lambda k, g: ("xzr" if k == 31 else f"x{k}") if g else f"v{k}"
    form = FORMS.get(name)
    if name == "fmovGen":
        return [letters(fields[5], not fields[3]), letters(fields[4], fields[3])]
    if form is None:
        return [f"v{r}" for r in ((fields[2], fields[1]) if name == "fmov" else fields[-1:])]
    if form.layout == ELEMENT:                  # With elements of 32 bits the bit m belongs to the number of the register, with 16 bits to that of the element.
        return [f"v{r}" for r in (fields[-1], fields[-2], fields[4] + 16 * (fields[1] == 2 and fields[3]))]
    rm = [f"v{fields[form.layout.index(RM)]}"] if RM in form.layout and IMM5 not in form.layout[:2] else []
    return [letters(fields[-1], form.writes), letters(fields[-2], form.reads), *rm]


def tuple_of(fields):
    return "⟨" + ", ".join(map(str, fields)) + "⟩"


def call(name, fields):
    """The state after the step, and the step theorem: what stands before the place of the instruction, and what behind the state."""
    d = fields[-1]
    if name == "fmovGen":
        args = f".{WIDTH[fields[:3]]} {'true' if fields[3] else 'false'} {d} {fields[4]}"
        return f"Simd.genSnap x {args}", args, f"{DECIDE} {DECIDE}"
    if name == "fmov":
        p = PRECISION[fields[0]]
        return f"Simd.withLoad x {d} ({SIMD}fmovV x.v {fields[1]} .{p})", f".{p} {d} {fields[1]}", f"{DECIDE} {DECIDE}"
    if name == "fmovImm":
        args = f".{PRECISION[fields[0]]} {fields[1]}"
        return f"Simd.withLoad x {d} ({SIMD}constV {args})", f"{args} {d}", f"{DECIDE} {DECIDE}"
    if name in FORMS:
        form, f = FORMS[name], tuple_of(fields)
        whole = f"⟨{f}, by decide +kernel⟩" if form.apart else f
        new = f"{form.space}{form.value or name + 'V'} {form.of} {whole}"
        return (f"Simd.{'withElement' if form.writes else 'withLoad'} x {d} ({new})", f"{f} {DECIDE}" if form.apart else f, " ".join([DECIDE] * form.proofs))
    q, op, a, b, c, high, last, *rest = fields
    if name == "fmovS":
        f = f"⟨{tuple_of(fields)}, by unfold IsaWitness.Forms.Impl.Forms.VectorLogical.Movi.avoidsBic; decide +kernel⟩"
        return f"Simd.withLoad x {d} ({SIMD}vecS {f})", f"{f} rfl rfl", f"{DECIDE} {DECIDE}"
    short = tuple_of((q, a, b, c, high, *rest))
    if name == "fmovD":
        return f"Simd.withLoad x {d} ({SIMD}vecD {short})", f"{short} rfl rfl", f"{DECIDE} {DECIDE}"
    if name == "mvni":
        f = tuple_of((q, a, b, c, high, last, *rest))
        return f"Simd.withLoad x {d} ({SIMD}mvniV x.v {f})", f"{f} {DECIDE}", f"{DECIDE} {DECIDE} rfl"
    if name == "orrImm":
        return f"Simd.withLoad x {d} ({SIMD}orrImmV x.v {short})", f"{short} {DECIDE}", f"{DECIDE} {DECIDE} rfl"
    value = f"bicImmV x.v {short}" if name == "bicImm" else f"mvniV x.v ({SIMD}mslFields {short})"
    return f"Simd.withLoad x {d} ({SIMD}{value})", short, f"{DECIDE} {DECIDE} rfl"
