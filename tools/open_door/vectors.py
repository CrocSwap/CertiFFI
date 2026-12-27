# SPDX-License-Identifier: Apache-2.0
"""Loads and stores of vector registers, for proofs by hand only. The tool that writes certificates does not use this file and
refuses these instructions as before.

Six forms: LDR and STR at a fixed offset, LDUR and STUR, LDP and STP at a fixed offset, for registers of 1 to 16 bytes (pairs: 4 to
16). The library has a step theorem for each, with the name of the form (SimdSteps.lean). Every other vector instruction still has no name here."""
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
        return frozenset([mem[0]])

    @staticmethod
    def writes(row, mem):
        return frozenset()


def is_vector(row):
    return isinstance(row, VectorRow)


def bytes_of(form, fields):
    """The bytes of one register, or None if the encoding is reserved."""
    if form.endswith("pV"):
        return {0: 4, 1: 8, 2: 16}.get(fields[0])
    size, high = fields[:2]
    return 1 << size if high == 0 else 16 if size == 0 else None


def decode(i, word):
    """The instruction, or None if it is none of the six forms."""
    for form, (base, mask, layout, _) in FORMS.items():
        if word & mask != base:
            continue
        fields = tuple(word >> start & (1 << width) - 1 for start, width in layout)
        assert base + sum(x << start for x, (start, _) in zip(fields, layout)) == word
        if bytes_of(form, fields) is None or form == "ldpV" and fields[2] == fields[4]:
            return None
        return VectorRow(word, PREFIX + form, fields, "next", (i + 1,))
    return None


def registers(row):
    letter = {1: "b", 2: "h", 4: "s", 8: "d", 16: "q"}[bytes_of(row.form, row.fields)]
    return [f"{letter}{r}" for r in ([row.fields[4], row.fields[2]] if row.form.endswith("pV") else [row.fields[4]])]


def memory(row):
    """As in transfer.py: base, bytes, registers, offset, write-back. The access is given as one piece, without an ordinary register."""
    if not is_vector(row):
        return scalar_memory(row)
    each, pair = bytes_of(row.form, row.fields), row.form.endswith("pV")
    imm = row.fields[1] if pair else row.fields[2]
    offset = signed(imm, 7) * each if pair else imm * each if row.form.endswith("U") else signed(imm, 9)
    return row.fields[3], each * (2 if pair else 1), (31,), offset, None


def is_store(row):
    return row.form.startswith("st") if is_vector(row) else row.tag.startswith("st")


def operand(row):
    return FORMS[row.form][3].format("⟨" + ", ".join(map(str, row.fields)) + "⟩") if is_vector(row) else scalar_operand(row)


SIZE = {1: "byte", 2: "half", 4: "single", 8: "double", 16: "quad"}


def step(i, row):
    """The theorem about one step of this instruction, for the file that `paths` writes. The state before it is `x`, any state."""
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


def entry_of(row):
    return Entry if is_vector(row) else TABLE.get(row.tag)
