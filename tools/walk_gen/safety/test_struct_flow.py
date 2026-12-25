# SPDX-License-Identifier: Apache-2.0
"""Functions that read structs: which cases are proved, and the text of each refusal.

The listings are those of gcc and clang for the programs of the design (f.c, more.c, mixed.c).
"""
from dataclasses import dataclass, replace
import unittest

from ..compose_cases import listing
from ..encodings import decode
from . import struct_flow
from .compose import ENCODINGS, Gap

RET = ("ret", 30)


@dataclass(frozen=True)
class Field:
    name: str
    offset: int
    size: int
    count: int = 1


@dataclass(frozen=True)
class Struct:
    name: str
    size: int
    align: int
    fields: tuple


@dataclass(frozen=True)
class Pointer:
    name: str
    struct: Struct
    reg: int
    null: bool = False


@dataclass(frozen=True)
class Number:
    name: str
    reg: int
    bits: int = 32


@dataclass(frozen=True)
class Interface:
    """What struct_flow.py reads of struct_spec.StructInterface."""
    structs: tuple
    numbers: tuple = ()
    result: int = 0
    result_bits: int = 32
    lean_abi: str = "⟨⟩"
    length = None
    frame = 0
    end = False

    @property
    def scalar_inputs(self):
        return {a.reg: f"x{k}" for k, a in enumerate((*self.structs, *self.numbers))}


TOKEN = Struct("Token", 24, 8, (Field("kind", 0, 1), Field("len", 4, 4), Field("pos", 8, 8), Field("line", 16, 2)))
RECT = Struct("Rect", 16, 4, (Field("left", 0, 4), Field("top", 4, 4), Field("right", 8, 4), Field("bottom", 12, 4)))
HIST = Struct("Hist", 40, 8, (Field("n", 0, 8), Field("bin", 8, 4, 8)))
JSON = Struct("Json", 56, 8, (Field("next", 0, 8), Field("prev", 8, 8), Field("child", 16, 8), Field("type", 24, 4)))
ACC = Struct("Acc", 8, 4, (Field("id", 0, 4), Field("bal", 4, 2), Field("lvl", 6, 1), Field("fl", 7, 1)))


def one(struct, name="t", null=False, **more):
    return Interface((Pointer(name, struct, 0, null),), **more)


def two(struct, null=False, **more):
    return Interface((Pointer("a", struct, 0, null), Pointer("b", struct, 1, null)), **more)


def text(abi, *ops):
    rows = listing(*ops, encodings=ENCODINGS)
    return struct_flow.reduction(rows, abi, struct_flow.program(rows, abi.scalar_inputs))


class Proofs(unittest.TestCase):
    def test_each_combination_leaves_out_the_other_side(self):
        out = text(one(TOKEN, null=True), ("cbz", 1, 2, 0), ("ldrU", 0, 1, 0, 0), RET)
        self.assertIn("  | some t0 =>\n      (BitVec.setWidth 64 (t0.2.1[0]))\n  | none =>\n      0#64", out)
        there, absent = out.split("end case1\n\nnamespace case0")[-2:]
        self.assertIn("theorem block1 ", there)
        self.assertNotIn("theorem block1 ", absent)

    def test_straight_code(self):
        out = text(one(HIST, "h"), ("ldrU", 0, 9, 0, 0), RET)
        self.assertIn("t0.2.1[7]", out)
        self.assertNotIn("match", out)

    def test_budget_of_a_block(self):
        """The limit counts the instructions before the return. One instruction keeps the limit of the file."""
        for n, line in ((1, ""), (2, "set_option maxHeartbeats 4000000 in\n"),
                        (7, "set_option maxHeartbeats 14000000 in\n")):
            with self.subTest(n):
                out = text(one(TOKEN), ("ldrU", 0, 1, 0, 0), *[("addImm", 0, 0, 0, 1, 0)] * (n - 1), RET)
                self.assertIn("\n" + line + "theorem block0", out)
                self.assertEqual(out.count("maxHeartbeats"), len(line) > 0)

    def test_part_of_a_field(self):
        out = text(one(JSON, "j"), ("ldrbU", 24, 0, 0), RET)
        self.assertIn("extractLsb' 0 8", out)

    def test_network_byte_order(self):
        """What gcc 13.3 -O2 makes of `if (!a || a->sin_family != 2) return 0; return ntohs(a->sin_port);`."""
        port = Struct("sockaddr_in", 16, 4, (Field("sin_family", 0, 2), Field("sin_port", 2, 2)))
        rows = tuple(decode("f", i, w, ENCODINGS) for i, w in enumerate((
            0xaa0003e1, 0x52800000, 0xb40000a1, 0x79400022, 0x52800000, 0x7100085f, 0x54000040, 0xd65f03c0,
            0x79400420, 0x5ac00400, 0x12003c00, 0xd65f03c0)))
        self.assertEqual((rows[9].tag, rows[9].fields), ("rev16", (0, 0, 0)))
        abi = one(port, "a", null=True)
        out = struct_flow.reduction(rows, abi, struct_flow.program(rows, abi.scalar_inputs))
        self.assertIn("Scalar.reverse16W", out)
        self.assertNotIn("reverseValue", out)

    def test_pointer_and_number_in_one_condition(self):
        """The kernel must see the state that a conditional comparison leaves, not compute the flags."""
        code = (("subsImm", 0, 31, 1, 4, 0), ("ccmpImm", 1, 0, 2, 0, 4), ("condBranch", 3, 0), ("ldrU", 0, 1, 0, 0), RET,
                ("orr", 0, 0, 31, 0, 31, 0), RET)
        out = text(one(TOKEN, null=True, numbers=(Number("n", 1),)), *code)
        self.assertEqual(out.count("have opened1 : "), 2)  # In both cases of the pointer.
        self.assertEqual(out.count("⟨f1, opened1, "), 3)  # Two sides, and the one that is left without the struct.
        self.assertNotIn("congrArg some flags1", out)
        self.assertNotIn("opened", text(one(TOKEN, null=True), ("cbz", 1, 2, 0), ("ldrU", 0, 1, 0, 0), RET))

    def test_other_inputs_are_stale(self):
        abi = one(HIST, "h")
        rows = listing(("ldrU", 0, 9, 0, 0), RET, encodings=ENCODINGS)
        with self.assertRaisesRegex(ValueError, "stale program"):
            struct_flow.reduction(rows, replace(abi, numbers=(Number("i", 1),)),
                                  struct_flow.program(rows, abi.scalar_inputs))


class Refusals(unittest.TestCase):
    def refused(self, reason, word, abi, *ops):
        with self.assertRaises(Gap) as found:
            text(abi, *ops)
        self.assertIn(f"word {word} ", str(found.exception))
        self.assertIn(reason, str(found.exception))

    def test_r1_write(self):
        self.refused("the code writes bytes 4 to 7 of t. roStruct allows only reading. Structs that are written are not "
                     "supported yet", 2, one(TOKEN),
                     ("orr", 1, 0, 0, 0, 31, 1), ("ldrU", 0, 1, 0, 0), ("strU", 0, 1, 1, 31), RET)

    def test_r2_addresses_compared(self):
        self.refused("the code compares the addresses a and b", 1, two(TOKEN),
                     ("subsShift", 1, 0, 1, 0, 0, 31), ("condBranch", 3, 0), ("ldrU", 0, 1, 0, 0), RET,
                     ("movz", 0, 0, 1, 0), RET)

    def test_r3_computed_index(self):
        abi = one(HIST, "h", numbers=(Number("i", 1),))
        self.refused("the address depends on x1. Only fixed places in a struct are supported", 1, abi,
                     ("ubfm", 1, 1, 62, 2, 1, 1), ("addShift", 1, 0, 1, 0, 0, 0), ("ldrU", 0, 2, 0, 0), RET)
        self.refused("the address depends on x8. Only fixed places in a struct are supported", 1, abi,
                     ("andImm", 0, 0, 0, 2, 1, 8), ("addExtend", 1, 8, 2, 2, 0, 8), ("ldrU", 0, 2, 8, 0), RET)

    def test_r4_missing_field(self):
        short = replace(TOKEN, fields=TOKEN.fields[:2])
        self.refused("the code loads bytes 8 to 15 of t. Bytes 8 to 15 are in no field of Token. If your source has fields "
                     "there, declare them", 0, one(short, result_bits=64), ("ldrU", 1, 1, 0, 0), RET)

    def test_r5_null_test_without_or_null(self):
        self.refused("the code tests whether t is 0, but the certify line does not allow 0. Write (t : roStruct Token @ x0 or "
                     "null); the model then gets an Option Token", 0, one(TOKEN),
                     ("cbz", 1, 2, 0), ("ldrU", 0, 1, 0, 0), RET)

    def test_r6_or_null_without_a_test(self):
        self.refused("t can be 0 here, and the code loads from it. Remove \"or null\" if the caller must not pass 0", 0,
                     one(TOKEN, null=True), ("ldrU", 0, 1, 0, 0), RET)

    def test_names_the_pointer_that_is_loaded(self):
        """a is tested, b is not: the message must not blame a. It also follows a copy, and a constant 0 is no argument."""
        both = two(TOKEN, null=True)
        load, end = ("ldrU", 0, 1, 1, 0), "b can be 0 here, and the code loads from it"
        self.refused(end, 1, both, ("cbnz", 1, 3, 0), load, RET, ("ldrU", 0, 1, 0, 0), RET)
        self.refused(end, 2, both, ("cbnz", 1, 4, 0), ("orr", 1, 0, 1, 0, 31, 2), ("ldrU", 0, 1, 2, 0), RET,
                     ("ldrU", 0, 1, 0, 0), RET)
        self.refused("a can be 0 here, and the code loads from it", 0, both, ("ldrU", 0, 1, 0, 0), RET)

    def test_field_out_of_reach(self):
        """gcc adds first, clang puts the place into a register. Neither is a computed index."""
        far = Struct("Far", 65536, 4, (Field("last", 65532, 4),))
        limits = ("This is not supported yet: the load itself must contain the place. A load of 8 bytes can do that up to byte "
                  "32760 of the struct, of 4 bytes up to 16380, of 2 bytes up to 8190, of 1 byte up to 4095.")
        self.refused("the code first adds 49152 to the address p. " + limits, 0, one(far, "p"),
                     ("addImm", 1, 0, 0, 12, 1), ("ldrU", 0, 4095, 0, 0), RET)
        self.refused("the code takes the place in p from x8, which holds a constant. " + limits, 1, one(far, "p"),
                     ("movz", 0, 0, 65532, 8), ("ldrReg", 0, 8, 3, 0, 0, 0), RET)
        text(one(replace(far, fields=(Field("last", 16380, 4),)), "p"), ("ldrU", 0, 4095, 0, 0), RET)

    def test_r7_follows_a_field(self):
        self.refused("the address comes from field child of j. Following a pointer that is stored in memory is not "
                     "supported yet", 1, one(JSON, "j"), ("ldrU", 1, 2, 0, 0), ("ldrU", 0, 6, 0, 0), RET)

    def test_r8_before_the_struct(self):
        self.refused("the code loads bytes -8 to -1 of p, before the struct begins", 0, one(TOKEN, "p", result_bits=64),
                     ("ldur", 1, 504, 0, 0), RET)

    def test_r11_behind_the_end(self):
        self.refused("the code loads bytes 40 to 43 of h, but Hist has only 40 bytes (0 to 39)", 0, one(HIST, "h"),
                     ("ldrU", 0, 10, 0, 0), RET)

    def test_r12_field_and_padding(self):
        self.refused("the code loads bytes 0 to 3 of t. Bytes 1 to 3 are in no field of Token", 0, one(TOKEN),
                     ("ldrU", 0, 0, 0, 0), RET)

    def test_r13_returns_an_address(self):
        self.refused("the compiler first selects one of the pointers a and b (in C: ... ? a : b) and goes on with the selected address. "
                     "This is not supported yet.", 3,
                     two(TOKEN, result_bits=64), ("ldrU", 0, 1, 0, 3), ("ldrU", 0, 1, 1, 2),
                     ("subsShift", 0, 0, 2, 0, 3, 31), ("csel", 1, 1, 2, 0, 0), RET)
        self.refused("the result is the address t.", 0, one(TOKEN, result_bits=64), RET)

    def test_r14_below_the_alignment(self):
        self.refused("the code loads 4 bytes of t at an address that need not be a multiple of 4, because Token has align 1",
                     0, one(replace(TOKEN, align=1)), ("ldrU", 0, 1, 0, 0), RET)

    def test_r16_sign(self):
        self.refused("the code loads field bal of a and extends its sign", 0, one(ACC, "a", result_bits=64),
                     ("ldrshU", 0, 2, 0, 0), RET)

    def test_r17_several_fields(self):
        bytes_ = Struct("Rgba", 4, 1, tuple(Field(name, i, 1) for i, name in enumerate("rgba")))
        self.refused("one register receives bytes 0 to 3 of a, which are the fields r, g, b and a", 0, one(bytes_, "a"),
                     ("ldrU", 0, 0, 0, 0), RET)

    def test_r19_computes_with_addresses(self):
        self.refused("the code computes with the addresses a and b", 0, two(TOKEN, null=True),
                     ("orr", 1, 0, 0, 0, 1, 1), ("subsImm", 1, 31, 1, 0, 0), ("csinc", 0, 31, 1, 31, 0), RET)


if __name__ == "__main__":
    unittest.main()
