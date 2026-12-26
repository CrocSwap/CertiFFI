# SPDX-License-Identifier: Apache-2.0
"""Generate paths from decoded register transfers, without matching example words."""
from types import SimpleNamespace
import unittest

from ..test_typed_spec import listing
from . import matrix, table_lookup, table_spec
from .compose import Gap

HEAD = "layout Demo from image using AAPCS64\ncertify Demo.f "
END = " returns x0 frame 0 keeps abi models f"
ONE = "(t : roTable U8 @ x1 fixed 256) (x : U @ x0)"
MASK = ("andImm", 1, 1, 0, 7, 0, 2)
READ = ("ldrbReg", 2, 3, 0, 1, 0)


def render(header, *ops):
    text = HEAD + header + END
    _, items = table_spec.interfaces(text)
    fn = SimpleNamespace(rows=tuple(listing(*ops, ("ret", 30))))
    abi = items["f"]
    program = table_lookup.plan(fn, abi)
    return table_lookup.reduction(fn, abi, program)


class TableLookup(unittest.TestCase):
    def test_long_functions_get_a_larger_budget(self):
        header = "(a : roTable U @ x0 fixed 1)"
        for n, line in ((20, ""), (21, "set_option maxHeartbeats 2205000 in\n")):
            text = render(header, ("ldrU", 1, 0, 0, 0), *[("addImm", 1, 0, 0, 1, 0)] * (n - 2))
            self.assertIn("\n\n" + line + "theorem prove ", text)
            self.assertEqual(text.count("maxHeartbeats"), len(line) > 0)

    def test_two_regions_and_aliasing_destinations(self):
        header = "(a : roTable U @ x0 fixed 1) (b : roTable U8 @ x1 fixed 256)"
        body = render(header, ("ldrU", 1, 0, 0, 0), MASK, ("ldrbReg", 2, 3, 0, 1, 1),
                      ("eorShift", 1, 0, 0, 0, 1, 0))
        for part in ("inp0.read", "inp1.read", "Or.inl h", "Or.inr (h)", "mask_lt v0 255#64",
                     "path0.body", "d0 d2 span0 perm0 span2 perm2", "Finish.atRet"):
            self.assertIn(part, body)

    def test_unaligned_immediate_and_aligned_index_on_same_base(self):
        h = "(a : roTable U @ x0 fixed 256)"
        load = ("ldrU", 1, 0, 0, 3)
        body = render(h, load, ("orr", 1, 0, 3, 0, 31, 0))
        self.assertIn("InputAt s s.regs.gpr[0] 8 256 1 xs0", body)
        self.assertIn("inp0.byteSpan", body)
        mixed = render(h, load, ("andImm", 1, 1, 0, 7, 3, 2), ("ldrReg", 1, 2, 3, 1, 0, 0))
        self.assertNotIn("byteSpan", mixed)
        self.assertIn("Input s s.regs.gpr[0] 8 256 xs0", mixed)

    def test_scaled_reads(self):
        for size, tag, extra in ((1, "ldrbReg", ()), (2, "ldrhReg", ()),
                                 (4, "ldrReg", (0,)), (8, "ldrReg", (1,))):
            for opt in (2, 3, 6):
                header = ONE.replace("U8", f"BitVec {8*size}")
                body = render(header, MASK, (tag, *extra, 2, opt, 1, 1, 0))
                self.assertIn({2: "uxtw_addr", 3: "uxtx_addr", 6: "sxtw_addr"}[opt], body)
                self.assertIn(f"let d1 : BitVec {8*size}", body)

    def test_width_and_mask(self):
        header = "(a : roTable U8 @ x0 fixed 2) (b : roTable U8 @ x1 fixed 256)"
        self.assertIn("narrow_lt d0", render(header, ("ldrbU", 1, 0, 2), READ))
        self.assertIn("15#32", render(ONE, ("andImm", 0, 0, 0, 3, 0, 2), READ))
        self.assertIn("255#64", render(ONE, ("ubfm", 1, 1, 0, 7, 0, 2), READ))

    def test_extract_index(self):
        body = render(ONE, ("ubfm", 1, 1, 8, 15, 0, 2), READ)
        self.assertIn("mask_lt (BitVec.rotateRight x0 8) 255#64", body)
        with self.assertRaisesRegex(Gap, "no proved bound"):
            render(ONE, ("ubfm", 1, 1, 8, 16, 0, 2), READ)

    def test_rejects_unproved_access(self):
        for header, ops, reason in (
            (ONE.replace("256", "255"), [MASK, READ], "no proved bound"),
            (ONE.replace("U @", "U8 @"), [("ldrbReg", 0, 3, 0, 1, 0)], "no proved bound"),
            (ONE, [MASK, ("addImm", 1, 2, 2, 1, 0), READ], "no proved bound"),
            (ONE, [MASK, ("ldrhReg", 2, 3, 1, 1, 0)], "load width"),
            (ONE, [("ldrbU", 256, 1, 0)], "constant address"),
            (ONE, [MASK, ("ldrbReg", 2, 7, 0, 1, 0)], r"form of the index into the table \(SXTX\) is not supported"),
            (ONE, [MASK, ("ldrbReg", 1, 3, 0, 1, 0)], "index into the table comes from x1, and x1 does not hold a number here. It can hold"),
            (ONE.replace("U8", "U16"), [MASK, ("ldrhReg", 2, 3, 0, 1, 0)], "moves the address by 1, and an element of the table has 2 bytes"),
            (ONE.replace("256", str(2**31 + 1)), [MASK, ("ldrbReg", 2, 6, 0, 1, 0)], "more than 2147483648 elements. An index of type int cannot reach"),
            (ONE.replace("256", "255"), [MASK, ("ldrbReg", 2, 6, 0, 1, 0)], "no proved bound"),
            (ONE, [("strbU", 0, 1, 0)], "read-only"),
            (ONE, [("ldrbU", 0, 1, 1), MASK, READ], "unchanged table base")):
            with self.subTest(reason=reason), self.assertRaisesRegex(Gap, reason):
                render(header, *ops)

    def test_author(self):
        text = HEAD + ONE + END
        src, _, _, _ = matrix.author(text, "Example", 1)
        self.assertIn("Demo.f.tableValue", src)
        matrix.check_reading(text, {"layout": "layoutDemofromimageusingAAPCS64",
                                    "certify": ["".join(text.splitlines()[1].split(" models")[0].split())],
                                    "models": [text.split("models ")[1].split()[0]]})
