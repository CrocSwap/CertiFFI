# SPDX-License-Identifier: Apache-2.0
"""Row 59 (D3949, R3 4242): every pass says which part of a result it does not check."""

import unittest

from . import matrix, result_regs

X1 = ("This pass says nothing about X1. If your function returns a single number or address of up to 8 bytes, it "
      "returns nothing in X1. If it returns a struct, a pair, a 128-bit number, or a Rust `Option`, `Result` or "
      "slice, a part of the result can be in X1. This tool can't check that part. Check it in another way, "
      "such as a test.\n")
VOID_LINE = "This pass says nothing about a return value. If your function returns one, for example a status, it is not checked.\n"


def report(*interface):
    return {"accepted": {"interface": list(interface)}}


class Lines(unittest.TestCase):
    PAIR = "certifyDemo.pair(a:U@x0)returnsx0frame0keepsabi"
    KEEP = "certifyDemo.keep(a:U@x0)(b:U@x1)returnsx0frame0keepsabi"
    VOID = "certifyDemo.f(d:rwArrayU32@x0fixed4)returnsvoid"

    def test_results(self):
        self.assertEqual(result_regs.results([self.PAIR, self.VOID, "certifyDemo.g(d:woArrayU8@x0lengthx2)(v:U8@x1)returnsptrd@x0",
                                              "certifyDemo.h(x:U32@x0)returnsU32@x0", "certifyDemo.m(x:U@x0)returnsx1",
                                              "certifyDemo.k(x:U@x0)returnsr@x0"]),
                         {"pair": 0, "f": None, "g": 0, "h": 0, "m": 1, "k": 0})

    def test_every_pass_with_the_result_in_x0(self):
        # Also when the code never writes X1, as keep(a, b) = {a + 1, b} with `add x0, x0, #1; ret` (R1 3304).
        self.assertEqual(result_regs.lines(report(self.PAIR)), X1)
        self.assertEqual(result_regs.lines(report(self.KEEP)), X1)

    def test_void(self):
        self.assertEqual(result_regs.lines(report(self.VOID)), VOID_LINE)

    def test_several_of_one_kind_without_names(self):
        self.assertEqual(result_regs.lines(report(self.PAIR, self.KEEP)), X1)

    def test_several_kinds_name_their_functions(self):
        self.assertEqual(result_regs.lines(report(self.PAIR, self.KEEP, self.VOID)).splitlines(), [
            "For `pair` and `keep`: this pass says nothing about X1. If such a function returns a single number or "
            "address of up to 8 bytes, it returns nothing in X1. If it returns a struct, a pair, a 128-bit number, or "
            "a Rust `Option`, `Result` or slice, a part of the result can be in X1. This tool can't check that part. "
            "Check it in another way, such as a test.",
            "For `f`: this pass says nothing about a return value. If `f` returns one, for example a status, it is not "
            "checked."])

    # runtime-arch (b57e, attack-a548 verify/33): every form of the guide's table gets its line.
    FORMS = {
        "(a : U @ x0) (b : U @ x1) returns x0": X1,
        "(a : U @ x0) returns U32 @ x0": X1,
        "(xs : roArray U @ x0 length x1) returns x0": X1,
        "(xs : roArray U @ x0 endAt x1) returns x0": X1,
        "(xs : roArray U @ x0 length x1) (v : U @ x2) returns x0": X1,
        "(lo : U @ x0) (hi : U @ x1) returns x0": X1,
        "(t : roTable U8 @ x1 fixed 16) (x : U @ x0) returns x0": X1,
        "(rows : roArray Row @ x0 length x1) (k : U32 @ x2) returns x0": X1,
        "(a : roArray U8 @ x0 length x2) (b : roArray U8 @ x1 length x2) returns U32 @ x0": X1,
        "(dst : rwArray U8 @ x0 length x2) (src : roArray U8 @ x1 length x2) returns void disjointOrSame dst src": VOID_LINE,
        "(dst : woArray U8 @ x0 length x2) (src : roArray U8 @ x1 length x2) returns ptr dst @ x0 disjoint dst src": X1,
        "(dst : woArray U8 @ x0 length x2) (v : U8 @ x1) returns ptr dst @ x0": X1,
        "(dst : rwArray U32 @ x0 length x2) (src : roArray U32 @ x1 length x2) returns void overlap dst src": VOID_LINE,
        "(dst : rwArray U32 @ x0 fixed 4) returns void": VOID_LINE,
    }

    def test_every_form_of_the_guide(self):
        for form, line in self.FORMS.items():
            with self.subTest(form=form):
                accepted = "".join(f"certify Demo.f {form} frame 0 keeps abi".split())
                self.assertEqual(result_regs.lines(report(accepted)), line)

    def test_another_result_register_has_its_own_message(self):
        self.assertEqual(result_regs.lines(report("certifyDemo.m(x:U@x0)returnsx1")), "")


class SeenBitsTests(unittest.TestCase):
    """Row 61: the ELF does not hold the return type. For 200 + 100 the caller of a uint8_t function gets 44."""
    PLAIN = "certifyDemo.{}(x:U32@x0)(y:U@x1)returnsx0frame0keepsabi"
    ARRAY = "certifyDemo.{}(xs:roArrayU@x0lengthx1)returnsx0frame0keepsabi"

    def report(self, *lines, abi="scalar"):
        return {"abi": abi, "accepted": {"interface": lines, "certificates": [{}] * len(lines)}}

    def test_full_register(self):
        plain, array = self.PLAIN.format("f"), self.ARRAY.format("g")
        self.assertEqual(result_regs.narrower(self.report(plain)),
                         "If " + result_regs.FEWER + result_regs.FEWER_USE + "\n")
        self.assertEqual(result_regs.narrower(self.report(array, abi="array")), "If " + result_regs.FEWER + "\n")
        self.assertEqual(result_regs.narrower(self.report(plain, abi="values")), "If " + result_regs.FEWER + "\n")
        self.assertEqual(result_regs.narrower(self.report(plain, array, abi="array")),
                         "For `f`: if " + result_regs.FEWER + result_regs.FEWER_USE + "\n"
                         "For `g`: if " + result_regs.FEWER + "\n")

    def test_a_callee_gets_no_hint(self):
        """A function that another one calls with `bl` can't have a narrow result yet. The warning stays."""
        report = self.report(self.PLAIN.format("low"), self.PLAIN.format("top"))
        report["bl_targets"] = ["low"]
        self.assertEqual(result_regs.narrower(report),
                         "For `top`: if " + result_regs.FEWER + result_regs.FEWER_USE + "\n"
                         "For `low`: if " + result_regs.FEWER + "\n")

    def test_no_line(self):
        for clause in ("void", "ptrdst@x0", "U32@x0"):
            with self.subTest(clause):
                line = self.PLAIN.format("f").replace("returnsx0", "returns" + clause)
                self.assertEqual(result_regs.narrower(self.report(line)), "")

    def test_w0(self):
        for args, abi, tail in (("(x:U@x0)", "scalar", result_regs.BYTES_USE), ("(a:roArrayU8@x0lengthx2)", "search", ""),
                                ("(t:roTableU8@x1fixed16)(x:U@x0)", "table", "")):
            with self.subTest(abi):
                text = matrix.narrow(self.report(f"certifyDemo.f{args}returnsU32@x0frame0keepsabi", abi=abi))
                self.assertTrue(text.endswith("another field can be there. " + result_regs.BYTES + tail + "\n"), text)


if __name__ == "__main__":
    unittest.main()
