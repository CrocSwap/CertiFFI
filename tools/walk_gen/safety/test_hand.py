# SPDX-License-Identifier: Apache-2.0
"""Questions about values for a proof by hand: where the code is cut, what the author sees, and what is refused."""
import functools
from types import SimpleNamespace
import unittest
from unittest import mock

from ..compose_cases import listing
from . import certification, hand, test_claim, test_premises, typed_spec
from .compose import ENCODINGS, Gap
from .struct_spec import Field, Number, Pointer, Struct, StructInterface

RET = ("ret", 30)
PAIR = Struct("pair", 16, 8, (Field("a", "a", "U64", 0, 8, 1), Field("b", "b", "U64", 8, 8, 1)))
# x2 = 0; do { x3 = [x0]; x1 -= 1; x2 += x3 } while (x1); x0 = x2
LOAD_IN_LOOP = [("movz", 1, 0, 0, 2), ("ldrU", 1, 0, 0, 3), ("subImm", 1, 1, 1, 1, 0), ("addShift", 1, 0, 3, 0, 2, 2),
                ("cbnz", 1, -3, 1), ("orr", 1, 0, 2, 0, 31, 0), RET]
DOWN = [("subImm", 1, 1, 1, 1, 0), ("cbnz", 1, -1, 1)]  # do n -= 1 while (n)


def struct(numbers=(Number("n", 1, 64),), null=False, bits=64):
    return StructInterface((Pointer("p", PAIR, 0, null),), numbers, 0, bits)


def scalar(line="(x : U @ x0) (n : U @ x1)", frame=0):
    text = ("abbrev U := BitVec 64\nlayout Demo from image using AAPCS64\ndef m (x n : U) : U := x\n"
            f"certify Demo.f {line} returns x0 frame {frame} keeps abi\n  models m\n")
    return typed_spec.interfaces(text, strict=True)[1]["f"]


def made(abi, *ops):
    rows = listing(*ops, encodings=ENCODINGS)
    return hand.Hand(SimpleNamespace(rows=rows), abi, hand.plan(rows, isinstance(abi, StructInterface)))


class QuestionTests(unittest.TestCase):
    def test_cut_at_each_loop(self):
        two = made(scalar(), ("subImm", 1, 0, 0, 1, 0), ("cbnz", 1, -1, 0), *DOWN, RET)
        self.assertEqual(two.cuts, [0, 2])
        text = two.emit()
        for start, stop in ((0, 0), (0, 2), (2, 2)):
            self.assertRegex(text, rf"\(next : From{stop} img v [^\n]*\) : From{start} img v ")
        self.assertIn("(result : ", text)

    def test_only_live_registers(self):
        one = made(scalar(), *DOWN, RET)
        self.assertIn("def From0 (img : Image) (v x0 x1 : BitVec 64)", one.emit())
        gone = made(scalar(), *DOWN, ("movz", 1, 0, 7, 0), RET)
        self.assertIn("def From0 (img : Image) (v x1 : BitVec 64)", gone.emit())

    def test_no_address_in_a_question(self):
        """x0 holds the address in every round. The question names the field, not the register."""
        one = made(struct(), *LOAD_IN_LOOP)
        text = one.emit()
        self.assertIn("def From1 (img : Image) (t0 : Contents0) (v x1 x2 : BitVec 64)", text)
        self.assertIn("t.g[0] = s.regs.gpr[0]", text)
        self.assertEqual(len(one.heads), 3)
        for head in one.heads:
            self.assertNotIn("s.regs", head)
            self.assertNotIn("x0", head)
        self.assertIn("(t0.1[0])", one.heads[1])

    def test_copied_address(self):
        """The loop loads through a copy of the address, and the old register gets a number."""
        one = made(struct(), ("orr", 1, 0, 0, 0, 31, 4), ("movz", 1, 0, 0, 0), ("ldrU", 1, 1, 4, 3),
                   ("addShift", 1, 0, 3, 0, 0, 0), ("subImm", 1, 1, 1, 1, 0), ("cbnz", 1, -3, 1), RET)
        self.assertEqual(one.held[2], {4: 0})
        self.assertIn("def From2 (img : Image) (t0 : Contents0) (v x0 x1 : BitVec 64)", one.emit())

    def test_brackets(self):
        texts = {"v1": "x0 + x1", "v2": "(x0 >>> 1)"}
        self.assertEqual(hand.replace("v1 * v2", texts), "(x0 + x1) * (x0 >>> 1)")
        self.assertEqual(hand.replace("(v1) * x2", texts), "(x0 + x1) * x2")
        self.assertEqual(hand.replace("v1", texts, True), "(x0 + x1)")
        # Two pairs of brackets are not one pair around the whole.
        self.assertEqual(hand.replace("(x0) + (x1)", texts, True), "((x0) + (x1))")


class MessageTests(unittest.TestCase):
    ERRORS = "error: CertiFFI/Programs/M/Author.lean:5:2: unsolved goals\nx : Nat\n⊢ x = 1\nerror: CertiFFI/Programs/M/Author.lean:6:0: no\n"

    def test_lines_of_the_author_file(self):
        text = "one\ntwo\nthree\n"
        self.assertEqual(hand.said(self.ERRORS, "head\nmore\nlast\n" + text, text, "E.txt"),
                         "line 2, column 3: unsolved goals\nx : Nat\n⊢ x = 1\nline 3, column 1: no")

    def test_text_that_is_not_there(self):
        """Then no line number is better than a wrong one."""
        self.assertIn("Author.lean:5:2: unsolved", hand.said(self.ERRORS, "head\n", "other\n", "E.txt"))

    def test_long(self):
        out = hand.said("error: a\n" * 5000, "", "x", "E.txt")
        self.assertLess(len(out), hand.SHOWN + 200)
        self.assertTrue(out.endswith("All of it is in E.txt in the output folder."))


class RefusalTests(unittest.TestCase):
    def refused(self, words, abi, *ops):
        with self.assertRaisesRegex((Gap, ValueError), words):
            made(abi, *ops).emit()

    def test_address_as_a_value(self):
        self.refused("tests the address of p", struct(), ("cbz", 1, 2, 0), ("ldrU", 1, 0, 0, 0), RET)
        self.refused("result is the address", struct(), *DOWN, RET)

    def test_moving_pointer(self):
        """p + 1 in a loop would read behind the struct."""
        self.refused("adds 16 to the address p", struct(), ("ldrU", 1, 0, 0, 2), ("addImm", 1, 0, 0, 16, 0),
                     ("subImm", 1, 1, 1, 1, 0), ("cbnz", 1, -3, 1), ("orr", 1, 0, 2, 0, 31, 0), RET)

    def test_store(self):
        self.refused("writes", struct(), ("strU", 1, 0, 0, 1), RET)

    def test_behind_the_struct(self):
        self.refused("has only 16 bytes", struct(), ("ldrU", 1, 2, 0, 0), RET)

    def test_memory_without_a_struct(self):
        self.refused("touches no data", scalar(), ("ldrU", 1, 0, 0, 0), RET)

    def test_argument_that_is_not_declared(self):
        self.refused("reads x1, but the certify line has no argument there", struct(numbers=()), ("addShift", 1, 0, 1, 0, 1, 0), RET)
        self.refused("reads x2", scalar(), ("addShift", 1, 0, 2, 0, 2, 0), RET)

    def test_header(self):
        self.assertEqual(hand.refuse(scalar()), "")
        self.assertEqual(hand.refuse(struct()), "")
        self.assertIn("frame 0", hand.refuse(scalar(frame=16)))
        self.assertIn("or null", hand.refuse(struct(null=True)))
        self.assertIn("64 bits", hand.refuse(struct(bits=32)))

    def test_too_many_ways(self):
        ops = [op for i in range(7) for op in (("cbz", 1, 2, 1), ("addImm", 1, 0, 0, 1, 0))]
        self.refused("more than 64 ways", scalar(), *ops, RET)


NUMBERS = ("certify Demo.f (x : U @ x0) (n : U @ x1) returns x0" + test_premises.KEEP + "models f\n",
           [("addShift", 1, 0, 0, 0, 0, 0), *DOWN, RET])
STRUCTS = ("  struct pair size 16 [a : U64 @ 0, b : U64 @ 8]\ncertify Demo.f (p : roStruct pair @ x0) (n : U64 @ x1) returns x0"
           + test_premises.KEEP + "models f\n", LOAD_IN_LOOP)
LOOP_CLAIM = test_claim.CLAIM.with_name("StructLoop.olean")


@unittest.skipUnless(test_claim.READY and test_claim.CLAIM.is_file() and LOOP_CLAIM.is_file() and test_claim.test_elfwords.PACKAGES,
                     "build CertiFFI.Card.Entry.CallSafety.Claim and StructLoop first")
class ComparedTests(unittest.TestCase):
    """Acceptance compares the generated claim with the library's. A claim that says less, or asks more, is refused."""
    NS = "Check"
    lean, compile = test_claim.ComparedTests.lean, test_claim.ComparedTests.compile
    setUp, compare = test_claim.ComparedTests.setUp, test_claim.ComparedTests.compare

    def answer(self, shape, change=lambda text: text):
        from .linked import _function
        header, ops = shape

        def generate(header, ops):
            fn = _function("f", 0x80001000, tuple(row.word for row in listing(*ops, encodings=ENCODINGS)), ())
            with mock.patch.object(certification.linked, "load_image", return_value={"f": fn}):
                made = certification.generate(None, test_premises.HEAD + header, "Check", by_hand=True)
            return {**made, "Image": change(made["Image"])}
        module = "{ module := `CertiFFI.Card.Entry.CallSafety.StructClaim }"
        with (mock.patch.dict(test_premises.SHAPES, {"by hand": ("hand", header, ops)}),
              mock.patch.object(test_premises, "generate", generate),
              mock.patch.object(test_claim, "claim_request", functools.partial(test_claim.claim_request, by_hand=True)),
              mock.patch.object(test_claim, "COMPARE", test_claim.COMPARE.replace(
                  module, module + ", " + module.replace("StructClaim", "StructLoop")))):
            line, = self.compare("by hand")
        return line

    def test_forms(self):
        self.assertRegex(self.answer(NUMBERS), "^compared: NumberLoop, keeps x")
        self.assertRegex(self.answer(STRUCTS), "^compared: BlocksLoop, keeps x")

    def test_other_claims(self):
        low = "E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret →\n    ∃ n dst"
        for shape, name, old, new in (
                (NUMBERS, "hidden condition", low, "s.regs.gpr[1] ≠ 0 → " + low),
                (STRUCTS, "hidden condition", low, "xs.1.1[0] ≠ 0 → " + low),
                (NUMBERS, "another place", "g[0].toNat = y", "g[1].toNat = y"),
                (STRUCTS, "another place", "g[0] = acc", "g[1] = acc"),
                (STRUCTS, "another field", "(f xs.1 ", "(f (xs.1.2.1, xs.1.1, ()) "),
                (STRUCTS, "larger struct", "⟨0, 16, 8, parts0", "⟨0, 32, 8, parts0"),
                (STRUCTS, "any memory", "(Claim.InAreas (Claim.areas s blocks xs)) n s dst", "(fun _ => True) n s dst"),
                (NUMBERS, "any memory", "(fun _ => False) n s dst", "(fun _ => True) n s dst"),
                (NUMBERS, "no return", "dst.regs._PC = E.ret ∧ Done s (f", "E.ret = E.ret ∧ Done s (f")):
            def change(text):
                self.assertEqual(text.count(old), 1, old)
                return text.replace(old, new)
            with self.subTest(name, header=shape[0][:40]):
                self.assertRegex(self.answer(shape, change), "^refused: ")


if __name__ == "__main__":
    unittest.main()
