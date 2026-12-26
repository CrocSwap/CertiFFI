# SPDX-License-Identifier: Apache-2.0
"""Questions about values for a proof by hand: where the code is cut, what the author sees, and what is refused."""
from types import SimpleNamespace
import re
import unittest
from pathlib import Path
from unittest import mock

from ..compose_cases import listing
from . import hand, test_claim, test_premises, typed_spec
from .compose import ENCODINGS, Gap

RET = ("ret", 30)
DOWN = [("subImm", 1, 1, 1, 1, 0), ("cbnz", 1, -1, 1)]  # do n -= 1 while (n)

FORM = """\
theorem way0 {img : Image} {v x0 x1 : BitVec 64}
    (next : From1 img v x0 x1 7#64) : From0 img v x0 x1

theorem way1 {img : Image} {v x0 x1 x2 : BitVec 64}
    (when6 : x1 ≠ 1#64)
    (next : From1 img v (BitVec.setWidth 64 ((BitVec.setWidth 32 ((BitVec.setWidth 64 ((BitVec.setWidth 128 x0 * BitVec.setWidth 128 x1) >>> (64 : Nat))) + (BitVec.setWidth 64 ((BitVec.setWidth 128 x0 * BitVec.setWidth 128 x1) >>> (64 : Nat))) * x1)) * (BitVec.setWidth 32 x1))) (x1 - 1#64) ((BitVec.setWidth 64 ((BitVec.setWidth 32 ((BitVec.setWidth 64 ((BitVec.setWidth 128 x0 * BitVec.setWidth 128 x1) >>> (64 : Nat))) + (BitVec.setWidth 64 ((BitVec.setWidth 128 x0 * BitVec.setWidth 128 x1) >>> (64 : Nat))) * x1)) * (BitVec.setWidth 32 x1))) - x2 * x1)) : From1 img v x0 x1 x2

theorem way2 {img : Image} {v x0 x1 x2 : BitVec 64}
    (when6 : x1 = 1#64)
    (result : (BitVec.setWidth 64 ((BitVec.setWidth 32 ((BitVec.setWidth 64 ((BitVec.setWidth 128 x0 * BitVec.setWidth 128 x1) >>> (64 : Nat))) + (BitVec.setWidth 64 ((BitVec.setWidth 128 x0 * BitVec.setWidth 128 x1) >>> (64 : Nat))) * x1)) * (BitVec.setWidth 32 x1))) = v) : From1 img v x0 x1 x2"""


def scalar(line="(x : U @ x0) (n : U @ x1)", frame=0):
    text = ("abbrev U := BitVec 64\nlayout Demo from image using AAPCS64\ndef m (x n : U) : U := x\n"
            f"certify Demo.f {line} returns x0 frame {frame} keeps abi\n  models m\n")
    return typed_spec.interfaces(text, strict=True)[1]["f"]


def made(abi, *ops):
    rows = listing(*ops, encodings=ENCODINGS)
    return hand.Hand(SimpleNamespace(rows=rows), abi, hand.plan(rows))


class QuestionTests(unittest.TestCase):
    def test_the_named_tactics_are_the_allowed_ones(self):
        """The message names every tactic that accept.lean allows, and no other."""
        text = Path(hand.__file__).with_name("accept.lean").read_text()
        start = text.index("def proofForms")
        kinds = re.findall(r"``([^\s,\]]+)", text[start:text.index("\n\n", start)])

        def plain(name):
            return re.sub(r"[^a-z']", "", re.sub(r"^tactic(?=[A-Z_])", "", name).lower())
        allowed = {plain(k.split(".")[-1].strip("«»")) for k in kinds if re.search("[tT]actic|calc", k)}
        # Parts of a tactic, and `by` itself. None of them is a tactic that an author can name.
        parts = {"", "bytactic", "bytactic'", "seq", "seqindented", "seqbracketed", "paren", "casearg", "elimtarget", "rcasespatmed",
                 "rcasespatlo", "one", "tuple", "ignore", "binder", "inductionalts", "inductionalt", "inductionaltlhs", "generalizearg",
                 "rwruleseq", "rwrule", "rwaat", "optconfig", "configitem", "posconfigitem", "simplemma", "simperase", "simpstar",
                 "simpargs", "simppre", "simppost", "discharger", "simpaargsrest", "location", "locationhyp", "locationtype", "locationwildcard",
                 "calcsteps", "calcfirststep", "calcstep", "nestedtactic", "unknown"}
        names = {"rwseq": "rw", "rewriteseq": "rewrite", "calctactic": "calc"}
        # `by_cases` is let in by `harmlessToken`, and `decide +kernel` is `decide` with its option.
        self.assertEqual({names.get(k, k) for k in allowed - parts} | {"bycases", "decidekernel"}, {plain(t) for t in hand.TACTICS})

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

    def test_narrow_arguments(self):
        """The model gets the low bits, and the start of the code is any whole register."""
        text = made(scalar("(x : U @ x0) (n : (BitVec 32) @ x1)"), *DOWN, RET).emit()
        self.assertIn("(hand : ∀ x0 x1 : BitVec 64, From0 img (f x0 (BitVec.setWidth 32 x1)) x0 x1)", text)

    def test_no_words_of_the_machine_model(self):
        for op in (("umulh", 1, 0, 0), ("smulh", 1, 0, 0), ("sdiv", 1, 1, 0, 0), ("sdiv", 0, 1, 0, 0), ("udiv", 1, 1, 0, 0), ("madd", 1, 1, 0, 0, 0), ("madd", 1, 1, 31, 0, 0), ("msub", 1, 1, 0, 0, 0), ("madd", 0, 1, 0, 0, 0),
                   ("madd", 0, 1, 31, 0, 0), ("msub", 0, 1, 0, 0, 0), ("umaddl", 1, 0, 0, 0), ("smaddl", 1, 31, 0, 0)):
            with self.subTest(op):
                one = made(scalar(), op, *DOWN, RET)
                one.emit()
                for head in one.heads:
                    self.assertNotRegex(head, r"Sail|ArmFull|: Int")

    def test_division_and_signed_product(self):
        for op, value in ((("udiv", 1, 1, 0, 0), "x0 / x1"), (("sdiv", 1, 1, 0, 0), "BitVec.sdiv (x0) (x1)"),
                          (("smulh", 1, 0, 0), "BitVec.setWidth 64 ((BitVec.signExtend 128 x0 * BitVec.signExtend 128 x1) >>> (64 : Nat))")):
            with self.subTest(op):
                one = made(scalar(), op, RET)
                one.emit()
                self.assertIn(f"(result : ({value}) = v)", one.heads[0])

    def test_opposite(self):
        for prop, other in (("x1 = 0#64", "x1 ≠ 0#64"), ("v2 ≠ v3 + 1#32", "v2 = v3 + 1#32"), ("x0 < x1", "¬(x0 < x1)"),
                            ("(x0 = 1#64) ∧ (x1 ≠ 2#64)", "¬((x0 = 1#64) ∧ (x1 ≠ 2#64))"), ("f (x0 = x1)", "¬(f (x0 = x1))"),
                            ("p → x0 = x1", "¬(p → x0 = x1)")):
            self.assertEqual(hand.opposite(prop), other)

    def test_the_printed_form_stays(self):
        """Finished proofs use this form, for example in `rw`. Whoever changes it breaks them: say so where the change is announced."""
        one = made(scalar(), ('movz', 1, 0, 7, 2), ('umulh', 1, 0, 0), ('madd', 1, 1, 0, 0, 0), ('madd', 0, 1, 31, 0, 0), ('msub', 1, 1, 0, 2, 2),
                   ("subsImm", 1, 1, 1, 1, 0), ("condBranch", -5, 1), RET)
        one.emit()
        self.assertEqual("\n\n".join(one.heads), FORM)

    def test_brackets(self):
        texts = {"v1": "x0 + x1", "v2": "(x0 >>> 1)"}
        self.assertEqual(hand.replace("v1 * v2", texts), "(x0 + x1) * (x0 >>> 1)")
        self.assertEqual(hand.replace("(v1) * x2", texts), "(x0 + x1) * x2")
        self.assertEqual(hand.replace("v1", texts, True), "(x0 + x1)")
        # Two pairs of brackets are not one pair around the whole.
        self.assertEqual(hand.replace("(x0) + (x1)", texts, True), "((x0) + (x1))")


    def test_flags_at_the_return(self):
        """A way that sets flags still has them at the return, and `Done` does not ask for them."""
        text = made(scalar(), ("subsImm", 1, 1, 1, 1, 0), ("condBranch", -1, 1), RET).emit()
        self.assertIn("fun dst h => ⟨_, by rw [← sp', ← mem']; exact ⟨h.1, h.2.1, h.2.2.1, trivial, h.2.2.2.2⟩, kept', value⟩", text)
        self.assertNotIn("exact h, kept'", text)


class MessageTests(unittest.TestCase):
    def test_a_bare_by_is_no_proof(self):
        for end in (" by", " by\n", " by  -- later\n", "\n  by\n\n"):
            text = "certify Demo.f\n  models m" + end
            cut = hand.without_by(text, typed_spec._headers(text))
            self.assertNotRegex(typed_spec._headers(cut), r"\bby\b")
            self.assertEqual(cut.replace(" ", ""), text.replace("by", "", 1).replace(" ", ""))
        for text in ("models m by\n  exact h\n", "models m\n", "models m by skip", "-- models m by"):
            self.assertEqual(hand.without_by(text, typed_spec._headers(text)), text)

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

    def test_memory(self):
        self.refused("touches no data", scalar(), ("ldrU", 1, 0, 0, 0), RET)

    def test_calls(self):
        for op in (("bl", 1), ("bl", -1), ("blr", 1), ("br", 1)):
            with self.subTest(op), self.assertRaisesRegex(Gap, "only for a function without calls"):
                made(scalar(), op, RET)

    def test_argument_that_is_not_declared(self):
        self.refused("reads x2, but the certify line has no argument there", scalar(), ("addShift", 1, 0, 2, 0, 2, 0), RET)

    def test_header(self):
        self.assertEqual(hand.refuse(scalar()), "")
        self.assertIn("frame 0", hand.refuse(scalar(frame=16)))
        for line in ("(x : U32 @ x0) (n : U @ x1)", "(x : U @ x0) (n : (BitVec 8) @ x1)"):
            self.assertEqual(hand.refuse(scalar(line)), "")

    def test_too_many_ways(self):
        ops = [op for i in range(7) for op in (("cbz", 1, 2, 1), ("addImm", 1, 0, 0, 1, 0))]
        self.refused("more than 64 ways", scalar(), *ops, RET)


@unittest.skipUnless(test_claim.READY and test_claim.CLAIM.is_file() and test_claim.test_elfwords.PACKAGES,
                     "build CertiFFI.Card.Entry.CallSafety.Claim first")
class ComparedTests(unittest.TestCase):
    """Acceptance compares the generated claim with the library's. A claim that says less, or asks more, is refused."""
    NS, _base = "Check", test_claim.ComparedTests._base
    lean, compile = test_claim.ComparedTests.lean, test_claim.ComparedTests.compile
    setUp, compare = test_claim.ComparedTests.setUp, test_claim.ComparedTests.compare

    def answer(self, change):
        made = test_premises.generate
        with mock.patch.object(test_premises, "generate", lambda *args, **more: {
                **(modules := made(*args, **more)), "Image": change(modules["Image"])}):
            line, = self.compare("by hand")
        return line

    def test_other_claims(self):
        low = "E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret →\n    ∃ n dst"
        for name, old, new in (
                ("hidden condition", low, "s.regs.gpr[1] ≠ 0 → " + low),
                ("another place", "g[0].toNat = y", "g[1].toNat = y"),
                ("any memory", "(fun _ => False) n s dst", "(fun _ => True) n s dst"),
                ("no return", "dst.regs._PC = E.ret ∧ Done s (f", "E.ret = E.ret ∧ Done s (f")):
            def change(text):
                self.assertEqual(text.count(old), 1, old)
                return text.replace(old, new)
            with self.subTest(name):
                self.assertRegex(self.answer(change), "^refused: ")

    def test_narrow_argument(self):
        """The claim gives the model the low bits of the register, and only these."""
        kind, header, ops = test_premises.SHAPES["by hand"]
        old = "(n : U @ x1)"
        self.assertEqual(header.count(old), 1)
        with mock.patch.dict(test_premises.SHAPES, {"by hand": (kind, header.replace(old, "(n : (BitVec 32) @ x1)"), ops)}):
            self.assertRegex(self.answer(lambda text: text), "^compared: NumberLoop, keeps x")
            low = "((s.regs.gpr[1]).extractLsb' 0 32)).toNat dst"

            def upper(text):
                self.assertGreaterEqual(text.count(low), 1)
                return text.replace(low, low.replace("0 32", "32 32"))
            self.assertRegex(self.answer(upper), "^refused: ")


if __name__ == "__main__":
    unittest.main()
