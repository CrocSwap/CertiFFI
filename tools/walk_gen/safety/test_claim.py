# SPDX-License-Identifier: Apache-2.0
"""The generated claim of a scalar function against the definition of the library."""
import json
import unittest

from . import linked, test_accept, test_elfwords, typed_spec
from .matrix import ACCEPT, decision
from .test_accept import BUILT, HEAD, ONE, READY, cert, rendered

CLAIM = BUILT / "CertiFFI/Card/Entry/CallSafety/Claim.olean"
AT, RET = 0x80000200, 0xD65F03C0
EXACT = (0x91000400, RET)                 # add x0, x0, #1
SCALAR = (0x91000401, 0x91000020, RET)    # add x1, x0, #1; add x0, x1, #0
OPENS = """open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
"""


@unittest.skipUnless(READY and CLAIM.is_file() and test_elfwords.PACKAGES,
                     "build CertiFFI.Card.Entry.CallSafety.Claim first")
class ClaimTests(unittest.TestCase):
    """The claim is the generator's text. Its proof is an axiom, so a right claim is refused for that alone."""
    NS, _base = "Stand", test_accept.AcceptTests
    lean, compile = _base.lean, _base.compile
    setUp = test_elfwords.CodeTests.setUp

    def answer(self, words, change=lambda text: text, bits=(64,), result=64):
        fn = linked._function("bump", AT, words, ())
        abi = typed_spec.Interface(0, 0)
        self.compile("Gen.Paths", "import CertiFFI.Card.Entry.CallSafety.LayoutPlan\n"
                     "import CertiFFI.Card.Entry.CallSafety.Return\nimport CertiFFI.Card.Entry.CallSafety.Certify\n"
                     "\nnoncomputable section\n" + linked.emit_image({"bump": fn}, self.NS, "Demo") + "\nend\n")
        spec = change(typed_spec.emit_common() + "\n" + typed_spec.emit(fn.rows, abi))
        self.compile("Gen.Image", f"import {self.NS}.Gen.Paths\nnoncomputable section\n"
                     f"namespace {self.NS}.Demo.bump\n{OPENS}{spec}\n"
                     "def scalarValue (x : BitVec 64) : BitVec 64 := x + 1#64\n"
                     "axiom prove (img : Image) (shape : Certify.Shape) (f : BitVec 64 → BitVec 64)\n"
                     "    (fit : shape = abi) (value : ∀ x, scalarValue x = f x) : Spec img shape f\n"
                     f"end {self.NS}.Demo.bump\nend\n")
        self.compile("Author", rendered(HEAD + ONE + cert("plusOne"), self.NS))
        self.compile("Gen.Witnesses", f"import {self.NS}.Author\n")
        request = dict(symbol="bump", model="plusOne", shape=["BoundShape.mk", False, 0, ["none"], 0, 0], cases=[], interrupted=False,
                       code=[AT, words], scalar=dict(bits=bits, result=result, reaches=[]))
        return decision(self.lean("--run", str(ACCEPT), "accept", self.NS, "Demo", json.dumps([request])).stdout)

    def refused(self, reason, *args, **kw):
        with self.assertRaisesRegex(ValueError, reason):
            self.answer(*args, **kw)

    def test_right_claims(self):
        for words in (EXACT, SCALAR):
            with self.subTest(len(words)):
                self.refused("depend on axiom .*prove", words)

    def test_other_claims(self):
        def replaced(old, new):
            def change(text):
                self.assertEqual(text.count(old), 1, old)
                return text.replace(old, new)
            return change
        for name, old, new in (
                ("value not stated", " ∧ g[0] = acc\n", " ∧ acc = acc\n"),
                ("registers not kept", "2 ≤ j →", "19 ≤ j →"),
                ("other argument", "f s.regs.gpr[0]", "f s.regs.gpr[1]"),
                ("premise added", "    E.ret.toNat < 2^55 →", "    s.regs.gpr[1] = 0 → E.ret.toNat < 2^55 →"),
                ("return not stated", "dst.regs._PC = E.ret ∧", "E.ret = E.ret ∧"),
                ("any data access", "(fun _ => False)", "(fun _ => True)"),
                ("empty claim", "Loaded img plan E →", "False → Loaded img plan E →")):
            with self.subTest(name):
                self.refused("is not the scalar claim", SCALAR, replaced(old, new))
        self.refused("is not the scalar claim", SCALAR, bits=(32,))


if __name__ == "__main__":
    unittest.main()
