# SPDX-License-Identifier: Apache-2.0
"""Acceptance of a function that reads a struct, with whole certificates and without an axiom. The generator writes none of
the wrong modules and requests below. Acceptance must see them by itself."""
import json
import re
import unittest
from unittest import mock

from . import certification, linked, test_accept, test_elfwords, test_premises
from .matrix import ACCEPT, claim_request, decision, declared_shape, form, interfaces_for
from .test_accept import BUILT, READY, rendered

LEN = ("abbrev U32 := BitVec 32\n{}"
       "def lenOf : Option Token → U32\n  | some t => t.len\n  | none => 0\n")


@unittest.skipUnless(READY and (BUILT / "CertiFFI/Card/Entry/CallSafety/StructCertify.olean").is_file() and test_elfwords.PACKAGES,
                     "build CertiFFI.Card.Entry.CallSafety.StructCertify first")
class StructAcceptTests(unittest.TestCase):
    NS, _base = "Check", test_accept.AcceptTests
    lean, compile = _base.lean, _base.compile
    setUp = test_elfwords.CodeTests.setUp

    def answer(self, change=lambda modules, asked: None):
        _, header, ops = test_premises.SHAPES["struct"]
        # The layout line declares the struct, so the model follows it.
        layout, line = (test_premises.HEAD + header).split("certify ")
        text = LEN.format(layout) + "certify " + line.replace("models f", "models lenOf")
        rows = test_premises.listing(*ops, encodings=test_premises.ENCODINGS)
        fn = linked._function("f", 0x80001000, tuple(row.word for row in rows), ())
        with mock.patch.object(linked, "load_image", return_value={"f": fn}):
            modules = certification.generate(None, text, self.NS, author_module=self.NS + ".Author")
        modules["Author"] = rendered(text, self.NS)
        _, interfaces = interfaces_for(text, form(text))
        asked = dict(symbol="f", model="lenOf", shape=declared_shape(interfaces["f"]), interrupted=False,
                     code=[0x80001000, [r.word for r in rows]], widths=claim_request(form(text), interfaces, ["f"])[1]["f"],
                     cases=re.findall(r"^theorem \S+\.f\.(\w+)\.witnessed", modules["Witnesses"], re.M))
        self.assertEqual(asked["cases"], ["structCase", "nullCase1"])
        change(modules, asked)
        for module in ("Paths", "Image", "Author", "Cases", "Witnesses"):
            self.compile(module if module == "Author" else "Gen." + module, modules[module])
        return decision(self.lean("--run", str(ACCEPT), "accept", self.NS, "Demo", json.dumps([asked])).stdout)

    def test_honest(self):
        """Also with the pointer 0, where no struct is there."""
        accepted = self.answer()
        self.assertEqual([c.split(",")[0] for c in accepted["claims"]], ["f: ReadsBlocks"])
        self.assertEqual(len(accepted["theorems"]), 3)

    def test_example_that_states_nothing(self):
        """`satisfiable` is compared separately and stays true."""
        def silent(modules, asked):
            modules["Cases"], n = re.subn(r"(def Result [^\n]* : Prop :=)\n.*?\n\n(theorem concrete_run .*?Result h :=)\s(.*?)\n\n",
                                          r"\1 True\n\n\2\n  have := \3\n  trivial\n\n", modules["Cases"], flags=re.S)
            self.assertEqual(n, 2)
        with self.assertRaisesRegex(ValueError, "does not state what the certificate says of its call"):
            self.answer(silent)

    def test_struct_without_a_field(self):
        """`Claim.headerSound` of the library lets it pass."""
        def empty(modules, asked):
            text = json.dumps(asked["shape"])
            bare = re.sub(r'\["list", "StructField", .*?\]\](?=, 0, true)', '["list", "StructField"]', text)
            self.assertNotEqual(bare, text)
            asked["shape"] = json.loads(bare)
        with self.assertRaisesRegex(ValueError, "struct Token has no field"):
            self.answer(empty)


if __name__ == "__main__":
    unittest.main()
