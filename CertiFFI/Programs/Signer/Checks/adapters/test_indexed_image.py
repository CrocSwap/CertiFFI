# SPDX-License-Identifier: Apache-2.0
from unittest import TestCase
from walk_gen.function_spec import FunctionSpec
from .indexed_image import emit_stopped_image

SOURCE = """structure Image (E : Env) (root : BitVec 64) : Prop where
  good : E.Safe
  det : CodeDet E.code
  second : mapped E root unit Gen.Second.entry
    Gen.Second.count Gen.Second.words
  first : mapped E root unit Gen.First.entry Gen.First.count Gen.First.words
"""


class ImageTests(TestCase):
    def setUp(self):
        self.env, *self.ordinary = (FunctionSpec(n, (), 0, ()) for n in ("env", "first", "gap", "second"))

    def test_image_order_differs_from_plan(self):
        text = emit_stopped_image(self.env, self.ordinary, SOURCE)
        self.assertIn("Gen.Second.listing, List.get_mem Indexed.texts ⟨2,", text)
        self.assertIn("Gen.First.listing, List.get_mem Indexed.texts ⟨0,", text)
        self.assertLess(text.index("Gen.Second.listing"), text.index("Gen.First.listing"))
        self.assertEqual(text.count("mappedOfMember (stoppedWord hc hj a)"), 2)

    def test_no_dependency_substitution(self):
        for src in (SOURCE.replace("Second.words", "First.words"),
                    SOURCE.replace("Second", "Unknown"), SOURCE.replace("Second", "First")):
            with self.assertRaises(ValueError):
                emit_stopped_image(self.env, self.ordinary, src)
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            emit_stopped_image(self.env, [self.env, *self.ordinary], SOURCE)
