# SPDX-License-Identifier: Apache-2.0
"""Support for linked certificates is independent of program symbol names."""
from dataclasses import replace
import unittest

from .linked import Function
from .test_transfer import listing
from .typed_spec import Interface
from .witnesses import emit_witnesses


def symbol(name, pc):
    words = (0xd65f03c0,)
    return Function(name, pc, words, listing(*words), (1,))


def show(functions, roles):
    return emit_witnesses({f.name: f for f in functions}, roles, "Example.Group", "Unit")


class WitnessTest(unittest.TestCase):
    def test_sparse_and_reordered(self):
        text = show([symbol("second", 260), symbol("first", 32)],
                    {"first": Interface(3, 3), "second": Interface(4, 2, 6)})
        self.assertIn("sites : List Nat := [32, 260]", text)
        self.assertIn("setIfInBounds 3 128", text)
        self.assertIn("setIfInBounds 4 264", text)
        self.assertIn("setIfInBounds 6 (BitVec.ofNat 64 n)", text)
        self.assertIn("pc + 4 ≤ 264", text)
        self.assertIn("readWord (d := args 1) 260 264 7", text)
        self.assertIn("initialAt (d := args) (i := 32)", text)
        self.assertIn("initialAt (d := args n) (i := 260)", text)
        self.assertIn("open _root_.Example.Group.Unit.second", text)
        self.assertEqual(text.count("concrete_run _root_.Unit.first.certified"), 1)
        self.assertEqual(text.count("concrete_run _root_.Unit.second.certified"), 2)

    def test_exact_costs(self):
        text = show([symbol("readOne", 12), symbol("copy", 4)],
                    {"copy": Interface(2, 2), "readOne": Interface(0, 0, 1)})
        for n, arg in enumerate(("[]", "[7]")):
            cost = f"(costFor {arg})"
            self.assertIn(f"Run machine {cost} (start {n}) dst", text)
            self.assertIn(f"Recorded accessPlan machine (dataScope (start {n}) {arg}) "
                          f"{cost} (start {n}) dst", text)
        self.assertIn("Run machine steps start dst", text)
        self.assertIn("Recorded accessPlan machine (fun _ => False) steps start dst", text)

    def test_endpoint(self):
        text = show([symbol("until", 256)], {"until": Interface(4, 2, 5, end=True)})
        self.assertIn("setIfInBounds 5 (BitVec.ofNat 64 (264 + 8 * n))", text)
        self.assertIn("readWord (d := args 1) 256 264 7", text)

    def test_width_bound_matrix(self):
        for width in (1, 2, 4, 8):
            for end in (False, True):
                with self.subTest(width=width, end=end):
                    role = Interface(5, 0, 3, end=end, width=width)
                    text = show([symbol("readValue", 80)], {"readValue": role})
                    bound = f"(256 + {width} * n)" if end else "n"
                    self.assertIn(f"setIfInBounds 3 (BitVec.ofNat 64 {bound})", text)
                    self.assertIn(f"List (BitVec {8 * width}) → BitVec 64", text)
                    self.assertIn(f"256 + {width} * 1 ≤ 2^55", text)
                    read = ("readWord (d := args 1) 80 256" if width == 8 else
                            f"readElement (d := args 1) 80 256 {width}")
                    self.assertIn(f"Platform.Linked.{read} 7 rfl", text)
                    self.assertEqual(text.count("theorem witnessed"), 2)

    def test_last_word(self):
        fn = symbol("edge", 4092)
        text = show([fn], {"edge": Interface(0, 0)})
        self.assertIn("sites : List Nat := [4092]", text)
        self.assertNotIn("readWord", text)
        with self.assertRaisesRegex(ValueError, "aligned word"):
            show([fn], {"edge": Interface(0, 0, 1)})
        text = show([replace(fn, pc=4084)], {"edge": Interface(0, 0, 1)})
        self.assertIn("pc + 4 ≤ 4088", text)

    def test_bad_extent(self):
        a = symbol("item", 24)
        roles = {"item": Interface(1, 1)}
        for pc in (-4, 2, 4096):
            with self.subTest(pc=pc), self.assertRaises(ValueError):
                show([replace(a, pc=pc)], roles)
        with self.assertRaisesRegex(ValueError, "overlapping"):
            show([a, symbol("other", 24)], {**roles, "other": Interface(1, 1)})

    def test_bad_listing(self):
        a = symbol("item", 32)
        for changes in (dict(words=()), dict(words=(2**32,)), dict(widths=()), dict(rows=())):
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                show([replace(a, **changes)], {"item": Interface(2, 2)})
        with self.assertRaisesRegex(ValueError, "symbols"):
            show([a], {"other": Interface(2, 2)})
        with self.assertRaisesRegex(ValueError, "symbols"):
            show([], {})
