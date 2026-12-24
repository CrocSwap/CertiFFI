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


def framed(role, size):
    object.__setattr__(role, "frame", size)
    return role


class WitnessTest(unittest.TestCase):
    def test_framed_scalar(self):
        text = show([symbol("spill", 0x2000)], {"spill": framed(Interface(0, 0), 16)})
        self.assertIn("(List.range' 1 1)", text)
        self.assertIn("mapping.outputOK 8176 16", text)
        self.assertIn("abbrev machine := Platform.Linked.outputEnv page sites stopPC 8176 16", text)
        self.assertIn("setIfInBounds 30 stopPC, 0x2000, false, 2#2⟩", text)
        self.assertIn("entered stackByteGrant stackEntry stopLow rfl", text)
        self.assertIn("loadedHere machineSafe", text)
        self.assertIn("Recorded accessPlan machine (stackScope start) steps start dst", text)
        self.assertNotIn("imageEnv", text)
        self.assertEqual(text.count("def mapping"), 1)

    def test_framed_array_rejected(self):
        with self.assertRaisesRegex(ValueError, "walk: no array contract"):
            show([symbol("walk", 4096)], {"walk": framed(Interface(0, 0, 1), 32)})

    def test_frameless_array_beside_a_frame(self):
        text = show([symbol("walk", 4096), symbol("spill", 0x2000)],
                    {"walk": Interface(0, 0, 1), "spill": framed(Interface(0, 0), 16)})
        self.assertIn("outputEnv page sites stopPC 20480 0", text)
        self.assertIn("(entered 1) oneInput stopLow rfl", text)
        self.assertEqual(text.count("0x5000, false, 2#2⟩"), 2)

    def test_mixed_frames_share_one_stack(self):
        text = show([symbol("plain", 32), symbol("small", 64), symbol("deep", 96)],
                    {"plain": Interface(0, 0), "small": framed(Interface(0, 0), 16),
                     "deep": framed(Interface(0, 0), 48)})
        self.assertEqual(text.count("theorem stackWritable"), 1)
        self.assertIn("mapping.outputOK 8144 48", text)
        for base, size in ((8192, 0), (8176, 16), (8144, 48)):
            self.assertIn(f"outputEnv page sites stopPC {base} {size}", text)
        self.assertEqual(text.count("theorem stackByteGrant"), 2)
        self.assertEqual(text.count("Recorded accessPlan machine (fun _ => False)"), 1)
        self.assertEqual(text.count("setIfInBounds 30 stopPC, 0x2000, false, 2#2⟩"), 3)

    def test_sparse_and_reordered(self):
        text = show([symbol("second", 260), symbol("first", 32)],
                    {"first": Interface(3, 3), "second": Interface(4, 2, 6)})
        self.assertIn("sites : List Nat := [32, 260]", text)
        self.assertIn("setIfInBounds 3 128", text)
        self.assertIn("setIfInBounds 4 264", text)
        self.assertIn("setIfInBounds 6 (BitVec.ofNat 64 n)", text)
        self.assertIn("pc + 4 ≤ 264", text)
        self.assertIn("readWord (d := args 1) mapping 260 264 7", text)
        self.assertIn("initialAt (d := args) (i := 32)", text)
        self.assertIn("initialAt (d := args n) (i := 260)", text)
        self.assertIn("open _root_.Example.Group.Unit.second", text)
        self.assertEqual(text.count("concrete_run _root_.Unit.first.certified"), 1)
        self.assertEqual(text.count("concrete_run _root_.Unit.second.certified"), 2)

    def test_scalar_examples(self):
        role = Interface(4, 0, extra_inputs=(0, 1), input_bits=(8, 64, 32), result_bits=32)
        text = show([symbol("mix", 12)], {"mix": role})
        self.assertIn(f"setIfInBounds 4 {2**63 + 128}", text)
        self.assertIn("setIfInBounds 0 129", text)
        self.assertIn(f"setIfInBounds 1 {2**63 + 130}", text)
        self.assertIn("model : BitVec 8 → BitVec 64 → BitVec 32 → BitVec 32", text)
        self.assertIn("Done start (model 128 129 130) dst", text)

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
        self.assertIn("readWord (d := args 1) mapping 256 264 7", text)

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
                    read = ("readWord (d := args 1) mapping 80 256" if width == 8 else
                            f"readElement (d := args 1) mapping 80 256 {width}")
                    self.assertIn(f"Platform.Linked.{read} 7 rfl", text)
                    self.assertEqual(text.count("theorem witnessed"), 2)

    def test_last_word(self):
        fn = symbol("edge", 4092)
        text = show([fn], {"edge": Interface(0, 0)})
        self.assertIn("sites : List Nat := [4092]", text)
        self.assertNotIn("readWord", text)
        for pc in (4092, 4096, 0x80000000, 2**48 - 4):
            text = show([replace(fn, pc=pc)], {"edge": Interface(0, 0, 1)})
            self.assertIn(f"sites : List Nat := [{pc}]", text)
            self.assertIn("Platform.Linked.mapping sites 256", text)
            self.assertIn("256 + 8 ≤ pc", text)
            self.assertIn(f"@Platform.Linked.state (args n) mapping {pc}#64", text)

    def test_cross_page_and_return_collision(self):
        words = (0x91000400, 0xd65f03c0)
        fn = Function("cross", 0x2ffc, words, listing(*words), (1, 1))
        text = show([fn], {"cross": Interface(0, 0)})
        self.assertIn("sites : List Nat := [12284, 12288]", text)
        self.assertIn("stopPC := 0x3008#64", text)
        self.assertIn("setIfInBounds 30 stopPC", text)
        self.assertIn("Platform.Linked.valid mapping page sites stopPC", text)
        with self.assertRaisesRegex(ValueError, "cross.*48-bit"):
            show([replace(fn, pc=2**48 - 4)], {"cross": Interface(0, 0)})

    def test_bad_extent(self):
        a = symbol("item", 24)
        roles = {"item": Interface(1, 1)}
        for pc in (-4, 2, 2**48):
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
