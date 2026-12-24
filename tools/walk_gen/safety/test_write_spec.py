# SPDX-License-Identifier: Apache-2.0
import re
import unittest
from unittest.mock import patch

from ..compose_cases import copy, fill, listing
from . import certification, linked, matrix
from .compose import ENCODINGS
from .map_spec import interfaces as written
from .write_spec import fixed, form, overlapping


FILL = """layout Demo from image using AAPCS64
certify Demo.paint (dst : woArray U8 @ x4 length x7) (v : U8 @ x3)
  returns ptr dst @ x4 frame 0 keeps abi
  models paint
"""
COPY = """layout Demo from image using AAPCS64
certify Demo.move (dst : woArray (BitVec 8) @ x7 length x3) (src : roArray BitVec 8 @ x6 length x3)
  returns ptr dst @ x7 disjoint dst src frame 0 keeps abi
  models move
"""


class WriteHeaders(unittest.TestCase):
    def test_matrix(self):
        for text in (COPY, FILL):
            first, layout, name, array = matrix.author(text, "Group", 1)
            self.assertTrue(array)
            self.assertIn(text, first)
            self.assertNotIn("scalarValue", first)
            self.assertIn("first | rfl", first)
            second = matrix.author(text + "  by rfl", "Group", 2)[0]
            self.assertTrue(second.endswith("by rfl"))
            self.assertNotIn("all_goals", second)
            self.assertRaises(ValueError, matrix.author, text, "Group", 2)
            self.assertRaises(ValueError, matrix.author, text + " by rfl", "Group", 1)
        self.assertRaises(ValueError, matrix.author, COPY.replace("disjoint dst src", ""), "Group", 1)
        self.assertRaises(ValueError, matrix.author, FILL.replace("dst @ x4", "dst @ x5"), "Group", 1)

    def test_namespaced_author(self):
        rows = listing(*copy(), encodings=ENCODINGS)
        fn = linked.Function("move", 4092, tuple(r.word for r in rows), rows, (1,) * len(rows))
        with patch.object(linked, "load_image", return_value={"move": fn}):
            base = certification.generate(None, COPY, "Group")
            full = certification.generate(None, COPY, "Group", author_module="Owner.Author",
                                          author_namespace="Owner.Inner")
            self.assertEqual(set(base), {"Paths", "Image"})
            self.assertEqual(base, {k: full[k] for k in base})
            self.assertEqual(full["Witnesses"].count(
                "concrete_run _root_.Owner.Inner.Demo.move.certified"), 2)
            # Only the last theorems see the author's file, and they use full names.
            self.assertNotIn("Owner", full["Cases"])
            last = full["Witnesses"].split("import Owner.Author\n")[1]
            self.assertEqual(set(re.findall(r"[\w.]+", last)) - {"theorem"} - {
                n for n in re.findall(r"[\w.]+", last) if n.startswith("_root_.")}, set())
            with self.assertRaises(ValueError):
                certification.generate(None, COPY, "Group", author_module="Owner.Author",
                                       author_namespace="Owner..Inner")

    def test_fixed32(self):
        source = """layout Demo from image using AAPCS64
certify Demo.update (dst : rwArray U32 @ x6 fixed 4)
  returns void frame 0 keeps abi
  models update
"""
        from .test_fixed_fold import pairs
        from .transfer import memory

        self.assertIn("Demo.update.FixedLoop.lane", matrix.author(source, "Stage", 1)[0])
        self.assertNotIn("FixedLoop.lane", matrix.author(source + " by rfl", "Stage", 2)[0])
        abi = fixed(source)[1]["update"]
        rows = listing(*pairs(6), ("ret", 30), encodings=ENCODINGS)
        widths = tuple(m[1] if (m := memory(row)) else 1 for row in rows)
        fn = linked.Function("update", 0x80001ffc, tuple(r.word for r in rows), rows, widths)
        with patch.object(linked, "load_image", return_value={"update": fn}):
            modules = certification.generate(None, source, "Stage", author_module="Stage.Author")
        self.assertIn("FixedLoop.model xs = f xs", modules["Image"])
        self.assertIn("setIfInBounds 6 4096", modules["Cases"])
        self.assertIn("req : FixedLoop.Request := [1, 2, 3, 4]", modules["Cases"])
        self.assertEqual(modules["Witnesses"].count(".witnessed :"), 1)
        self.assertEqual(abi.lean_abi, "⟨[.rw 32 6 (.fixed 4)], .void, .single, 0⟩")
        for old, new in (("rwArray", "woArray"), ("fixed 4", "length x1"),
                         ("fixed 4", "fixed 5"), ("x6", "x8"), ("U32", "U"),
                         ("void", "ptr dst @ x6"), ("frame 0", "frame 16")):
            with self.subTest(old=old, new=new), self.assertRaises(ValueError):
                fixed(source.replace(old, new))

    def test_overlap32(self):
        text = """layout Demo from image using AAPCS64
certify Demo.add (dst : rwArray U32 @ x0 length x2) (src : roArray (BitVec 32) @ x1 length x2)
  returns void overlap dst src frame 0 keeps abi
  models addForward
"""
        from .test_add_fold import Arrays, forward
        from .transfer import memory

        self.assertIn("StoreLoop.forward32", matrix.author(text, "Stage", 1)[0])
        self.assertNotIn("StoreLoop.forward32", matrix.author(text + " by rfl", "Stage", 2)[0])
        abi = overlapping(text)[1]["add"]
        rows = listing(*forward(Arrays(0, 1, 2)), encodings=ENCODINGS)
        widths = tuple(m[1] if (m := memory(row)) else 1 for row in rows)
        fn = linked.Function("add", 0x80001ffc, tuple(r.word for r in rows), rows, widths)
        with patch.object(linked, "load_image", return_value={"add": fn}):
            modules = certification.generate(None, text, "Stage", author_module="Stage.Author")
        self.assertIn("StoreLoop.selectors", modules["Image"])
        self.assertIn("StoreLoop.forward32 req selectors = [3, 6, 10]", modules["Cases"])
        self.assertIn("[.inl 1, .inr ⟨0, by decide⟩, .inr ⟨1, by decide⟩]", modules["Cases"])
        self.assertEqual(modules["Witnesses"].count(".witnessed :"), 3)
        self.assertEqual(abi.lean_abi, "⟨[.rw 32 0 (.length 2), .ro 32 1 (.length 2)], "
                         ".void, .overlap 0 1, 0⟩")
        self.assertEqual(form(text), "overlap")
        with self.assertRaises(ValueError):
            written(text)
        for old, new in (("rwArray", "woArray"), ("roArray", "rwArray"),
                         ("roArray ", ""), ("x1 length x2", "x1 length x3"), ("x1", "x0"),
                         ("U32", "U8"), ("BitVec 32", "BitVec 64"), ("overlap", "disjoint"),
                         ("dst src", "src dst"), ("void", "x0"), ("length x2", "fixed 2")):
            with self.subTest(old=old, new=new), self.assertRaises(ValueError):
                overlapping(text.replace(old, new))

    def test_typed_client(self):
        for text, ops, name, idx in [(FILL, fill(), "paint", 4), (COPY, copy(), "move", 7)]:
            rows = listing(*ops, encodings=ENCODINGS)
            fn = linked.Function(name, 0x80001ffc, tuple(r.word for r in rows), rows, (1,) * len(rows))
            with patch.object(linked, "load_image", return_value={name: fn}):
                result = certification.generate(None, text, "Group", author_module="Group.Author")
            abi = written(text)[1][name]
            self.assertIn(f"def abi : Certify.MapShape := {abi.lean_abi}", result["Image"])
            self.assertIn(".LoopJoin", result["Paths"])
            self.assertIn(f".ptr 0 {idx}", result["Image"])
            self.assertIn("emptyCase", result["Cases"])
            self.assertIn("twoCase", result["Cases"])
            self.assertIn("PlatformOutput", result["Cases"])

    def test_countdown_branch_import(self):
        rows = listing(("andImm", 0, 0, 0, 7, 3, 3), ("cbz", 1, 4, 7),
                       ("subImm", 1, 7, 7, 1, 0), ("strbReg", 7, 3, 0, 4, 3),
                       ("cbnz", 1, -2, 7), ("ret", 30), encodings=ENCODINGS)
        fn = linked.Function("paint", 80, tuple(r.word for r in rows), rows, (1,) * len(rows))
        with patch.object(linked, "load_image", return_value={"paint": fn}):
            paths = certification.generate(None, FILL, "Stage")["Paths"]
        self.assertIn("stepCbnzTimed", paths)
        self.assertIn("public import CertiFFI.Card.Walk.OpStepBranch", paths)

    def test_unknown_live_in(self):
        rows = listing(("orr", 1, 0, 15, 0, 31, 14), *fill(), encodings=ENCODINGS)
        fn = linked.Function("paint", 64, tuple(r.word for r in rows), rows, (1,) * len(rows))
        with patch.object(linked, "load_image", return_value={"paint": fn}):
            with self.assertRaisesRegex(certification.Gap, "unbound registers"):
                certification.generate(None, FILL, "Group", author_module="Group.Author")

    def test_invalid_declarations(self):
        for text in (FILL.replace("x4 length", "x3 length"), FILL.replace("x7", "x8"),
                     FILL.replace("U8", "U7"),
                     FILL.replace("(v :", "(dst :"), FILL.replace("ptr dst", "ptr v"),
                     FILL.replace("@ x4 frame", "@ x3 frame"), FILL.replace("x3)", "x3 length x7)"),
                     COPY.replace("x6 length x3", "x6 length x4"),
                     COPY.replace("disjoint dst src", ""), COPY.replace("disjoint", "overlap"),
                     COPY.replace("disjoint dst src", "disjoint src dst"),
                     COPY.replace("frame 0", "frame 32"), COPY.replace("models move", "-- models move")):
            with self.subTest(text=text), self.assertRaises(ValueError):
                written(text)
