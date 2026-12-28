# SPDX-License-Identifier: Apache-2.0
from types import SimpleNamespace
import unittest

from . import local_dispatch
from .compose import Gap
from .test_local_values import program, loop, MASK, LOAD, STORE


def header(**kwargs):
    fields = dict(input=0, inputs=(0, 1), result=0, length=None, frame=16,
                  input_bits=(64, 64), result_bits=64, scalar_inputs={0: "x0", 1: "x1"})
    return SimpleNamespace(**(fields | kwargs))


class LocalDispatchTests(unittest.TestCase):
    def test_plan(self):
        rows, _ = program(*loop(), MASK, LOAD)
        self.assertTrue(local_dispatch.matches(rows))
        plan = local_dispatch.plan(rows, header())
        self.assertEqual(plan.skeleton.depth, 16)
        self.assertEqual(plan.skeleton.count, 2)
        self.assertEqual([p.cost for p in plan.paths], [2, 4, 8])

    def test_wrong_frame_or_header(self):
        rows, _ = program(*loop(), MASK, LOAD)
        for bad in [header(frame=0), header(frame=32), header(length=2), header(result=1),
                    header(inputs=(1, 0)), header(input_bits=(64, 32)), header(result_bits=32)]:
            with self.assertRaises(Gap):
                local_dispatch.plan(rows, bad)

    def test_frame_size_message(self):
        from . import certification
        rows, _ = program(*loop(), MASK, LOAD)
        for size in (0, 32):
            with self.assertRaisesRegex(Gap, f"uses 16 bytes below SP, the header says {size}. Write frame 16"):
                certification.plan(SimpleNamespace(rows=tuple(rows), calls=()), header(frame=size))

    def test_different_store(self):
        rows, _ = program(*loop((*STORE[:-1], 9)), MASK, LOAD)
        self.assertFalse(local_dispatch.matches(rows))
        with self.assertRaises(Gap):
            local_dispatch.plan(rows, header())

    def test_linked_reduction(self):
        from dataclasses import replace
        rows, _ = program(*loop(), MASK, LOAD)
        p = local_dispatch.plan(rows, header())
        source = local_dispatch.reduction(rows, header(), p)
        for part in ("(img : Image)", "path2.finish", "Versions.Effect",
                     "stackScope s", "def scalarValue", "theorem prove"):
            self.assertIn(part, source)
        self.assertNotIn("def stackScope", source)
        self.assertNotIn("img : BitVec 64", source)
        with self.assertRaisesRegex(Gap, "stale"):
            local_dispatch.reduction(rows, header(), replace(p, paths=()))

    def test_stored_register(self):
        # Storing the counter makes the two slots differ, so the result reads x0.
        for reg, value, result in ((1, "fun _ => x1", "x1"),
                                   (2, "fun i => BitVec.ofNat 64 i", "x0 &&& 1#64")):
            rows, _ = program(*loop((*STORE[:-1], reg)), MASK, LOAD)
            source = local_dispatch.reduction(rows, header(), local_dispatch.plan(rows, header()))
            self.assertIn(f"def stored (x1 : BitVec 64) : Nat → BitVec 64 := {value}\n", source)
            self.assertIn(f"def scalarValue (x0 x1 : BitVec 64) : BitVec 64 := {result}\n", source)
            self.assertIn(f"storeData 64 {reg} (IsaWitness.Release.Export.KitL1.onGpr t.g)", source)
            for name in ("STORE", "MASK_EQ", "RESULT", "PICKED"):
                self.assertNotIn(name, source)

    def test_frame_through_generator(self):
        from unittest.mock import patch
        from . import certification, linked
        rows, _ = program(*loop(), MASK, LOAD)
        fn = linked.Function("lookup", 0x2000, tuple(r.word for r in rows),
                             tuple(rows), tuple(a[1] if (a := linked.memory(r)) else 1
                                                for r in rows))
        text = """abbrev U := BitVec 64
def model (_x v : U) := v
layout Text from image using AAPCS64
certify Text.lookup (x : U @ x0) (v : U @ x1) returns x0 frame 16 keeps abi
  models model"""
        with patch.object(linked, "load_image", return_value={"lookup": fn}):
            mods = certification.generate(None, text, "Example", author_module="Example.Author")
        self.assertIn("stepIndexedLoadTimed", mods["Paths"])
        self.assertIn("abbrev stackScope", mods["Image"])
        # The common frame contract, with X3 onward unchanged.
        self.assertIn("abbrev bottom", mods["Image"])
        self.assertIn("3 ≤ j → g[j] = s.regs.gpr[j]", mods["Image"])
        self.assertIn("Recorded plan E (stackScope s)", mods["Image"])
        self.assertIn("stackByteGrant stackEntry", mods["Cases"])
        # One run for each index.
        for case, args in (("scalarCase", "model 128 129"), ("oddCase", "model 129 130")):
            _, body = mods["Cases"].split(f"namespace {case}\n")
            self.assertIn(args, body.split(f"end {case}\n")[0])
        self.assertEqual(mods["Cases"].count("theorem machineSafe"), 1)
