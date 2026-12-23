# SPDX-License-Identifier: Apache-2.0
"""Access checks use the incoming index even when the destination aliases it."""
import unittest
from ..compose_cases import listing
from .compose import compose, Gap
from .compose_listing import emit
from .loop_memory import effective


class RecordedMemory(unittest.TestCase):
    def test_word_index(self):
        for sf in (0, 1):
            for opt in (2, 3, 6, 7):
                for scale in (0, 1):
                    for rt in (2, 3, 4):
                        op = ("ldrReg", sf, 2, opt, scale, 4, rt)
                        rows = listing(op, ("ret", 30))
                        if op == ("ldrReg", 1, 2, 3, 1, 4, 3):
                            self.assertEqual(rows[0].word, 0xf8627883)
                        prog = compose(rows, inputs={2, 4})
                        step = prog.blocks[0].steps[0]
                        self.assertEqual((step.reads, step.writes), ({2, 4}, {rt}))
                        self.assertEqual(step.access, (4, 4 << sf, (rt,), None, None))
                        ix = f"2 {opt} {scale * (2+sf)}"
                        self.assertIn(f"regOffsetG {ix} (t).g", effective(rows[0], "t"))
                        source = emit(prog, "Offset")
                        self.assertIn(f"some (.extended {ix})", source)
                        self.assertIn("stepLdrRegTimed", source)
                        self.assertIn("ByteAccess.recordIndexed", source)
                        self.assertIn("span0", source)
                        self.assertIn("perm0", source)
                        with self.assertRaisesRegex(Gap, "unbound"):
                            compose(rows, inputs={4})

    def test_stur(self):
        for sf in (0, 1):
            for off in (-256, -1, 0, 255):
                rows = listing(("stur", sf, off, 3, 7), ("ret", 30))
                p = compose(rows, inputs={3, 7})
                step = p.blocks[0].steps[0]
                self.assertEqual((step.reads, step.writes), ({3, 7}, set()))
                self.assertEqual(step.access, (3, 4 << sf, (7,), off, None))
                source = emit(p, "Stur")
                self.assertIn("stepSturTimed", source)
                self.assertIn("WriteNormalOK", source)
                self.assertIn(f"BitVec.ofInt 64 ({off})", source)

    def test_pair_lanes_and_permissions(self):
        for sf in (0, 1):
            for off in (-64, 0, 63):
                for rn in (4, 31):
                    lane = 4 << sf
                    rows = listing(("ldp", sf, off, 3, rn, 5), ("stp", sf, off, 3, rn, 5),
                                   ("ret", 30))
                    prog = compose(rows, inputs={rn})
                    load, store = prog.blocks[0].steps[:2]
                    self.assertEqual(load.access, (rn, lane, (5, 3), off * lane, None))
                    self.assertEqual((load.reads, load.writes), ({rn}, {3, 5}))
                    self.assertEqual((store.reads, store.writes), ({3, 5, rn}, set()))
                    text = emit(prog, "Pairs")
                    self.assertIn(f"(size := {2*lane})", text)
                    self.assertIn(f"{2*lane} {lane})", text)
                    self.assertIn("WriteNormalOK", text)
                    self.assertIn("stack0" if rn == 31 else "perm0", text)
                    self.assertEqual("Sail.BitVec.zeroExtend" in text, sf == 0)
                    self.assertEqual(prog.arguments(prog.paths[0])[:2], ("lo0", "hi0"))

    def test_pair_writeback(self):
        p = compose(listing(("stpPre", 1, -2, 30, 31, 29), ("ldpPost", 1, 2, 30, 31, 29),
                            ("ret", 30)), inputs={29, 31})
        save, restore = p.blocks[0].steps[:2]
        self.assertEqual((save.writes, restore.writes), ({31}, {29, 30, 31}))
        self.assertEqual((save.access[3:], restore.access[3:]), ((-16, -16), (0, 16)))
        text = emit(p, "Frame")
        self.assertIn("ByteAccess.savePairTimed", text)
        self.assertIn("stepLdpPostFlagsTimed", text)
        self.assertIn("16 16)", text)
        self.assertIn("16 8)", text)
        for rn in (4, 31):
            p = compose(listing(("stpPost", 1, 2, 3, rn, 5), ("ret", 30)))
            self.assertEqual(p.blocks[0].steps[0].writes, {rn})
            self.assertIn("stepStpPostTimed", emit(p, "Post"))

    def test_pair_rejects_unproved_operands(self):
        for op in (("ldp", 1, 2, 7, 5, 7), ("ldp", 1, 2, 31, 4, 5),
                   ("stpPost", 1, 2, 5, 5, 7), ("ldpPre", 1, 2, 5, 31, 7),
                   ("ldpPost", 1, 2, 3, 4, 5), ("stpPre", 0, 2, 7, 31, 8)):
            with self.subTest(op=op), self.assertRaises(Gap):
                compose(listing(op, ("ret", 30)))
