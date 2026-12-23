# SPDX-License-Identifier: Apache-2.0
"""Logical immediates, bitfields and extract in recorded paths."""
import unittest

from ..compose_cases import listing
from .compose import Gap, compose

LOGICAL = ("andImm", "orrImm", "eorImm")
BITFIELD = ("bfm", "sbfm", "ubfm")
RET = ("ret", 30)


class MaskSteps(unittest.TestCase):
    def test_read_write_and_record(self):
        for tag in (*LOGICAL, *BITFIELD, "extr"):
            for sf in (0, 1):
                with self.subTest(tag=tag, sf=sf):
                    p = compose(listing((tag, sf, sf, 4, 7, 3, 5), RET))
                    step = p.blocks[0].steps[0]
                    reads = {"bfm": {3, 5}, "extr": {3, 4}}.get(tag, {3})
                    self.assertEqual(step.reads, reads)
                    self.assertEqual(step.writes, {5})
                    self.assertFalse(step.flags_in or step.flags_out or step.access)
                    text = p.render(p.paths[0], finish=True)
                    self.assertIn("step" + tag[0].upper() + tag[1:] + "Timed", text)
                    self.assertIn("Recorded.noData", text)
                    self.assertIn("Finish.atRet", text)

    def test_live_ins(self):
        with self.assertRaisesRegex(Gap, "unbound registers"):
            compose(listing(("bfm", 1, 1, 4, 7, 3, 5), RET), inputs={3: "src"})
        for tag in (*LOGICAL, *BITFIELD, "extr"):
            rd = 4 if tag in LOGICAL else 31
            p = compose(listing((tag, 1, 1, 31, 7, 31, rd), RET), inputs={})
            self.assertEqual(p.writes, {4} if rd == 4 else set())

    def test_reserved_and_unsupported(self):
        for tag in LOGICAL:
            for fields in ((1, 1, 0, 63, 2, 3), (0, 1, 0, 0, 2, 3), (1, 1, 0, 0, 2, 31)):
                with self.subTest(tag=tag, fields=fields), self.assertRaises(Gap):
                    compose(listing((tag, *fields), RET))
        for tag in (*BITFIELD, "extr"):
            for fields in ((0, 1, 0, 0, 2, 3), (1, 0, 0, 0, 2, 3), (0, 0, 0, 32, 2, 3)):
                with self.subTest(tag=tag, fields=fields), self.assertRaises(Gap):
                    compose(listing((tag, *fields), RET))
        for tag in BITFIELD:
            with self.assertRaises(Gap):
                compose(listing((tag, 0, 0, 32, 0, 2, 3), RET))
            compose(listing((tag, 1, 1, 63, 63, 2, 3), RET))

    def test_repeated_logical_masks(self):
        # The low bits of imms cannot all be set at the chosen element size.
        # High bits of immr are ignored for repeated sub-word elements.
        for tag in LOGICAL:
            for sf in (0, 1):
                for size in (2, 4, 8, 16, 32):
                    prefix = (-2 * size) & 63
                    valid = (tag, sf, 0, 63, prefix + size - 2, 31, 5)
                    reserved = (tag, sf, 0, 63, prefix + size - 1, 31, 5)
                    with self.subTest(tag=tag, sf=sf, size=size):
                        compose(listing(valid, RET), inputs={})
                        with self.assertRaisesRegex(Gap, "reserved logical"):
                            compose(listing(reserved, RET))

    def test_field_limits_and_live_inputs(self):
        for tag in (*BITFIELD, "extr"):
            for sf, last in ((0, 31), (1, 63)):
                with self.subTest(tag=tag, sf=sf):
                    # EXTR puts Rm in the field used by immr on bitfield forms.
                    third = 2 if tag == "extr" else last
                    rows = listing((tag, sf, sf, third, last, 3, 4), RET)
                    reads = {"extr": {2, 3}, "bfm": {3, 4}}.get(tag, {3})
                    compose(rows, inputs=reads)
                    for missing in reads:
                        with self.assertRaisesRegex(Gap, "unbound registers"):
                            compose(rows, inputs=reads - {missing})
