# SPDX-License-Identifier: Apache-2.0
from types import SimpleNamespace
import unittest

from .ct0_alignments import alignments
from .ct0_widths import width
from .encodings import Row


def load(base, sf=0):
    return Row(0, "ldrPost", (sf, 4, base, 3), "", ())


class AlignmentTests(unittest.TestCase):
    def test_only_streams(self):
        symbol = "ct_sha256_compress"
        rows = (load(17), load(1), load(16), load(1, 1))
        kernel = SimpleNamespace(rows={symbol: rows, "other": rows})
        self.assertEqual(alignments(kernel), {(symbol, 1): 1, (symbol, 2): 1})

    def test_pair_inputs(self):
        symbol = "ct_sc_from_bytes"
        rows = tuple(Row(0, "ldp", (sf, 0, 4, base, 3), "", ())
                     for sf, base in ((1, 1), (0, 1), (1, 31), (1, 1)))
        overrides = alignments(SimpleNamespace(rows={symbol: rows}))
        self.assertEqual([width(r, overrides.get((symbol, i)))
                          for i, r in enumerate(rows)], [1, 8, 8, 1])

    def test_changed_listing(self):
        for rows in ((load(1),), (load(1), load(16), load(16))):
            with self.assertRaises(ValueError):
                alignments(SimpleNamespace(rows={"ct_sha256_compress": rows}))
