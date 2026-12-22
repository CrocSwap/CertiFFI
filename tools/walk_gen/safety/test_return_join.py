# SPDX-License-Identifier: Apache-2.0
import unittest
from dataclasses import replace

from .return_join import Edge, probe_rows


class ReturnJoinTests(unittest.TestCase):
    def setUp(self):
        self.edge = Edge(3, 1, 0x2000, 0x97ffffff, 0x2000, 0x2008)

    def test_signed_displacements(self):
        self.edge.probe()
        replace(self.edge, instruction=0x94000002, target=0x200c).probe()
        replace(self.edge, instruction=0x96000000,
                target=(0x2004 - 2**27) % 2**64).probe()

    def test_shifted_target(self):
        self.assertEqual(replace(self.edge, target=0x2004).failure(),
                         ("target", 0x2000, 0x2004))

    def test_shifted_return(self):
        self.assertEqual(replace(self.edge, lr=0x200c).failure(), ("lr", 0x2008, 0x200c))

    def test_requires_clean_control(self):
        with self.assertRaisesRegex(ValueError, "bad control"):
            replace(self.edge, lr=0).probe()
        with self.assertRaisesRegex(ValueError, "expected direct BL"):
            replace(self.edge, instruction=0xd65f03c0).probe()

    def test_census(self):
        fs = [dict(va=0x1000, words=[0x94000002, 0xd65f03c0]),
              dict(va=0x1008, words=[0xd65f03c0])]
        rows = {(0, 0): 1}
        self.assertEqual(probe_rows(fs, rows, rows), 1)
        with self.assertRaisesRegex(ValueError, "missing caller continuation"):
            probe_rows(fs, rows, [(0, 1)])
        with self.assertRaisesRegex(ValueError, "no selected"):
            probe_rows(fs, rows, [])

    def test_bad_ids(self):
        fs = [dict(va=0x1000, words=[0x94000000, 0xd65f03c0])]
        with self.assertRaisesRegex(ValueError, "unknown caller"):
            probe_rows(fs, {(-1, 0): 0}, [(-1, 0)])
        for rows in ({}, {(0, 0): -1}, {(0, 0): 1}):
            with self.assertRaisesRegex(ValueError, "unknown callee"):
                probe_rows(fs, rows, [(0, 0)])
