# SPDX-License-Identifier: Apache-2.0
import unittest

from .omit import descendants, emit_omit


class OmitTests(unittest.TestCase):
    def setUp(self):
        self.fs = [dict(va=0x10, words=[0x94000004, 0xd65f03c0]),
                   dict(va=0x20, words=[0x97fffffd, 0xd65f03c0]),
                   dict(va=0x14, words=[0xd65f03c0])]
        self.edges = {(0, 0): 1, (1, 0): 2}

    def test_transitive_resume_collision(self):
        with self.assertRaisesRegex(ValueError, "0/0: resume inside listing 2"):
            descendants(self.fs, self.edges, self.edges)

    def test_descendant_inventory(self):
        for edges in (self.edges, {(0, 0): 1}):
            with self.assertRaisesRegex(ValueError, "missing descendant calls"):
                descendants(self.fs, [(0, 0)], edges)

    def test_half_open_and_shared(self):
        self.fs[2]["va"] = 0x0c
        self.fs[2]["words"].append(0xd65f03c0)
        self.fs[1]["words"][0] = 0x97fffffb
        self.fs.append(dict(va=0x30, words=[0x97fffffc, 0xd65f03c0]))
        self.edges[3, 0] = 1
        self.assertEqual(descendants(self.fs, self.edges, self.edges),
                         {(0, 0): (1, 2), (1, 0): (2,), (3, 0): (1, 2)})

    def test_recursive_call(self):
        self.fs[1]["words"][0] = 0x97fffffc
        self.edges[1, 0] = 0
        with self.assertRaisesRegex(ValueError, "resume inside listing 0"):
            descendants(self.fs, self.edges, self.edges)

    def test_nested_plan(self):
        proof = emit_omit(4, 3, 2, args="(h : A)", plan="omitPC plan returnPC",
                          env="E", pc="source i", base="base t", text="t",
                          width="width t", placement="prior h")
        self.assertIn("omitPC (omitPC plan returnPC) ((source i) + 4#64)", proof)
        self.assertIn("(prior h).omit ((source i) + 4#64) (by decide +kernel)", proof)
