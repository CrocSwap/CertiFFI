# SPDX-License-Identifier: Apache-2.0
import unittest, copy
from tools.open_door import shapes
def link(at, target, anchor=0, tag=0): return dict(at=at, target=target, anchor=anchor, tag=tag)
def first(place, target, anchor=0, tag=0): return dict(place=place, target=target, anchor=anchor, tag=tag)
def field(at, size=8, count=1, valid=()): return dict(at=at, size=size, count=count, valid=[list(v) for v in valid])
def kind(size, fields=(), links=(), tail=None, align=8): return dict(size=size, align=align, fields=list(fields), links=list(links), tail=tail)
def shape(kinds, firsts, two_ways=(), cases=(), shifts=(), node=None): return dict(kinds=kinds, firsts=firsts, two_ways=list(two_ways), cases=list(cases), shifts=list(shifts), node=node, size_of=False)
def use(form, at, target, anchor=0, tag=0): return {form: at, "target": target, "anchor": anchor, "tag": tag}
ROOT, SLOT, NEXT = use("first", 0, 0), use("record", [0, 0], 1), use("fixed", [1, 0], 1)
TABLE = shape([kind(8, tail=dict(at=8, size=8, align=8, count=dict(at=0, size=8, valid=[[1, 2**64 - 1]]), fields=[], links=[link(0, 1)])),
               kind(24, [field(8), field(16)], [link(0, 1)])], [first("x0", 0)], [[ROOT, SLOT], [ROOT, NEXT], [SLOT, ROOT], [NEXT, ROOT]])
RING = shape([kind(24, [field(0)], [link(8, 0, 8), link(16, 0, 8)])], [first("x0", 0, 8)])
TREE = shape([kind(32, [field(8), field(24, 4)], [link(0, 0, 0, 1), link(16, 0)])], [first("x0", 0)])
class Words(unittest.TestCase):
    def text(self, s, allowed="allowed c"): return "\n".join(shapes.lines(copy.deepcopy(s), allowed))
    def test_table(self):
        t = self.text(TABLE)
        for w in ["LINKED MEMORY, 2 kinds of nodes.", "kind 0: at least 8 bytes, aligned to 8. An 8-byte number at 0 says how many records follow; it is 1 or more.",
                  "Records of 8 bytes from byte 8 on, each aligned to 8; in each: A link at 0: to a node of kind 1, or NULL.",
                  "kind 1: 24 bytes, aligned to 8. A link at 0: to a node of kind 1, or NULL. Data: 8 bytes at 8, 8 bytes at 16.",
                  "x0 holds the address of a node of kind 0, or NULL.", "one of these numbers has another value", "and two records in a node of each kind that can have two"]: self.assertIn(w, t)
        self.assertEqual(t.count("two different ways"), 2)          # each pair once, though the description names both orders
        self.assertIn("If x0 and the link at 0 of a record of kind 0 hold the same address", t)
        self.assertNotIn("Nothing is said about byte", t)
    def test_anchor(self):
        t = self.text(RING)
        self.assertIn("A link at 8: to byte 8 of a node of kind 0, or NULL.", t); self.assertIn("holds exactly the address that is named above", t)
        self.assertNotIn("where its node begins", t); self.assertNotIn("Records", t); self.assertNotIn("two records", t)
    def test_tag_and_gap(self):
        t = self.text(TREE)
        self.assertIn("or to none. Its low 1 bit is data, not address.", t); self.assertIn("can still be a number other than 0", t)
        self.assertIn("Every other link is NULL", t); self.assertIn("Nothing is said about bytes 28 to 31.", t)
    def test_tag_everywhere(self):
        s = shape([kind(8, [], [link(0, 0, 0, 2)])], [first("x0", 0, 0, 2)]); t = self.text(s)
        self.assertNotIn("Every other link", t); self.assertNotIn("Every link is NULL", t); self.assertIn("low 2 bits are data", t); self.assertIn("node of kind 0, or of none.", t)
    def test_any_and_early_records(self):
        s = shape([kind(16, [field(0, 4)], tail=dict(at=12, size=1, align=1, count=None, fields=[field(0, 1)], links=[]))], [first("x0", 0)]); t = self.text(s)
        self.assertIn("stands in no field", t); self.assertIn("readable for at least 16 bytes", t); self.assertIn("Nothing is said about bytes 4 to 11.", t); self.assertIn("two records", t)
    def test_ranges(self):
        s = shape([kind(16, [field(0, 8, 1, [(1, 64), (128, 128)]), field(8, 1, 4, [(0, 1)])], [], None)], [first("[x1 + 8]", 0)]); t = self.text(s)
        self.assertIn("8 bytes at 0, only 1 to 64 and 128", t); self.assertIn("4 numbers of 1 byte from 8 on, each only 0 to 1", t); self.assertIn("[x1 + 8] holds", t); self.assertIn("bytes 12 to 15", t)
    def test_count_one(self):
        s = copy.deepcopy(TABLE); s["kinds"][0]["tail"]["count"]["valid"] = [[1, 1]]; t = self.text(s)
        self.assertIn("how many records follow, only 1.", t); self.assertNotIn("two records", t)
    def test_condition(self):
        self.assertIn("CONDITION ON THE NODES: none.", self.text(TABLE, None)); self.assertIn("\n  line 1\n  line 2\n", self.text(TABLE, "line 1\nline 2"))
    def test_rest(self):
        s = copy.deepcopy(RING); s.update(node=dict(register=0, target=0, anchor=8), cases=[dict(register=1, low=0, bits=32, valid=[[0, 1]])], shifts=[dict(place="x0", more=8, multiple=16)]); t = self.text(s)
        for w in ["At the end x0 holds the address of byte 8 of a node of kind 0, or NULL.", "the low 32 bits of x1 is not compared", "8 more than a multiple of 16 in x0"]: self.assertIn(w, t)
    def test_size_of(self):
        s = copy.deepcopy(RING); self.assertNotIn("sizeOf", self.text(s)); s["size_of"] = True
        self.assertIn("ATTENTION: This condition uses `sizeOf`.", self.text(s))
        self.assertIn("only as the measure by which Lean sees that a recursion ends, `sizeOf` itself leaves out nothing.", self.text(s))
    def test_unknown_forms(self):
        for change in [lambda s: s.update(extra=1), lambda s: s["kinds"][1]["links"][0].update(new=1), lambda s: s["kinds"][0]["tail"].pop("count"),
                       lambda s: s["two_ways"].insert(0, [use("new", 0, 0), NEXT]), lambda s: s["firsts"][0].pop("tag"), lambda s: s["kinds"][1]["fields"][0].update(sign=1)]:
            s = copy.deepcopy(TABLE); change(s)
            with self.assertRaises((ValueError, KeyError)): shapes.lines(s, "a")
if __name__ == "__main__": unittest.main()
