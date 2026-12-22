# SPDX-License-Identifier: Apache-2.0
from types import SimpleNamespace as Obj
import unittest

from .record_direct import _blocks, _path, emit_direct


class DirectTests(unittest.TestCase):
    def test_direct_and_parenthesized_edges(self):
        plan = Obj(blocks=[Obj(idx=0, kind="condBranch"), Obj(idx=1, kind="fall")])
        source = """  have t := edge (block0_taken E (args u) hl ht)
  have f := edge (block0_fall E (args u) hl hf)
  obtain ⟨n,t,r,c,h⟩ := block1 E params ok s hAt hState
"""
        text = _blocks(source, plan)
        self.assertEqual(text.count("RecordedPath.ofContract"), 3)
        self.assertEqual(text.count("route.frame"), 1)
        self.assertIn("hl ht route.scope)", text)
        self.assertIn("ok route.scope route.frame)) s hAt hState", text)
        with self.assertRaises(ValueError):
            _blocks(source.replace("block0_fall", "other"), plan)

    def test_keeps_mem_predicate_distinct_from_data_scope(self):
        self.assertEqual(_path("Contract E a b P (MemAgreeOn P s)"),
                         "RecordedPath (Indexed.access deck) E data a b P (MemAgreeOn P s)")
        with self.assertRaises(ValueError):
            emit_direct(Obj(calls=(), returns=(1,), spec=Obj(loops=())), [], None)
