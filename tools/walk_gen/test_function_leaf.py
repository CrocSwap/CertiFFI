# SPDX-License-Identifier: Apache-2.0
"""Use synthetic blocks to test the reached-state API and its legacy wrapper."""
from dataclasses import replace
import unittest

from .emit_block import split_basic_blocks
from .encodings import Row
from .function_leaf import emit_leaf
from .function_prefix import fields_for
from .function_schedule import Schedule
from .function_spec import Buffer, FunctionSpec


def example(ops, frame=0, size=16):
    spec = FunctionSpec("ct_example", (Buffer("data", 0, size, "rw", 8),), frame, ("data",))
    rows = [Row(0, op, fields, "next", (i+1,)) for i, (op, fields) in enumerate(ops)]
    rows.append(Row(0, "ret", (30,), "indirect", ()))
    p = Schedule(spec, frame, (), tuple(split_basic_blocks(rows)), (len(ops),))
    return p, rows


class LeafTests(unittest.TestCase):
    def test_leaf_access(self):
        for ops in ([("ldp", (1,0,5,0,4))], [("ldp", (1,0,5,0,4)), ("strU", (1,1,0,5))]):
            p, rows = example(ops)
            fields = fields_for(p, rows, 0)
            old = emit_leaf(p, rows, fields)
            text = emit_leaf(p, rows, fields, leaf_access=True)
            self.assertNotIn("LeafAccess", old)
            for name in ("prefix0", "leafExact", "leaf"):
                key = "theorem " + name + " "
                self.assertIn(key + old.split(key)[1].split(" := by")[0], text)
            self.assertIn("theorem leafAccess ", text)
            self.assertIn("prefixAccess h.leafAccess", text)
            self.assertIn("h.reg0,h.span0,h.writeSlice0", text)
            with self.assertRaises(ValueError):
                emit_leaf(replace(p, depth=16, spec=replace(p.spec, frame=16)), rows, fields,
                          leaf_access=True)

    def test_load_after_store(self):
        p, rows = example([("ldp", (1,0,5,0,4)), ("strU", (1,1,0,5)), ("ldrU", (1,1,0,3))])
        initial, new = {}, {}
        old = fields_for(p, rows, 0, records=initial)
        fields = fields_for(p, rows, 0, records=new, segment_body=True)
        self.assertEqual(old, fields)
        name = "CtExampleRecord0.lean"
        self.assertNotIn("seg0Body", initial[name])
        self.assertIn("theorem seg0Body", new[name])
        self.assertIn("(a x : State)", new[name])
        self.assertIn("Run E 3 x t", new[name])
        self.assertIn("Recorded plan E P 3 x t", new[name])
        self.assertIn("block0State a", new[name])
        self.assertIn("seg0Body E good det a a", new[name])
        text = emit_leaf(p, rows, fields)
        self.assertIn("∀ i < 3,", text)
        self.assertIn("theorem leafExact", text)
        self.assertIn("Recorded plan E P 3 s t", text)
        self.assertIn("⟨3,leafExact", text)
        self.assertIn("b0_V_2", text)
        self.assertIn("change (b0_g_1 base g sp fl V lo_0 hi_0 d_2)[0] + 8#64", text)
        self.assertIn("CT0Decode.packedBytes", text)
        self.assertIn("h.writeSlice0 8 8", text)
        self.assertIn("Mapped P t ∧ t.regs.gpr[30] = z.lr", text)

    def test_spill_and_reload(self):
        p, rows = example([("stpPre", (1,126,20,31,19)),
                           ("ldp", (1,0,5,0,4)),
                           ("ldpPost", (1,2,20,31,19))], 16)
        fields = fields_for(p, rows, 0)
        text = emit_leaf(p, rows, fields)
        self.assertIn("h.budget.write 0 16", text)
        self.assertIn("have addr2", text)
        self.assertIn("seg0Body E good det s s", text)
        self.assertNotIn("SavedPair.store", text)

    def test_reject_bad_slices_and_return(self):
        p, rows = example([("strU", (1,2,0,5))])
        fields = fields_for(p, rows, 0)
        with self.assertRaisesRegex(ValueError, "data slice"):
            emit_leaf(p, rows, fields)
        with self.assertRaisesRegex(ValueError, "RET"):
            emit_leaf(p, rows[:-1]+[replace(rows[-1], fields=(21,))], fields)
        with self.assertRaisesRegex(ValueError, "single leaf"):
            emit_leaf(replace(p, calls=((1, "other"),)), rows, fields)

    def test_live_leaf_keeps_installed_prefix_and_record_separate(self):
        p, rows = example([("ldp", (1,0,5,0,4)), ("stp", (1,0,5,0,4))])
        records = {}
        fields = fields_for(p, rows, 0, records=records, segment_body=True, body_only=True)
        text = emit_leaf(p, rows, fields, isolated=True)
        record = records["CtExampleRecord0.lean"]
        self.assertIn("theorem seg0Body ", record)
        self.assertNotIn("theorem seg0 ", record)
        self.assertNotIn("theorem blockSound0 ", record)
        self.assertIn("CtExampleLiveRecord0", text)
        self.assertIn("Standalone.CtExample.LiveLeaf", text)

    def test_prefix_absolute_stack_offset_excludes_child_reservation(self):
        from .function_sequence import emit_prologue
        p, rows = example([("stpPre", (1,126,30,31,29))], 16)
        p = replace(p, depth=64)
        self.assertIn("h.frame.subspan 48 (by decide)", emit_prologue(p, rows, fields_for(p, rows, 0)))
        rows[0] = replace(rows[0], fields=(1,124,30,31,29))
        with self.assertRaisesRegex(ValueError, "invalid frame slice"):
            emit_prologue(p, rows, fields_for(p, rows, 0))
