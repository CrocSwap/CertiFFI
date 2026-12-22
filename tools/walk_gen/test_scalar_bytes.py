# SPDX-License-Identifier: Apache-2.0
"""Nonuniform widths, copying an address before clobber and byte stores."""
import unittest

from .emit_block import split_basic_blocks
from .encodings import Row
from .function_leaf import emit_leaf
from .function_prefix import fields_for
from .function_scalar_leaf import emit_scalar_leaf
from .function_schedule import Schedule
from .function_spec import Buffer, FunctionSpec


class ByteLeafTests(unittest.TestCase):
    def example(self, incoming):
        bufs = (Buffer("rPtr",0,32,"w",8 if incoming else 1),
                Buffer("inPtr" if incoming else "aPtr",1,32,"r",1 if incoming else 8))
        result = ("rPtr","x0") if incoming else ("rPtr",)
        spec = FunctionSpec("ct_example", bufs, 0, result, pre="P rPtr", post="R rPtr")
        if incoming:
            ops = [(0xaa0003e8,"orr",(1,0,0,0,31,8)), (0xa940282b,"ldp",(1,0,10,1,11)),
                   (0xa9413830,"ldp",(1,2,14,1,16)), (0xa9012d09,"stp",(1,2,11,8,9))]
            widths = (8,1,1,8,8)
        else:
            ops = [(0xa940282b,"ldp",(1,0,10,1,11)), (0x39001c09,"strbU",(7,0,9))]
            widths = (8,1,8)
        rows = [Row(w,t,f,"next",(i+1,)) for i,(w,t,f) in enumerate(ops)]
        rows.append(Row(0xd65f03c0,"ret",(30,),"indirect",()))
        plan = Schedule(spec, 0, (), tuple(split_basic_blocks(rows)), (len(ops),))
        fields = fields_for(plan, rows, 0, records={}, segment_body=True)
        return plan, rows, fields, widths

    def test_mixed(self):
        for incoming in (False,True):
            p, rows, fields, widths = self.example(incoming)
            body = emit_leaf(p, rows, fields, widths=widths)
            self.assertIn("Indexed.widthCtExample i", body)
            self.assertIn("0 < Indexed.widthCtExample j.val", body)
            if incoming:
                self.assertIn("mov_orr_val", body)
                self.assertIn("a.p1 + 16#64) 16 1", body)
                self.assertIn("a.p0 + 16#64) 16 8", body)
            else:
                self.assertIn("a.p0 + 7#64) 1 1", body)
                self.assertIn("h.writeSlice0 7 1",body)
            text = emit_scalar_leaf(p, rows, ("Scalar.CtExample","Scalar.CtExample.ct_example_contract"))
            self.assertIn("Indexed.widthCtExample i", text)
            self.assertIn("RetPost v t", text)
            self.assertIn("overflow,saved" if incoming else "writes : ∀ i", text)

    def test_bad_widths(self):
        p, rows, fields, widths = self.example(False)
        with self.assertRaises(ValueError):
            emit_leaf(p, rows, fields, widths=(8,8,8))
        with self.assertRaises(ValueError):
            emit_leaf(p, rows, fields, widths=widths[:-1])
