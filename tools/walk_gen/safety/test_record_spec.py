# SPDX-License-Identifier: Apache-2.0
import unittest

from . import matrix, record_spec


SOURCE = """layout Demo from image using AAPCS64
  record Pair stride 24 [tag : U32 @ 0, scale : U32 @ 4, value : I64 @ 16]

def total (rows : List Pair) (k : BitVec 32) : BitVec 64 :=
  rows.foldl (fun a d => if d.tag == k then a + d.value * d.scale.setWidth 64 else a) 0

certify Demo.reduce (rows : roArray Pair @ x4 length x3)
  (k : U32 @ x5) returns x0 frame 0 keeps abi models total
"""


class RecordHeader(unittest.TestCase):
    def test_ordered_view(self):
        layout, functions = record_spec.interfaces(SOURCE)
        self.assertEqual(layout, "Demo")
        self.assertEqual(matrix.declared_shape(functions["reduce"]),
                         ["RecordShape.mk", 4, 3, 5, 0, 0, 24, "Pair",
                          ["list", "RecordField", ["RecordField.mk", "tag", "U32", 0],
                           ["RecordField.mk", "scale", "U32", 4],
                           ["RecordField.mk", "value", "I64", 16]]])
        rendered, *args = matrix.author(SOURCE, "Test", 1)
        self.assertEqual(args, ["Demo", ("reduce",), True])
        self.assertIn(SOURCE, rendered)
        proof = SOURCE + "  by rfl\n"
        self.assertTrue(matrix.author(proof, "Test", 2)[0].endswith(proof))
        matrix.check_reading(SOURCE, {
            "layout": "layoutDemofromimageusingAAPCS64recordPairstride24"
                      "[tag:U32@0,scale:U32@4,value:I64@16]",
            "certify": ["certifyDemo.reduce(rows:roArrayPair@x4lengthx3)"
                        "(k:U32@x5)returnsx0frame0keepsabi"], "models": ["total"]})

    def test_widths_and_padding(self):
        text = SOURCE.replace("scale : U32 @ 4", "flag : I8 @ 5, scale : U16 @ 6")
        a = record_spec.interfaces(text)[1]["reduce"]
        self.assertEqual(a.fields, ((0, 4), (5, 1), (6, 2), (16, 8)))
        self.assertIn('⟨"flag", "I8", 5⟩', a.lean_abi)

    def test_record_summary(self):
        output = matrix.summary(dict(status="pass", stage="complete", abi="record",
                                     symbol="reduce", layout="Demo", accepted={"certificates": [{"theorem": "Demo.reduce.certified", "model": "total"}],
                                                                                   "claims": ["reduce: Record"]}))
        # message-4 names no witness inputs; the form's conditions are a bullet of CONDITIONS.
        self.assertNotIn("Lean also checked", output)
        self.assertIn("\n- Every declared field must be readable.", output)
        self.assertIn("including padding", output)

    def test_bad_header(self):
        for old, new in (("scale :", "tag :"), ("@ 4", "@ 0"), ("@ 4", "@ 6"),
                         ("I64", "I48"), ("24", "20"), ("24", "16"),
                         ("@ x5", "@ x3"), ("@ x4", "@ x8"), ("length x3", "length x4"),
                         ("k : U32", "k : U64"), ("Pair @", "Other @"),
                         ("Demo.reduce", "D.reduce"), ("frame 0", "frame 8"),
                         ("x0 frame", "x1 frame"), ("rows : roArray", "k : roArray")):
            with self.subTest(old=old, new=new), self.assertRaises(ValueError):
                matrix.author(SOURCE.replace(old, new), "Test", 1)
