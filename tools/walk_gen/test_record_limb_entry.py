# SPDX-License-Identifier: Apache-2.0
from types import SimpleNamespace as Obj
from unittest import TestCase

from .record_limb_entry import emit_limb_entry


class EntryTests(TestCase):
    def setUp(self):
        out = Obj(name="result", size=96, reg=0)
        key = Obj(name="scalar", size=32, reg=1)
        table = Obj(name="table", reg=None, rodata_offset="offset")
        spec = Obj(symbol="ct_sample", frame=64, buffers=(out, key, table),
                   pre=("fun s => s = s₀ ∧ EC.SamplePre E base 16 tsBase table result scalar s ∧ "
                        "FE.FeMemAt s scalar k ∧ gprAt s 0 = result ∧ gprAt s 1 = scalar ∧ "
                        "gprAt s 30 = retPC"), post="out result")
        self.plan = Obj(spec=spec, depth=80, returns=(16,),
                        calls=((1, "ct_table_select"), (7, "ct_table_select")))
        self.lift = Obj(module="EC.Sample", scalar="scalar",
                        source="theorem ct_sample_contract {α : Type} (G : α) (good : E.Safe) := by")

    def test_attach_repeated_children(self):
        for attached in (True, False):
            code = emit_limb_entry(self.plan, self.lift, attached=attached)
            self.assertEqual("calls : Children" in code, not attached)
            self.assertEqual("childrenIndexed" in code, attached)
            self.assertEqual("CtSampleLimbCalls" in code, attached)
            self.assertEqual(code.count("(Standalone.CtTableSelect.Live.loc 0)"), 1)
            self.assertEqual(code.count("blockSite (code.bl"), 2)
            self.assertIn("continuation_1", code)
            self.assertIn("continuation_7", code)
            self.assertIn("FeMemAt s₀ z.p1 k", code)
            self.assertIn("h.frame.subspan 16", code)
            self.assertIn("tableAddress (Shared.base Gen.CtTableSelect.listing)", code)

    def test_unmapped_premise(self):
        self.plan.spec.pre += " ∧ extra"
        with self.assertRaisesRegex(ValueError, "premise"):
            emit_limb_entry(self.plan, self.lift, attached=True)

    def test_wrong_key_register(self):
        self.plan.spec.pre = self.plan.spec.pre.replace("gprAt s 1", "gprAt s 2")
        with self.assertRaisesRegex(ValueError, "premise"):
            emit_limb_entry(self.plan, self.lift, attached=False)
