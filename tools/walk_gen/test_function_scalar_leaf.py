# SPDX-License-Identifier: Apache-2.0
"""Synthetic pairs check load order, including a reload after output."""
from dataclasses import replace
import unittest

from .encodings import Row
from .emit_block import split_basic_blocks
from .function_schedule import Schedule
from .function_spec import Buffer, FunctionSpec
from .function_scalar_leaf import _order, emit_scalar_leaf


class BinaryLeafTests(unittest.TestCase):
    def setUp(self):
        spec = FunctionSpec("ct_example", (Buffer("rPtr",0,32,"w",8),
                            Buffer("aPtr",1,32,"r",8),Buffer("bPtr",2,32,"r",8)), 16,
                            ("rPtr",), pre="fun s => P rPtr aPtr bPtr s", post="Q a b")
        ops = [("stpPre",31,126), ("ldp",2,2), ("ldp",1,0), ("ldp",2,0),
               ("ldp",1,2), ("stp",0,0), ("stp",0,2), ("ldpPost",31,2)]
        self.rows = [Row(0, tag, (1, j, 20, r, 19), "next", (i+1,))
                     for i,(tag,r,j) in enumerate(ops)]
        self.rows.append(Row(0, "ret", (30,), "indirect", ()))
        self.plan = Schedule(spec, 16, (), tuple(split_basic_blocks(self.rows)), (8,))
        self.source = "Scalar.CtExample", "Scalar.CtExample.ct_example_contract"

    def test_reached_call(self):
        inputs, sep = _order(self.plan, self.rows)
        self.assertEqual(inputs, [2,1])
        self.assertEqual(sep[0], (2,0,16,False))
        self.assertEqual(sep[-2:], [(0,0,0,True), (0,0,16,True)])
        text = emit_scalar_leaf(self.plan, self.rows, self.source)
        for part in ("P z.p0 z.p1 z.p2 s", "readPair h.memory h.span2",
                     "omitPC plan (Live.loc 8)", "Result z s₀ a b v", "Run E 1 v t",
                     "Recorded plan E P (8+1) s₀ t", "fieldReturnAt", "run.append last",
                     "leafExact", "Run E 8 s₀ v"):
            self.assertIn(part, text)

    def test_bounded_operands_come_from_caller(self):
        spec = replace(self.plan.spec, pre="fun s => a.val < scN ∧ b.val < scN ∧ R s")
        text = emit_scalar_leaf(replace(self.plan,spec=spec), self.rows, self.source)
        self.assertIn("∃ v t, Input E z s₀ a b", text)
        self.assertIn("z.p2 a b ha hb h.reg0", text)
        for v in ("a","b"):
            for half in ("Lo","Hi"):
                self.assertIn(f"(hRead{v.upper()}{half} := r{v}.{half.lower()})", text)
        self.assertIn("⟨v,t,⟨ha,hb,h.reg0", text)
        self.assertIn("rows a b ra rb ha hb bl start", text)
        self.assertNotIn("obtain ⟨a,ra⟩", text)
        with self.assertRaisesRegex(ValueError, "unsupported scalar bounds"):
            spec = replace(spec, pre="fun s => a.val < scN ∧ R s")
            emit_scalar_leaf(replace(self.plan,spec=spec), self.rows, self.source)

    def test_reject_unbound_windows(self):
        with self.assertRaisesRegex(ValueError, "adapter"):
            emit_scalar_leaf(self.plan, self.rows, ("Other", "Other.run"))
        with self.assertRaisesRegex(ValueError, "limb reads"):
            _order(self.plan, self.rows[:1] + self.rows[2:])
        with self.assertRaisesRegex(ValueError, "register pairs"):
            _order(self.plan, [replace(self.rows[0], tag="strU"), *self.rows[1:]])


class PredicateTests(unittest.TestCase):
    def setUp(self):
        spec = FunctionSpec("ct_example", (Buffer("p",0,32,"r",8),), 0,
                            ("x0",), pre="InputAt p a", post="ValueAt p a")
        self.rows = [Row(0, "ldp", (1,2*i,9,0,8), "next", (i+1,)) for i in range(2)]
        self.rows.append(Row(0, "ret", (30,), "indirect", ()))
        self.plan = Schedule(spec, 0, (), tuple(split_basic_blocks(self.rows)), (2,))
        self.source = "Scalar.CtExample", "Scalar.CtExample.ct_example_contract"

    def test_same_memory(self):
        text = emit_scalar_leaf(self.plan, self.rows, self.source)
        for part in ("InputAt z.p0 a", "ValueAt z.p0 a", "leafReadOnly", "Attach.beforeRet",
                     "el0ReadByte? t q = el0ReadByte? u q", "Recorded plan E P (2+1) s₀ t"):
            self.assertIn(part, text)

    def test_reject_store_or_missing_half(self):
        for second in (replace(self.rows[1],tag="stp"),self.rows[0]):
            with self.assertRaisesRegex(ValueError, "read-only limb pairs"):
                emit_scalar_leaf(self.plan, [self.rows[0],second,self.rows[2]], self.source)


class HalfLeafTests(unittest.TestCase):
    def case(self, update):
        from .function_spec import Scalar
        args = (Buffer("rPtr",0,32,"rw" if update else "w",8), Buffer("aPtr",1,32,"r",8))
        pre = ("Example.InvHalf E rPtr aPtr flag r a g sp 0" if update else
               "fun s => a.val < scN ∧ rPtr.toNat + 32 ≤ 2^55 ∧ HalfOutput E s rPtr")
        spec = FunctionSpec("ct_example", args, 0, ("rPtr",), pre=pre,
                            post="Example.Post rPtr a", scalars=(Scalar("flag",2,64),) if update else ())
        ops = [("ldp", (1,j,9,r,8)) for r in ([0,1] if update else [1]) for j in (0,2)]
        ops.extend(("stp", (1,j,9,0,8)) for j in (0,2))
        rows = [Row(0,t,f,"next",(i+1,)) for i,(t,f) in enumerate(ops)]
        rows.append(Row(0,"ret",(30,),"indirect",()))
        plan = Schedule(spec, 0, (), tuple(split_basic_blocks(rows)), (len(ops),))
        return plan, rows, ("Scalar.CtExample", "Scalar.CtExample.ct_example_contract")

    def test_pair_frame(self):
        from .function_leaf import emit_leaf
        from .function_prefix import fields_for
        for update in (False,True):
            p, rows, source = self.case(update)
            fields = fields_for(p, rows, 0, records={}, segment_body=True)
            body = emit_leaf(p, rows, fields, pair_frame=True)
            self.assertIn("theorem leafFramed", body)
            self.assertIn("¬ InFoot z.p0 32 q", body)
            self.assertEqual(body.count("patch_outside no"), 2)
            text = emit_scalar_leaf(p, rows, source)
            for part in ("leafFramed", "unchanged q h miss", "ct_example_half", "dstHalf",
                         "RetPost v t", "r,a,v,t,input" if update else "exact input.2.2"):
                self.assertIn(part, text)
            if update:
                self.assertIn("z.p0 z.p1 z.x2 r a", text)

    def test_pair_frame_rejects_partial_and_duplicate_writes(self):
        from .function_leaf import emit_leaf
        from .function_prefix import fields_for
        p, rows, source = self.case(True)
        fields = fields_for(p, rows, 0, records={}, segment_body=True)
        rows[-2] = rows[-3]
        with self.assertRaisesRegex(ValueError, "two destination stores"):
            emit_leaf(p, rows, fields, pair_frame=True)
        rows[0] = rows[1]
        with self.assertRaisesRegex(ValueError, "complete limb reads"):
            emit_scalar_leaf(p, rows, source)
