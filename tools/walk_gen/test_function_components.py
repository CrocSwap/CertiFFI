# SPDX-License-Identifier: Apache-2.0
"""Synthetic calling conventions only. No image data is tracked."""
from dataclasses import replace
from types import SimpleNamespace
import unittest

from .encodings import Row
from .function_components import render_components
from .function_persistence import child_windows
from .function_schedule import Schedule
from .function_spec import Buffer, FunctionSpec
from .indexed_deck import emit_indexed_deck, emit_indexed_rows, emit_indexed_dispatch


class PersistenceTests(unittest.TestCase):
    def setUp(self):
        self.p = Schedule(FunctionSpec("parent", (Buffer("out", 1, 40, "w", 8),),
                                      96, ("out",)), 160, (), (), ())
        self.q = Schedule(FunctionSpec("child", (Buffer("dst", 0, 32, "w", 8),
                                                 Buffer("second", 2, 8, "rw", 4)),
                                      32, ("dst", "second")), 32, (), (), ())
        self.regs = {31: (None, 64), 0: (None, 64), 2: (1, 32)}
        self.slots = [(32, 16), (80, 8)]

    def test_all_outputs_and_exact_depth(self):
        result = child_windows(self.p, self.q, self.regs, self.slots)
        self.assertEqual(result, ((None, 64, 32), (1, 32, 8), (None, 32, 32)))
        leaf = replace(self.q, depth=0, spec=FunctionSpec("test", (), 0, ("x0",)))
        self.assertEqual(child_windows(self.p, leaf, self.regs, self.slots), ((None, 64, 0),))

    def test_reject_bad_windows(self):
        for index, candidate in [(0, (None, 65)), (0, (None, 63)), (2, (None, 144)),
                                 (2, (1, 33)), (2, (3, 8)), (31, (None, 48))]:
            with self.subTest(index=index, candidate=candidate), self.assertRaises(ValueError):
                child_windows(self.p, self.q, {**self.regs, index: candidate}, self.slots)
        with self.assertRaises(ValueError):
            child_windows(self.p, replace(self.q, depth=80), self.regs, self.slots)


class ComponentsTests(unittest.TestCase):
    def setUp(self):
        self.spec = FunctionSpec("ct_example", (), 0, ("x0",))
        self.kernel = SimpleNamespace(rows={"ct_example": (Row(0, "ret", (30,), "indirect", ()),)},
                                      frames={"ct_example": 0}, edges={})
        self.args = dict(roots=["ct_example"], field=(),
                         sources={"ct_example": ("Example", "Example.contract")})

    def render(self, **kwargs):
        return render_components(self.kernel, {"ct_example": 0}, [self.spec], **{**self.args, **kwargs})

    def test_leaf_uses_same_listing_and_plan(self):
        files = self.render()
        root = "Card/CTKernel/"
        self.assertIn("Example.contract", files[root+"JointFunctional.lean"])
        self.assertIn("CtExample.listing", files[root+"Standalone/IndexedDeck.lean"])
        self.assertIn("widthCtExample", files[root+"Standalone/CtExampleIndexedReplay.lean"])
        self.assertIn("exact replayCtExample", files[root+"Standalone/IndexedDispatch.lean"])
        self.assertIn("theorem observe", files[root+"Standalone/CtExampleCalls.lean"])

    def test_recorded_deck_without_replay(self):
        for families in (None, {"ct_example": "First"}):
            with self.subTest(families=families):
                full = self.render(families=families)
                plain = self.render(families=families, indexed_replay=False)
                expected = {k:v for k,v in full.items()
                            if not k.endswith(("IndexedReplay.lean", "Dispatch.lean"))}
                self.assertEqual(plain, expected)
                self.assertEqual(len(full)-len(plain), 3 if families else 2)

    def test_leaf_frame_requires_a_block(self):
        key = "Card/CTKernel/Standalone/CtExampleSpills.lean"
        self.assertNotIn(key, self.render())
        rows = self.kernel.rows
        rows["ct_example"] = (Row(0, "addImm", (1, 0, 1, 8, 0), "next", (1,)),) + rows["ct_example"]
        self.assertIn(key, self.render())

    def test_inventory_rejections(self):
        for kwargs in [dict(roots=[]), dict(roots=["unknown"]), dict(sources={}),
                       dict(field=["ct_example"]), dict(optional_copies={"unknown": {1: "msg"}}),
                       dict(optional_copies={"ct_example": {1: "msg"}}), dict(alignments={("ct_example", 1): 8}),
                       dict(alignments={("ct_example", 0): 1})]:
            with self.subTest(kwargs=kwargs), self.assertRaises(ValueError):
                self.render(**kwargs)

    def test_plan_independent_of_roots(self):
        plan = self.render(common_plan=True, roots=[])
        self.assertEqual(len(plan), 4)
        full = self.render(common_plan=True)
        self.assertEqual(plan, {k: full[k] for k in plan})
        with self.assertRaisesRegex(ValueError, "unknown FE link"):
            self.render(field_links=["ct_example"])

    def test_mixed_deck(self):
        code = emit_indexed_deck({"ct_a": (1, 4, 8), "ct_b": (8,)})
        code += emit_indexed_rows("ct_a", (1, 4, 8))
        code += emit_indexed_dispatch(["ct_a", "ct_b"])
        for term in ("planAt c width texts", "planAt_checked", "planAt_placed", "dispatchPlanAt",
                     "planAt_extend ok sub", "widthCtA", "widthCtB", "#[1,4,8]", "recordedCheck",
                     "l.entry = CtA.entry ∧ l.count = CtA.count", "l.entry = CtB.entry ∧ l.count = CtB.count",
                     "(l.entry,l.count)).Nodup", "theorem prefixes"):
            self.assertIn(term, code)
        self.assertNotIn("RowsChecked (planAt c width ls)", code)
        for ds in [(), (True,), (2,), (0,)]:
            with self.assertRaises(ValueError):
                emit_indexed_rows("ct_test", ds)

    def test_family_checks_share_layout_without_cross_imports(self):
        from .indexed_deck import emit_family_decks
        widths = {"ct_left": (8,), "ct_right": (1, 4, 8)}
        families = {"ct_left": "First", "ct_right": "Second"}
        files = emit_family_decks(widths, families)
        self.assertNotIn("IndexedRows", files["IndexedLayout"])
        self.assertIn("#[1,4,8]", files["IndexedLayout"])
        self.assertIn("CtLeftIndexedRows", files["IndexedFirstDeck"])
        self.assertNotIn("CtRight", files["IndexedFirstDeck"] + files["IndexedFirstDispatch"])
        self.assertIn("planAt_extend", files["IndexedSecondDeck"])
        self.assertIn("Indexed.access c pc = some row", files["IndexedSecondDeck"])
        self.assertIn("IndexedFirstDeck", files["IndexedDeck"])
        self.assertIn("IndexedSecondDispatch", files["IndexedDispatch"])
        self.assertIn("selectCtRight", files["IndexedSecondDeck"])
        with self.assertRaises(ValueError):
            emit_family_decks(widths, {"ct_left": "First"})
