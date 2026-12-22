# SPDX-License-Identifier: Apache-2.0
"""The stop and the next instruction must follow the real parent call."""
from dataclasses import replace
import unittest

from walk_gen.encodings import Row
from .function_point_move import emit_move_sites, emit_point_move
from walk_gen.function_schedule import Schedule
from walk_gen.function_spec import Buffer, FunctionSpec, Scalar


class MoveTests(unittest.TestCase):
    def setUp(self):
        spec = FunctionSpec("ct_select", (Buffer("dst", 0, 72, "rw", 8), Buffer("src", 1, 72, "r", 8)),
                            48, ("dst",), scalars=(Scalar("flag", 2, 64),))
        self.plan = Schedule(spec, 48, ((5,"ct_pick"), (9,"ct_pick")), (), (16,))
        self.parent = Schedule(replace(spec,symbol="ct_outer"), 96, ((0,"ct_select"),), (), (3,))
        self.rows = [Row(0,"bl",(0,),"call",()), Row(3,"addImm",(1,3,31,48,0),"next",()),
                     Row(30,"ret",(30,),"indirect",())]
        self.binding = ("Point", "ct_pick")
        self.source = ("EC.PointCmov", "EC.ct_select_contract")

    def test_stopped_sites_use_both_continuations(self):
        text = emit_point_move(self.plan, self.source, self.binding)
        for term in ("continuation_5", "continuation_9", "code.stoppedBl bl_5", "away.inCtPick",
                     "resumeLive ret", "attachContract fn", "Recorded plan E P n s t"):
            self.assertIn(term, text)
        site = emit_move_sites(self.parent, self.plan, self.rows, self.binding)
        self.assertEqual(site.count("Live.clearAt _"), 2)
        for term in ("Timed.addGpr good det ⟨1, 3, 31, 48, 0⟩", "CtOuter.words 2",
                     "pc_0 + 4#64 + 4#64", "sameRun", "CtPick.placedIndexed hc"):
            self.assertIn(term, site)

    def test_frame_from_move_input(self):
        buffers = tuple(replace(b, size=96) for b in self.plan.spec.buffers)
        plan = replace(self.plan, spec=replace(self.plan.spec, buffers=buffers))
        site = emit_move_sites(self.parent, plan, self.rows, ("Gej", "ct_pick"), keep=True)
        chain = site.split("theorem chainReturn_0")[1]
        self.assertIn("EC.gejCmovBudget", chain)
        self.assertIn("rowsCtSelect rowsCtPick", chain)
        self.assertIn("ReturnsN.ofEC bp mapped h.sp", chain)
        self.assertNotIn("Indexed.access", chain)

    def test_reject_missing_or_incompatible_lookahead(self):
        for rows in (self.rows[:2], self.rows[::-1],
                     [self.rows[0], replace(self.rows[1], tag="subImm"), self.rows[2]],
                     [self.rows[0], replace(self.rows[1], fields=(1,31,31,8,0)), self.rows[2]]):
            with self.assertRaisesRegex(ValueError, "GPR ADD"):
                emit_move_sites(self.parent, self.plan, rows, self.binding)
        with self.assertRaisesRegex(ValueError, "repeated leaf"):
            emit_point_move(self.plan, self.source, ("Point", "ct_else"))
