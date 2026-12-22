# SPDX-License-Identifier: Apache-2.0
import unittest
from dataclasses import replace

from .emit_block import BasicBlock
from .encodings import Row

from .function_chain import chain_children, emit_chain
from .function_schedule import Schedule
from .function_spec import Buffer, FunctionSpec, Scalar


def caller(name, *children):
    spec = FunctionSpec(name, (), 0, ())
    return Schedule(spec, 0, tuple(enumerate(children)), (), ())


class ChainTests(unittest.TestCase):
    def test_diamond_and_repeated_edges_share_placement(self):
        p = caller("a", "b", "c", "d", "b")
        plans = {"b": caller("b", "c"), "c": caller("c", "e"),
                 "d": caller("d", "b"), "e": caller("e")}
        self.assertEqual(chain_children(p, plans), ("b", "c", "e", "d"))
        with self.assertRaisesRegex(ValueError, "recursive"):
            chain_children(p, dict(plans, e=caller("e", "a")))
        with self.assertRaisesRegex(ValueError, "missing child"):
            chain_children(p, dict(plans, d=caller("other")))


class GroupTests(unittest.TestCase):
    def setUp(self):
        def row(dst, tag, *fields):
            return Row(dst, tag, fields, "next", ())

        buf = (Buffer("out", 0, 32, "rw", 8),)
        spec = FunctionSpec("ct_parent", buf, 48, ("out",))
        child = FunctionSpec("ct_child", buf, 16, ("out",), scalars=(Scalar("n", 1, 32),))
        bl = Row(0, "bl", (0,), "call", ())
        movz = row(1, "movz", 0, 0, 3, 1)
        mov = row(0, "orr", 1, 0, 20, 0, 31, 0)
        self.rows = [row(31, "subImm", 1, 31, 31, 48, 0), row(20, "addImm", 1, 20, 31, 16, 0),
                     mov, bl, mov, movz, bl, mov, movz, bl, row(31, "addImm", 1, 31, 31, 48, 0),
                     Row(30, "ret", (30,), "indirect", ())]
        blocks = tuple(BasicBlock(i, 3*i + int(i > 0), end, "fall")
                       for i, end in enumerate((3, 6, 9, 11)))
        self.plan = Schedule(spec, 80, ((3,"ct_leaf"), (6,"ct_child"), (9,"ct_child")), blocks, (11,))
        self.plans = {"ct_child": Schedule(child, 32, ((1,"ct_leaf"),), (), (2,)),
                      "ct_leaf": Schedule(replace(spec, symbol="ct_leaf", frame=16), 16, (), (), (1,))}

    def emit(self, size=2):
        return emit_chain(self.plan, self.plans, self.rows, {0: ({}, [])}, group_size=size)

    def test_group_boundary(self):
        parts = self.emit()
        self.assertEqual(list(parts), ["Prologue", "ChainBase", "Chain0", "Chain1", "Sequence"])
        self.assertIn("a.stack + 48#64", parts["ChainBase"])
        self.assertIn("h.frame.subspan 32", parts["Chain0"])
        self.assertIn("log3.append log6", parts["Chain0"])
        self.assertIn("rowsCtChild rowsCtLeaf live start", parts["Chain1"])
        self.assertIn("reg20 live", parts["Chain1"])
        self.assertIn("group1 k good det code h rows rowsCtChild rowsCtLeaf live6 at6", parts["Sequence"])
        self.assertIn("log6.append log9", parts["Sequence"])
        self.assertEqual(sum(s.count(".chainReturn ") for s in parts.values()), 3)

    def test_stack_anchor_after_another_register_write(self):
        self.rows[1] = Row(8, "orr", (1, 0, 0, 0, 31, 8), "next", ())
        self.rows[2] = Row(20, "addImm", (1, 20, 31, 16, 0), "next", ())
        base = self.emit()["ChainBase"]
        self.assertIn("unfold b0_g_3", base)
        self.assertNotIn("unfold b0_g_2", base)

    def test_late_stack_anchor_across_groups(self):
        child = self.plans["ct_child"]
        self.plans["ct_child"] = replace(child, spec=replace(child.spec, scalars=()))
        self.rows[5] = Row(26, "addImm", (1,26,31,8,0), "next", ())
        self.rows[7] = Row(0, "orr", (1,0,26,0,31,0), "next", ())
        parts = self.emit()
        base = parts["ChainBase"]
        self.assertNotIn("i = 26", base.split("def extended")[0])
        self.assertIn("a.stack + 40#64", base)
        self.assertIn("have before : Extended", parts["Chain0"])
        self.assertIn("live : Extended", parts["Chain1"])
        self.assertIn("reg26 live", parts["Chain1"])
        self.assertIn("(forget live9)", parts["Sequence"])
        self.rows[8] = self.rows[5]
        with self.assertRaisesRegex(ValueError, "overlapping"):
            self.emit()

    def test_reject_invalid_group(self):
        with self.assertRaisesRegex(ValueError, "positive"):
            self.emit(0)
        self.plan = replace(self.plan, depth=64)
        with self.assertRaisesRegex(ValueError, "insufficient"):
            self.emit()

    def test_reject_gap_or_clobber(self):
        self.rows[4] = replace(self.rows[4], word=20, fields=(1, 0, 20, 0, 31, 20))
        with self.assertRaises(ValueError):
            self.emit()
        self.rows[6] = self.rows[4]
        with self.assertRaisesRegex(ValueError, "incomplete"):
            self.emit()
