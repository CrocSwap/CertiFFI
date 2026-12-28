# SPDX-License-Identifier: Apache-2.0
"""Synthetic AArch64 paths. No particular binary or symbol is assumed."""
import unittest

from ..encodings import Row
from .saved import Binding, analyze
from .transfer import trace


def op(tag, *fields):
    return Row(0, tag, fields, "next", ())


SAVE = op("stpPre", 1, 124, 30, 31, 29)
LOAD = op("ldpPost", 1, 4, 30, 31, 29)
RET = op("ret", 30)
BL = op("bl", 4)


def plan(*rows, frame=32, keeps=(), preserved=(31,)):
    calls = {i: preserved for i, row in enumerate(rows) if row.tag == "bl"}
    return analyze(rows, trace(rows, calls=calls), calls=calls, frame=frame, keeps=keeps)


class SavedTests(unittest.TestCase):
    def test_pair_restore_and_link(self):
        p = plan(SAVE, BL, LOAD, RET, keeps=(29,))
        self.assertFalse(p.gaps)
        self.assertIn(Binding(30, off=-24), p.before[2])
        self.assertNotIn(Binding(30, reg=30), p.before[2])
        self.assertEqual(p.inferred, {29, 30})
        self.assertEqual([n.off for n in p.needs if n.kind == "preserve"], [-32, -24])

    def test_caller_saved_and_clobbered(self):
        self.assertIn(2, plan(RET, frame=0).inferred)
        p = plan(SAVE, BL, LOAD, RET, keeps=(2,), preserved=(2, 31))
        self.assertFalse(p.gaps)
        self.assertEqual(plan(SAVE, BL, LOAD, RET, keeps=(2,)).gaps[0].src, 2)
        self.assertTrue(plan(BL, RET, frame=0, preserved=(30,31)).gaps)

    def test_partial_overlap(self):
        p = plan(SAVE, op("strbU", 9, 31, 1), BL, LOAD, RET)
        self.assertEqual([(n.word,n.kind,n.src) for n in p.gaps], [(1,"overlap",30)])

    def test_split_frame_single(self):
        p = plan(SAVE, op("subImm",1,31,31,48,0), op("strU",1,2,31,19),
                 BL, op("ldrU",1,2,31,19), op("addImm",1,31,31,48,0),
                 LOAD, RET, frame=80, keeps=(19,))
        self.assertFalse(p.gaps)
        self.assertIn(Binding(19,off=-64),p.before[3])
        self.assertNotIn(Binding(19,off=-64),p.after[5])

    def test_width_and_depth(self):
        self.assertEqual(plan(SAVE, LOAD, RET, frame=16).gaps[0].kind,"stack")
        p = plan(op("orr",0,0,2,0,31,2),RET,frame=0,keeps=(2,))
        self.assertEqual(p.gaps[0].src,2)

    def test_alias_requires_preservation(self):
        p = plan(SAVE,op("strU",1,0,1,2),BL,LOAD,RET)
        self.assertEqual([n.window()["span"]["off"] for n in p.needs
                          if n.kind == "preserve" and n.word==1],[-32,-24])

    def test_projection(self):
        from .saved import establish, project
        p = plan(SAVE, BL, LOAD, RET, preserved=(19,31))
        live = establish(p,1,sp="hs",reg=lambda r,j: "rfl",slot=lambda r,k: None)
        self.assertEqual([n.off for n in live.gaps],[-24,-32])
        self.assertIsNone(live.term)
        args = dict(live="h",child="hc",pc="pc",writes=(),frame="hf")
        gap = project(p,1,mask=(31,),**args)
        self.assertEqual(gap.gaps[0].reg,19)
        self.assertIsNone(gap.term)
        ok = project(p,1,mask=(19,31),**args)
        self.assertIn("Live.project",ok.term)
        self.assertEqual(ok.term.count("Preserved.cons"),2)
        with self.assertRaises(ValueError):
            project(p,0,mask=(19,31),**args)

    def test_child_window(self):
        from .saved import project
        from .versions import Effect
        p = plan(SAVE, BL, LOAD, RET)

        def run(off, size, root=0):
            window = {"root": root, "span": {"off": off, "stride": 0, "size": size}}
            return project(p, 1, live="h", child="hc", pc="pc", mask=(31,),
                           writes=[Effect(1, window)], frame="hf")

        self.assertIn("Apart.offset", run(-64, 32).term)
        self.assertEqual([g.src for g in run(-64, 33).gaps], [29])
        self.assertEqual([g.src for g in run(-24, 1).gaps], [30])
        self.assertIsNone(run(-64, 32, root=1).term)

    def test_first_block(self):
        from .saved import establish_block
        from .versions import Effect, store
        rows = (SAVE, BL, LOAD, RET)
        p = plan(*rows)
        access = trace(rows, calls={1: (31,)})[0].access
        w = Effect(0, access, (store("V", "va", 16, "data"), "hva"))
        args = dict(sp="spEq", gpr=lambda i: "g", writes=[w])
        out = establish_block(p, 1, reg=lambda i, src, j: "rfl", **args)
        self.assertFalse(out.gaps)
        for j in (29, 30):
            self.assertIn(f"storeReg (g) {j}#5", out.term)
        fail = establish_block(p, 1, reg=lambda i, src, j: "rfl" if i or j != 30 else None,
                               **args)
        self.assertIsNone(fail.term)
        self.assertEqual([g.src for g in fail.gaps], [30])
        with self.assertRaises(ValueError):
            establish_block(p, 2, reg=lambda *args: "rfl", **args)

    def test_block_stores(self):
        from ..emit_block import _emit_step_info
        from .saved import block_stores
        rows = [SAVE, op("strU", 1, 2, 31, 19), op("strbU", 24, 31, 1)]
        steps = trace(rows)
        info = []
        for i, row in enumerate(rows):
            pre = ("g", "sp", "fl", f"(view {i})")
            step = _emit_step_info(0, i, row, *pre[:3], False, pre[-1])
            info.append((i, step, pre, None))
        effects = block_stores(info, steps, lambda i: f"va{i}")
        self.assertEqual([e.window.size for e in effects], [16, 8, 1])
        self.assertIn("IsaWitness.Release.Export.KitStp.stpLE", effects[0].value[0].view)
        self.assertIn("Sail.BitVec.castWidth", effects[1].value[0].view)
        self.assertEqual(effects[2].value[1], "va2")
        with self.assertRaises(ValueError):
            block_stores(info, steps, lambda i: None)

    def test_capture_preserves_output(self):
        from ..emit_block import render_blocks
        from ..render import EmitConfig, Span
        from .saved import block_stores
        from .test_transfer import listing
        rows = listing(0xa9bf7bfd, 0x910003fd, 0xa8c17bfd, 0xd65f03c0)
        cfg = EmitConfig("Test.Gen", "Test.Gen")
        span = Span("Frame", "frame", 4, 4, "T", "t", "")
        captured = {}
        plain = render_blocks(cfg, span, 0, rows)
        requested = render_blocks(cfg, span, 0, rows, snapshot_steps=captured)
        self.assertEqual(plain, requested)
        writes = block_stores(captured[0], trace(rows), lambda i: "hva")
        self.assertEqual([e.at for e in writes], [0])
        self.assertEqual(captured[0][1][2][0], "g")

    def test_entry_separation(self):
        from .saved import buffer_exclusion
        from .versions import Effect, Span
        roots = {0: dict(size=32, reg="h.sp", span="h.stack"),
                 1: dict(size=16, reg="h.r", span="h.buf", apart="h.apart")}
        exclude = buffer_exclusion(roots)
        slot = Span(0, -8, 0, 8)
        write = Effect(1, Span(1, 8, 0, 8))
        self.assertIn("h.apart", exclude(write, slot))
        self.assertIsNone(exclude(write, Span(0, -7, 0, 8)))
        self.assertIsNone(exclude(Effect(1, Span(1, 9, 0, 8)), slot))
        self.assertIsNone(exclude(Effect(1, Span(1, 0, 1, 8)), slot))
        roots[1]["apart"] = None
        self.assertIsNone(exclude(write, slot))

    def test_resume(self):
        from .equations import projections
        from .saved import between, initial, resume
        from ..emit_block import render_blocks
        from ..render import EmitConfig, Span
        from .test_transfer import listing
        rows = listing(0xa9bf7bfd, 0x94000001, 0xaa1303e2, 0x94000001, 0xa8c17bfd, 0xd65f03c0)
        calls = {1: (19, 31), 3: (19, 31)}
        steps = trace(rows, calls=calls)
        p = analyze(rows, steps, calls=calls, frame=16, keeps=(19,))
        captured = {}
        render_blocks(EmitConfig("Test.Gen", "Test.Gen"),
                      Span("Frame", "frame", 6, 6, "T", "t", ""),
                      0, rows, snapshot_steps=captured)
        block = next(b for b in captured.values() if b and b[0][0] == 2)
        eq = projections(rows, steps, block)
        out = resume(p, 1, 3, live="prev", equations=eq)
        self.assertFalse(out.gaps)
        roots = {0: dict(size=16)}
        self.assertEqual(out, between(p, 1, 3, snapshots=block, steps=steps,
                                      roots=roots, live="prev"))
        entry = initial(p, 1, snapshots=captured[0], steps=steps, roots=roots)
        self.assertFalse(entry.gaps)
        self.assertIn("savedSP", entry.term)
        with self.assertRaises(ValueError):
            initial(p, 3, snapshots=block, steps=steps, roots=roots)
        self.assertIn("resumeG2", out.term)
        self.assertIn("Live.regEq (prev) 19 19", out.term)
        self.assertIn("Live.slotEq (prev) 30 (-8)", out.term)
        with self.assertRaises(ValueError):
            resume(p, 1, 4, live="prev", equations=eq)

    def test_machine_return(self):
        from .saved import returned
        from .versions import Span, Effect
        p = plan(SAVE, BL, LOAD, RET, preserved=(19, 31))
        args = dict(live="pre", before="h", after="h2", ret="ret",
                    roots={0: dict(size=128, reg="hs", span="span")})
        scratch = Effect(1, Span(0, -128, 0, 32))
        dst = Effect(1, Span(0, -64, 0, 32))
        ok = returned(p, 1, effects=(dst, scratch), **args)
        self.assertIn("sameSlot", ok.term)
        self.assertNotIn(".lr", ok.term)
        overlap = Effect(1, Span(0, -64, 0, 33))
        self.assertIsNone(returned(p, 1, effects=(overlap, scratch), **args).term)
        read = returned(p, 1, effects=(), readonly="same", **args)
        self.assertIn("sameRead", read.term)
        with self.assertRaises(ValueError):
            returned(p, 1, effects=(dst,), **args)

    def test_return_row(self):
        from .saved import return_row
        p = plan(SAVE, BL, LOAD, RET, preserved=(19, 31))
        args = dict(live="pre", before="h", after="h2", ret="ret",
                    roots={0: dict(size=128, reg="hs", span="span")})
        row = dict(word=1, sp=-32, depth=32, windows=[])
        self.assertFalse(return_row(p, row, scratch_output=32, **args).gaps)
        with self.assertRaises(ValueError):
            return_row(p, row, readonly="eq", **args)
        with self.assertRaises(ValueError):
            return_row(p, row, scratch_output=33, **args)
        with self.assertRaises(ValueError):
            return_row(p, dict(row, sp=-16), scratch_output=32, **args)
        w = dict(root=0, span=dict(off=-32, stride=0, size=1), mode="write", guard=0)
        row["windows"] = [w]
        self.assertIsNone(return_row(p, row, **args).term)
        w["guard"] = 1
        with self.assertRaises(ValueError):
            return_row(p, row, **args)
