# SPDX-License-Identifier: Apache-2.0
"""Byte producer planning, including old input snapshots and partial writes."""
from itertools import product
from types import SimpleNamespace
import unittest

from .versions import Effect, Source, Span, block_pairs, plan, preserve, read, reader, slot, store


def at(start, length=8, *, root=0, stride=0):
    return Span(root, start, stride, length)


def materialize(p):
    return [(piece.at, piece.src_off + j) for piece in p.parts for j in range(piece.size)]


class VersionTests(unittest.TestCase):
    def test_in_place_two_operands_and_return(self):
        dest = at(-48, 32)
        effects = [Effect(0, dest, "old")]
        a = plan(dest, effects)
        b = plan(dest, effects)
        effects.append(Effect(1, dest, "new"))
        result = plan(dest, effects)
        self.assertEqual(a, b)
        self.assertEqual([p.value for p in a.parts], ["old"])
        self.assertEqual([p.value for p in result.parts], ["new"])
        self.assertFalse(result.gaps)

    def test_stale_read_after_overlapping_store(self):
        request = at(-8)
        effects = [Effect(0, request, "old"), Effect(4, at(-7, 1), "changed")]
        p = plan(request, effects)
        self.assertFalse(p.gaps)
        self.assertEqual([(x.off, x.size, x.at, x.src_off) for x in p.parts],
                         [(0, 1, 0, 0), (1, 1, 4, 0), (2, 6, 0, 2)])
        self.assertEqual([tuple(s.at for s in x.skips) for x in p.parts], [(4,), (), (4,)])
        self.assertNotEqual(materialize(p), materialize(plan(request, effects[:1])))

    def test_scratch_invalidates_only_the_overlap(self):
        p = plan(at(0), [Effect(1, at(-1, 12), "a"), Effect(2, at(2, 4))])
        self.assertEqual([(g.off, g.size, g.at) for g in p.gaps], [(2, 4, 2)])
        self.assertEqual(materialize(p), [(1, 1), (1, 2), (1, 7), (1, 8)])

    def test_unknown_address_and_refresh(self):
        loc = at(5)
        older = [Effect(0, loc, "x"), Effect(1, None)]
        self.assertIn("unresolved write", plan(loc, older).gaps[0].reason)
        self.assertIn("unresolved read", plan(None, older).gaps[0].reason)
        self.assertFalse(plan(loc, older + [Effect(2, loc, "y")]).gaps)

    def test_separation_evidence(self):
        a, b = at(4), at(4, root=1)
        writes = [Effect(1, a, "x"), Effect(2, b, "y")]
        self.assertIn("possible alias", plan(a, writes).gaps[0].reason)
        for result in (False, True):
            self.assertTrue(plan(a, writes, exclude=lambda effect, frag: result).gaps)
        p = plan(a, writes, exclude=lambda effect, frag: "sep")
        self.assertFalse(p.gaps)
        self.assertEqual(p.parts[0].skips[0].proof, "sep")

    def test_stride_and_exclusive_count(self):
        read = at(0, stride=8)
        effects = [Effect(0, read, "table"), Effect(1, at(120), "last")]
        self.assertFalse(plan(read, effects, count=15).gaps)
        self.assertIn("iteration", plan(read, effects, count=16).gaps[0].reason)
        self.assertFalse(plan(None, (), count=0).gaps)
        self.assertFalse(plan(at(2, 0), ()).parts)
        self.assertFalse(plan(read, [Effect(0, read, "v"), Effect(1, at(8, stride=8))],
                              count=2**55).gaps)

    def test_read_from_structured_inputs(self):
        req = dict(root=0, span=dict(off=-5, stride=0, size=8), mode="read")
        expr = SimpleNamespace(source="root", width=64, off=-5, stride=0, root=0)
        access = SimpleNamespace(ea=expr, size=8, write=True)
        self.assertEqual(plan(req, [Effect(0, access, 0)]).parts[0].size, 8)
        expr.width = 32
        self.assertTrue(plan(access, ()).gaps)
        with self.assertRaises(ValueError):
            plan(at(0), (), count=-1)
        with self.assertRaises(ValueError):
            at(0, -1)

    def test_small_overlays_against_byte_model(self):
        for x, y, n, m in product(range(-4, 6), range(-4, 6), range(5), range(5)):
            events = [Effect(0, at(-2, 9), "entry"), Effect(1, at(x, n), "a"),
                      Effect(2, at(y, m), "b")]
            expected = {}
            for event in events:
                for j in range(event.window.size):
                    expected[event.window.off + j] = event.at, j
            p = plan(at(0, 5), events)
            self.assertFalse(p.gaps)
            self.assertEqual(materialize(p), [expected[j] for j in range(5)])

    def test_symbolic_skip_against_enumerated_iterations(self):
        for off, stride, steps in product(range(-10, 11), range(-6, 7), range(1, 8)):
            a = at(0, 3, stride=1)
            b = at(off, 2, stride=stride)
            p = plan(a, [Effect(0, a, "x"), Effect(1, b, "y")], count=steps)
            clash = any(i < off + stride*i + 2 and off + stride*i < i + 3 for i in range(steps))
            kept = not p.gaps and all(x.at == 0 for x in p.parts)
            self.assertEqual(kept, not clash)

    def test_joint_frame(self):
        slot = at(-8)
        writes = [Effect(8, at(-96, 64)), Effect(8, at(-16, 8)), Effect(8, at(0, 4, root=2))]
        self.assertTrue(preserve(slot, writes, "post.frame").gaps)
        result = preserve(slot, writes, "post.frame", exclude=lambda e, r: "external")
        self.assertFalse(result.gaps)
        self.assertEqual(result.term.count("Apart.offset"), 2)
        self.assertLess(result.term.index("(-96)"), result.term.index("(-16)"))
        self.assertLess(result.term.index("(-16)"), result.term.index("external"))
        self.assertIn("post.frame", result.term)
        self.assertIsNone(preserve(slot, [Effect(1, None)], "h").term)
        self.assertIsNone(preserve(slot, [Effect(3, at(-15))], "h").term)
        self.assertIsNone(preserve(slot, [Effect(4, at(2**64 - 8))], "h").term)
        self.assertFalse(preserve(slot, [Effect(3, at(0))], "h").gaps)
        self.assertFalse(preserve(slot, [Effect(3, at(0, 0))], "h").gaps)
        self.assertTrue(preserve(at(0, stride=1), writes, "h", count=4).gaps)
        with self.assertRaises(ValueError):
            preserve(slot, [], "h", count=0)

    def test_word_terms(self):
        output = store("t.V", "p + 8", 16, "pair16 a b")
        self.assertIn("wordView.ofPatch", output.view)
        self.assertIn("Effect.ofWord", output.frame)
        self.assertIn(output.view, read(output.view, "h.normal", "h.low"))
        with self.assertRaises(ValueError):
            store("t.V", "p", -1, "d")

    def test_saved_slot(self):
        def write(i, off, size):
            return Effect(i, at(off, size), (store("V", f"a{i}", size, f"x{i}"), f"h{i}"))

        writes = [write(1, -32, 16), write(2, -16, 16), write(3, -8, 8)]
        reg = lambda i, lane: f"reg{i}_{lane}"
        for off, source in ((-32, "reg1_0"), (-24, "reg1_1"), (-16, "reg2_0"), (-8, "reg3_0")):
            result = slot(off, writes, reg=reg)
            self.assertFalse(result.gaps)
            self.assertIn(source, result.term)
        self.assertIsNone(slot(-32, writes + [write(4, -31, 1)], reg=reg).term)
        self.assertIsNone(slot(-8, writes, reg=lambda *_: None).term)
        self.assertIsNone(slot(-16, writes + [write(4, 2**64-16, 8)], reg=reg).term)
        with self.assertRaises(ValueError):
            slot(-8, writes + writes, reg=reg)

    def test_read_callback(self):
        r = reader([Source(32, pair="buf"), Source(32, present="there", grant="g"),
                    Source(32, word="initial", grant="g", same="saved"),
                    Source(32, pair="prior", same=lambda off, n: f"keep {off} {n}")])
        self.assertIn("(buf).pair 16", r(0, 16, 16))
        self.assertIn("Present.slice", r(1, 3, 8))
        self.assertIn("SameOn.slice", r(2, 0, 16))
        self.assertIn("keep 16 16", r(3, 16, 16))
        for i, start, n in ((0, 17, 16), (0, 0, 8), (1, -1, 1), (2, 0, 0)):
            with self.assertRaises(ValueError):
                r(i, start, n)
        with self.assertRaises(ValueError):
            Source(8, word="w")

    def test_pair_block(self):
        def step(root, off, write=False):
            ea = SimpleNamespace(source="root", width=64, root=root, off=off, stride=0)
            return SimpleNamespace(access=SimpleNamespace(ea=ea, size=16, lane_size=8, write=write))

        steps = [step(1, 16), step(0, -32, True), step(1, 0), step(0, -16)]
        roots = {0: {"size": 64}, 1: {"size": 32}}
        def sources(i, root):
            return Source(roots[root]["size"], pair=f"buf{i}", same="carry" if i else None)
        b = block_pairs(steps, roots, sources, 0, 4)
        self.assertEqual(b.words, {0, 2, 3})
        self.assertLess(b.bindings.index("(buf0).pair 16"), b.bindings.index("(buf2).pair 0"))
        self.assertIn("(buf3).pair 48", b.bindings)
        self.assertIn("addr2", b.read(2, "V", "a", "16", "x"))
        with self.assertRaises(ValueError):
            b.read(1, "V", "a", "16", "x")
        steps[0].access.ea.stride = 1
        with self.assertRaises(ValueError):
            block_pairs(steps, roots, sources, 0, 4)

    def test_decoded_block_carries_in_order(self):
        from .saved import block_stores
        from .test_transfer import listing
        from .transfer import trace
        from ..emit_block import render_blocks
        from ..render import EmitConfig, Span as TextSpan

        rows = listing(0xa9bf7bfd, 0xa9410c22, 0xa9010c22, 0xa9401424, 0xd65f03c0)
        steps = trace(rows)
        steps_info = {}
        render_blocks(EmitConfig("Test.Gen", "Test.Gen"),
                      TextSpan("Mixed", "mixed", 4, 4, "T", "t", ""), 0, rows,
                      snapshot_steps=steps_info)
        stores = block_stores(steps_info[0], steps, lambda i: f"va{i}")
        roots = {0: dict(size=32, span="stack", reg="spEq"),
                 2: dict(size=32, span="inputSpan", apart="sep", reg="regEq")}
        sources = {2: Source(32, pair="buf")}
        result = block_pairs(steps, roots, sources, 0, 4, stores=stores)
        self.assertNotIn("va2", result.bindings)
        self.assertEqual(result.read(1, "", "", 16, "").count("Effect.keep"), 1)
        last = result.read(3, "", "", 16, "")
        self.assertEqual(last.count("Effect.keep"), 2)
        self.assertLess(last.index("Effect.keep"), last.index("asPair"))
        self.assertIn("Apart.subranges", last)
        self.assertIn("Apart.offset", last)
        for bad in (stores[:1], stores[::-1]):
            with self.assertRaisesRegex(ValueError, "history"):
                block_pairs(steps, roots, sources, 0, 4, stores=bad)
        clash = trace(listing(0xa9010c22, 0xa9411424))
        with self.assertRaisesRegex(ValueError, "refreshed"):
            block_pairs(clash, roots, sources, 0, 2,
                        stores=[Effect(0, clash[0].access, stores[1].value)])
