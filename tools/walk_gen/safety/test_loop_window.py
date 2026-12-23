# SPDX-License-Identifier: Apache-2.0
"""Independent variations of direction, data width and scheduling."""
from dataclasses import replace
import unittest

from ..encodings import Row, edges
from .loop_skeleton import Unsupported, discover
from .loop_window import windows


def loop(setup, body):
    stop = len(setup) + len(body) + 3
    ops = [("cbz", 1, stop, 2), *setup, *body, ("subsImm", 1, 2, 2, 1, 0),
           ("condBranch", (-(len(body) + 1)) % (1 << 19), 1), ("ret", 30)]
    return [Row(0, op, tuple(fields), *edges(i, op, fields))
            for i, (op, *fields) in enumerate(ops)]


def analyze(rows):
    return windows(rows, discover(rows), count_reg=2)


class WindowTests(unittest.TestCase):
    def test_post_index_and_write(self):
        rows = loop([], [("ldrbPost", 1, 4, 7), ("strbPost", 1, 3, 7)])
        rd, wr = analyze(rows).values()
        self.assertEqual((rd.terms, rd.start(8, 6), rd.write), (((4, 1),), 6, False))
        self.assertEqual((wr.terms, wr.start(8, 6), wr.write), (((3, 1),), 6, True))

    def test_end_relative(self):
        rows = loop([("subImm", 1, 7, 0, 1, 0)], [("strbReg", 2, 3, 0, 7, 9)])
        window, = analyze(rows).values()
        self.assertEqual(window.terms, ((0, 1),))
        self.assertEqual([window.start(5, j) for j in range(5)], [4, 3, 2, 1, 0])
        self.assertIn("↑(n : Nat)", window.slice("n"))
        with self.assertRaises(ValueError):
            window.start(0, 0)
        with self.assertRaises(ValueError):
            window.start(5, 5)

    def test_reordered_fields_and_biased_base(self):
        for order in [(0, 4, 8), (8, 4, 0), (4, 0, 8)]:
            for stride in (16, 24, 48):
                rows = loop([("addImm", 1, 5, 0, 8, 0)],
                            [("ldur", int(d == 8), (d-8) % 512, 5, 6) for d in order]
                            + [("addImm", 1, 5, 5, stride, 0)])
                for w, d in zip(analyze(rows).values(), order, strict=True):
                    self.assertEqual((w.terms, w.stride, w.offset), (((0, 1),), stride, d))
                    self.assertEqual(w.start(7, 6), 6*stride + d)
                    self.assertEqual(w.align, 8 if d == 8 else 4)
                    self.assertEqual(w.root("g", "sp"), "((g)[0])")

    def test_negative_post_pair_alignment(self):
        rows = loop([], [("ldpPost", 1, 126, 8, 4, 9)])
        w, = analyze(rows).values()
        self.assertEqual((w.size, w.align, w.stride), (16, 8, -16))

    def test_only_one_path_reads_payload(self):
        rows = loop([], [("ldrU", 0, 0, 5, 6), ("cbz", 0, 2, 6),
                         ("ldrU", 1, 1, 5, 8), ("addImm", 1, 5, 5, 16, 0)])
        key, extra = analyze(rows).values()
        self.assertEqual(key.paths, (0, 1))
        self.assertEqual(len(extra.paths), 1)
        self.assertIn(extra.word, discover(rows).paths[extra.paths[0]])

    def test_program_path_indices(self):
        from .loop_paths import paths

        rows = loop([], [("ldrU", 0, 0, 5, 6), ("cbz", 0, 2, 6),
                         ("ldrU", 1, 1, 5, 8), ("addImm", 1, 5, 5, 16, 0)])
        sk = discover(rows)
        segments = paths(rows, sk)
        key, extra = windows(rows, sk, paths=segments).values()
        self.assertEqual(len(key.paths), 4)
        self.assertEqual(len(extra.paths), 2)
        for w in key, extra:
            self.assertEqual({segments[i].kind for i in w.paths}, {"back", "exit"})
            for i, segment in enumerate(segments):
                self.assertEqual(i in w.paths, w.word in segment.words)
        with self.assertRaises(Unsupported):
            windows(rows, sk, paths=segments[::-1])

    def test_early_stop_skips_write(self):
        from .loop_paths import paths

        rows = loop([], [("ldrhU", 0, 4, 6), ("cbz", 0, 5, 6),
                         ("strhU", 0, 3, 6), ("addImm", 1, 4, 4, 2, 0)])
        sk = discover(rows)
        segments = paths(rows, sk)
        rd, wr = windows(rows, sk, paths=segments).values()
        early, = set(rd.paths) - set(wr.paths)
        self.assertEqual(segments[early].kind, "exit")
        self.assertEqual(segments[early].words, (1, 2, 7))
        self.assertEqual({segments[i].kind for i in wr.paths}, {"back", "exit"})

    def test_stale_cursor_and_invalid_count(self):
        rows = loop([], [("ldrbPost", 1, 4, 7)])
        sk = discover(rows)
        with self.assertRaises(Unsupported):
            windows(rows, replace(sk, cursors=()))
        with self.assertRaises(Unsupported):
            windows(rows, sk, count_reg=31)

    def test_nonzero_entry(self):
        body = loop([], [("ldrbPost", 1, 4, 7)])
        rows = [Row(0, "ret", (30,), "indirect", ())]
        rows.extend(replace(r, targets=tuple(t+1 for t in r.targets)) for r in body)
        window, = windows(rows, discover(rows, 1), count_reg=2).values()
        self.assertEqual((window.word, window.terms, window.stride), (2, ((4, 1),), 1))

    def test_unknown_setup_cannot_supply_origin(self):
        rows = loop([("ldrU", 1, 0, 0, 4)], [("ldrbPost", 1, 4, 7)])
        with self.assertRaises(Unsupported):
            analyze(rows)
