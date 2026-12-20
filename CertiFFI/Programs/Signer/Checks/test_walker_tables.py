# SPDX-License-Identifier: Apache-2.0
"""Exercise the walker generator against the pinned live image and malformed copies."""
import argparse
import json
from pathlib import Path
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE))
from generate import INPUTS, read_verified
import factsloc
import walker_tables as wt


class WalkerTests(unittest.TestCase):
    def test_registry(self):
        tags = set()
        for tag, value, mask, layout in wt.ENCODINGS:
            self.assertNotIn(tag, tags)
            tags.add(tag)
            self.assertEqual(value & mask, value)
            for other, rhs, fixed, _ in wt.ENCODINGS:
                if other != tag:
                    self.assertNotEqual((value ^ rhs) & mask & fixed, 0, (tag, other))
            with self.assertRaises(ValueError):
                wt.opcode_mask(layout + layout)

    def test_spans_and_fields(self):
        seen = set()
        for spec in wt.SPANS:
            entry, rows = wt.listing(self.img, spec)
            self.assertEqual(len(rows), spec.count)
            for i, row in enumerate(rows):
                seen.add(row.tag)
                self.assertEqual(row.word.to_bytes(4, "little"), self.img.read(entry + 4*i, 4))
        self.assertEqual(seen, {tag for tag, *_ in wt.ENCODINGS})

    def test_reject_late_unknown_without_output(self):
        spec = wt.SPANS[-1]
        addr, _ = wt.listing(self.img, spec)
        n = spec.count - 1
        raw = bytearray(self.img.d)
        seg, = [s for s in self.img.loads if s["vaddr"] <= addr < s["vaddr"] + s["filesz"]]
        offset = seg["off"] + addr - seg["vaddr"] + 4 * n
        raw[offset:offset+4] = bytes(4)
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaisesRegex(ValueError, rf"{spec.symbol}\[{n}\] {0:#010x}"):
                wt.generate(factsloc.Img(bytes(raw)), Path(tmp))
            self.assertFalse(list(Path(tmp).iterdir()))

    def test_reject_wrong_system_operand(self):
        span = next(s for s in wt.SPANS if s.symbol == wt.ALLOC)
        _, rows = wt.listing(self.img, span)
        i, = [i for i, row in enumerate(rows) if row.tag == "mrs"]
        with self.assertRaisesRegex(ValueError, "system register"):
            wt.decode(span.symbol, i, rows[i].word ^ (1 << 5))

    def test_edges(self):
        for n in (19, 26):
            self.assertEqual(wt.signed(1 << (n - 1), n), -(1 << (n - 1)))
            self.assertEqual(wt.signed((1 << n) - 1, n), -1)
        blocks = {s.name: wt.listing(self.img, s) for s in wt.SPANS}
        self.assertEqual(len(wt.free_path(blocks)), 30)
        free = {k: blocks[k] for k in ("FreeObj", "LocalFree")}
        start = free["FreeObj"][0]
        for bad in ((), (True, True), (True, False, True, False, False, False, True)):
            with self.assertRaises(ValueError):
                wt.follow(free, start, bad)
        with self.assertRaisesRegex(ValueError, "overlapping"):
            wt.follow({"a": blocks["Alloc"], "b": blocks["Alloc"]}, start, ())
        for forward in (True, False):
            data = blocks["Memmove"]
            front, body, (last,) = wt.loop_parts(data, (False, False, forward))
            self.assertEqual(data[1][body[-1]].targets, (body[0], last))
            for n in (1, 2, 7):
                choices = [False, False, forward] + [True] * (n - 1) + [False]
                trace = wt.follow({"Memmove": data}, data[0], choices)
                self.assertEqual([i for _, i in trace], front + body * n + [last])

    def test_byte_loops(self):
        blocks = {s.name: wt.listing(self.img, s) for s in wt.SPANS}
        for name, tags in (("Memcpy", ["ldrbPost", "strbPost"]), ("Memset", ["strbPost"])):
            data = blocks[name]
            rows = data[1]
            last = len(rows) - 1
            self.assertEqual([i for _, i in wt.follow({name: data}, data[0], (True,))], [0, last])
            front, body, end = wt.loop_parts(data, (False,))
            self.assertEqual((front, body[0], end), ([0, 1], 2, [last]))
            self.assertEqual([rows[i].tag for i in body[:len(tags)]], tags)
            for n in (1, 2, 9):
                trace = wt.follow({name: data}, data[0], [False] + [True] * (n - 1) + [False])
                self.assertEqual([i for _, i in trace], front + body * n + end)
            for i in body[:len(tags)]:
                imm, rn, rt = rows[i].fields
                self.assertEqual(imm, 1)
                clash = rows[i].word & ~0x1F | rn
                with self.assertRaisesRegex(ValueError, "writeback overlap"):
                    wt.decode(name, i, clash)
                # SP as base with the zero register as data is not an overlap.
                self.assertEqual(wt.decode(name, i, rows[i].word | 0x3FF).fields[1:], (31, 31))
        text = wt.render_byte_loop("Memcpy", blocks["Memcpy"])
        self.assertIn("def postIndexed : List Nat := [2, 3]", text)

    def test_scan_loop(self):
        data = wt.listing(self.img, next(s for s in wt.SPANS if s.name == "Strlen"))
        rows = data[1]
        self.assertEqual([r.tag for r in rows],
                         ["orr", "ldrbPost", "cbnz", "subShift", "subImm", "ret"])
        front, body, tail = wt.loop_parts(data, ())
        self.assertEqual((front, body, tail), ([0], [1, 2], [3, 4, 5]))
        for n in (1, 2, 9):
            trace = wt.follow({"Strlen": data}, data[0], [True] * (n - 1) + [False])
            self.assertEqual([i for _, i in trace], front + body * n + tail)
        text = wt.render_byte_loop("Strlen", data)
        self.assertNotIn("theorem zero", text)
        self.assertIn("else if k < 1 + 2 * n then 1 + (k - 1) % 2 else 3 + (k - (1 + 2 * n))", text)
        self.assertIn("def sites (n : Nat) := chain (site n) 0 (3 + 2 * n)", text)
        self.assertIn("def postIndexed : List Nat := [1]", text)

    def test_wide_scan(self):
        data = wt.listing(self.img, next(s for s in wt.SPANS if s.name == "Wcslen"))
        rows = data[1]
        self.assertEqual(len(rows), 30)
        self.assertEqual([i for i, r in enumerate(rows) if r.flow == "branch"], [4, 11, 13, 16, 18])
        choices, cycle, exits = wt.SCANS["Wcslen"]
        self.assertEqual([i for _, i in wt.follow({"Wcslen": data}, data[0], (True,))],
                         [0, 1, 2, 3, 4, 28, 29, 20, 21])
        front, body = list(range(10)) + [17, 18], list(range(10, 19))
        tails = {"Exit18": [19, 20, 21], "Exit11": [10, 11, 22, 23, 24],
                 "Exit13": [10, 11, 12, 13, 25, 26, 27],
                 "Exit16": [10, 11, 12, 13, 14, 15, 16, 20, 21]}
        self.assertEqual(set(exits), set(tails))
        for label, leave in exits.items():
            self.assertEqual(wt.exit_parts(data, choices, cycle, leave), (front, body, tails[label]))
            for n in (0, 1, 2, 5):
                trace = wt.follow({"Wcslen": data}, data[0], (*choices, *cycle * n, *leave))
                self.assertEqual([i for _, i in trace], front + body * n + tails[label])
        text = wt.render_scan("Wcslen", data)
        self.assertEqual(text.count("theorem skip"), 4)
        self.assertEqual(text.count("def final"), 3)
        self.assertIn("else if k < 12 + 9 * n then 10 + (k - 12) % 9 else final (k - (12 + 9 * n))", text)
        self.assertIn("else if k < 12 + 9 * n then 10 + (k - 12) % 9 else 19 + (k - (12 + 9 * n))", text)
        # A wrong name for the way out is refused.
        wrong = dict(wt.SCANS)
        wrong["Wcslen"] = (choices, cycle, {"Exit11": (False,)})
        saved, wt.SCANS = wt.SCANS, wrong
        try:
            with self.assertRaisesRegex(ValueError, "misnamed exit"):
                wt.render_scan("Wcslen", data)
        finally:
            wt.SCANS = saved

    def test_calls_and_returns(self):
        blocks = {s.name: wt.listing(self.img, s) for s in wt.SPANS}
        start = blocks["IsCanonical"][0]
        decisions = (True, False, False, *wt.FREE_DECISIONS)
        path = wt.follow(blocks, start, decisions)
        self.assertEqual(len(path), 140)
        self.assertEqual([i for k, i in path if k == "LessThanBit"], list(range(35)))
        self.assertEqual([i for k, i in path if k == "Alloc"], list(range(27)))
        self.assertEqual([(k, i) for k, i in path if k in ("FreeObj", "LocalFree")],
                         wt.free_path(blocks))
        self.assertEqual(len(wt.follow(blocks, start, (False,))), 15)
        del blocks["Alloc"]
        with self.assertRaisesRegex(ValueError, "edge leaves"):
            wt.follow(blocks, start, decisions)

    def test_deterministic(self):
        with tempfile.TemporaryDirectory() as a, tempfile.TemporaryDirectory() as b:
            def render(root):
                wt.generate(self.img, root)
                return {f.relative_to(root): f.read_bytes() for f in root.rglob("*.lean")}

            first = render(Path(a))
            self.assertTrue(first)
            self.assertEqual(first, render(Path(b)))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--elf", type=Path, required=True)
    args = cli.parse_args()
    pin = json.loads((INPUTS / "recipe.json").read_text())["sha256"]
    WalkerTests.img = factsloc.Img(read_verified(args.elf, pin))
    unittest.main(argv=[sys.argv[0]])
