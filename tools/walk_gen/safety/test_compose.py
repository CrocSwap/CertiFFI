# SPDX-License-Identifier: Apache-2.0
"""Differential checks on decoded listings and their path contracts."""
from dataclasses import replace
import re
import unittest

from ..encodings import decode
from ..compose_cases import listing, fold
from .compose import compose, ENCODINGS, Gap


def swap(rows, i):
    """Interchange two independent fallthroughs within one basic block."""
    rows = list(rows)
    a, b = rows[i:i+2]
    if a.flow != "next" or b.flow != "next" or any(
            i+1 in r.targets for r in rows if r.flow != "next"):
        raise ValueError("control boundary")
    steps = {s.word: s for block in compose(rows).blocks for s in block.steps}
    left, right = steps[i], steps[i+1]
    if (left.writes & (right.reads | right.writes) or right.writes & left.reads
            or left.flags_out and right.flags_out
            or left.access and right.access and (a.tag.startswith("st") or b.tag.startswith("st"))):
        raise ValueError("dependent instructions")
    rows[i:i+2] = b, a
    return tuple(decode("input", j, r.word, ENCODINGS) for j, r in enumerate(rows))


def rename(rows, old, new):
    """Rename an internal register to a fresh one without touching immediates."""
    fields = {"orr": (2, 4, 5), "subsShift": (2, 4, 5), "addShift": (2, 4, 5),
              "eorShift": (2, 4, 5), "madd": (1, 2, 3, 4), "movz": (3,),
              "cbz": (2,), "condBranch": (), "jump": (), "ret": (0,)}
    for t in ("addImm", "subImm", "subsImm"):
        fields[t] = (1, 2)
    for t in ("ldrbReg", "strbReg"):
        fields[t] = (0, 3, 4)
    for t in ("ldrbPost", "strbPost", "ldrPost", "ldur", "ldrU"):
        fields[t] = (-2, -1)
    if not (2 <= old < 18 and 8 <= new < 18):
        raise ValueError("reserved register")
    steps = {s.word: s for block in compose(rows).blocks for s in block.steps}
    first = next((steps[i] for i in sorted(steps) if old in steps[i].reads | steps[i].writes), None)
    if first is None or old in first.reads:
        raise ValueError("expected a scratch register")
    ops = []
    for row in rows:
        args = list(row.fields)
        for j in fields[row.tag]:
            if args[j] == new:
                raise ValueError("register already live")
            if args[j] == old:
                args[j] = new
        ops.append((row.tag, *args))
    result = tuple(listing(*ops, encodings=ENCODINGS))
    if result == tuple(rows):
        raise ValueError("unused register")
    return result


def check_paths(test, rows, head, expected):
    """Expected segments contain every word including the terminal return."""
    program = compose(rows)
    test.assertEqual(program.skeleton.head if program.skeleton else None, head)
    test.assertCountEqual([(p.kind, p.words) for p in program.paths], expected)
    test.assertEqual(set(program.returns), {i for i, r in enumerate(rows) if r.tag == "ret"})
    texts = []
    for path in program.paths:
        text = program.render(path)
        words = path.words
        terminal = bool(words and rows[words[-1]].tag == "ret")
        complete = program.render(path, finish=True)
        test.assertEqual("theorem finish " in complete, terminal)
        if terminal:
            test.assertIn(f"Finish.atRet (i := {words[-1]})", complete)
            test.assertIn(f"Run E (k + {path.cost})", complete)
        body = words[:-1] if terminal else words
        stop = words[-1] if terminal else head
        start = words[0] if words else stop
        test.assertEqual(path.cost, len(words))
        test.assertIn(f"RecordedContractN plan E P {len(body)} (site img {start}) (site img {stop})", text)
        test.assertEqual(tuple(map(int, re.findall(r"^def after(\d+) ", text, re.M))), body)
        edges, loads, needs = [], [], []
        for i, dst in zip(body, (*body[1:], stop)):
            row = rows[i]
            test.assertIn(dst, row.targets)
            if row.flow != "next":
                edges.append((i, dst))
            if row.flow == "branch":
                needs.append(f"guard{i}")
                taken = str(dst == row.targets[0]).lower()
                test.assertRegex(text, rf"\(guard{i} : [^\n]+ = {taken}\)")
            if row.tag.startswith(("ld", "st")):
                if row.tag.startswith("ld"):
                    loads.append(f"d{i}")
                needs.extend((f"span{i}", f"perm{i}"))
                test.assertIn(f"(span{i} : SpanAt ", text)
                permission = "ReadOK" if row.tag.startswith("ld") else "WriteNormalOK"
                test.assertIn(f"(perm{i} : {permission} ", text)
        test.assertEqual(path.edges, tuple(edges))
        test.assertEqual(program.arguments(path), tuple(loads + needs))
        texts.append(text)
    return texts


class ComposeTests(unittest.TestCase):
    def test_straight(self):
        rows = listing(("movz", 1, 0, 7, 8), ("movz", 1, 0, 4, 9), ("ret", 30))
        for code in (rows, swap(rows, 0), rename(rows, 8, 15)):
            check_paths(self, code, None, [("straight", (0, 1, 2))])
        with self.assertRaises(ValueError):
            swap(rows, 1)
        with self.assertRaises(ValueError):
            rename(rows, 8, 9)
        with self.assertRaises(Gap):
            compose([rows[0], replace(rows[-1], word=0)])

    def test_loop(self):
        rows = listing(*fold())
        with self.assertRaisesRegex(ValueError, "dependent"):
            swap(rows, 3)
        expected = [("skip", (0, 1, 2, 7)), ("enter", (0, 1, 2)),
                    ("back", (3, 4, 5, 6)), ("exit", (3, 4, 5, 6, 7))]
        for code in (rows, swap(rows, 0), swap(rows, 4), rename(rows, 8, 15)):
            check_paths(self, code, 3, expected)

    def test_standalone(self):
        from .compose_listing import emit
        rows = listing(("ret", 30), ("movz", 1, 0, 7, 8))
        program = compose(rows)
        text = emit(program, "Check", probes=True)
        self.assertIn("| 1 => .movz", text)
        self.assertIn("Finish.atRet (i := 0)", text)
        self.assertIn("#print axioms Check.path0.finish", text)
        self.assertNotIn("theorem finish", emit(program, "Check", finish=False))
        with self.assertRaises(ValueError):
            emit(program, "bad\nnamespace")

    def test_flags_and_branch_edges(self):
        ret = ("ret", 30)
        branch = ("condBranch", 2, 1)
        rows = listing(branch, ret, ret)
        with self.assertRaisesRegex(Gap, "word 0 condBranch .*unbound NZCV"):
            compose(rows, inputs={})
        self.assertEqual(len(compose(rows, inputs={"NZCV": "fl"}).paths), 2)
        rows = listing(("cbz", 1, 3, 0), branch, ret, ret)
        with self.assertRaisesRegex(Gap, "word 1 condBranch .*unbound NZCV"):
            compose(rows, inputs={"NZCV": "fl", 0: "x"})
        with self.assertRaisesRegex(Gap, "coincident successors"):
            compose(listing(("cbz", 1, 1, 0), ret))

    def test_scalar_preconditions(self):
        ret = decode("input", 1, 0xd65f03c0, ENCODINGS)
        flags = {"csinc", "adc", "adcs", "sbc", "sbcs", "csel", "csinv", "csneg"}
        words = [base for tag, base, _, _ in ENCODINGS if tag in flags]
        self.assertEqual(len(words), len(flags))
        for word in words:
            row = decode("input", 0, word, ENCODINGS)
            with self.assertRaisesRegex(Gap, "unbound NZCV"):
                compose((row, ret), inputs={0: "x"})
            compose((row, ret), inputs={0: "x", "NZCV": "fl"})
        words = (0x9240001f, 0x9240fc00, 0x52c00020, 0x8bc10000,
                      0x72e00020, 0x0b018000, 0x4a018000, 0x12400000)
        for word in words:
            row = decode("input", 0, word, ENCODINGS)
            for inputs in (None, {0: "x", "NZCV": "fl"}):
                with self.subTest(word=hex(word), inputs=inputs), self.assertRaises(Gap) as ctx:
                    compose((row, ret), inputs=inputs)
                self.assertEqual((ctx.exception.word, ctx.exception.tag, ctx.exception.phase),
                                 (0, row.tag, "step"))
        for word in (0x92400000, 0x52800020, 0x8b810000, 0xcac10000):
            compose((decode("input", 0, word, ENCODINGS), ret))

    def test_loop_cases(self):
        from ..compose_cases import compare_bytes, copy, fill, pointer_fold, rotated, split
        from .compose_listing import emit
        for ops in (copy(), copy(up=True), fill(), compare_bytes(), pointer_fold(),
                    split(), rotated(), fold()):
            with self.subTest(ops=ops):
                program = compose(listing(*ops, encodings=ENCODINGS))
                source = emit(program, "Cases", probes=True)
                self.assertEqual(source.count("theorem body "), len(program.paths))
                self.assertEqual(source.count("theorem finish "),
                                 sum(path.returns for path in program.paths))
                self.assertTrue(program.windows)
                for i, window in program.windows.items():
                    self.assertEqual(window.paths, tuple(j for j, path in enumerate(program.paths)
                                                        if i in path.words))
