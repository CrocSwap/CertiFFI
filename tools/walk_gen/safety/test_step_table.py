# SPDX-License-Identifier: Apache-2.0
"""Compare the executable emitter registry with Lean and exercise each entry."""
from pathlib import Path
import re
import unittest

from ..encodings import decode
from ..kernel_encodings import ALL_ENCODINGS
from .compose import Gap, _step, compose, scalar
from .compose_listing import emit
from .linked import _page_row
from .scalar import operation
from .step_table import TABLE
from .transfer import memory, writes, writes_flags


WALK = Path(__file__).resolve().parents[3] / "CertiFFI/Card/Walk"
NO_STEP = {"br", "blr", "ldpPre"}


def example(tag):
    """Encode a legal form with distinct register operands before decoding."""
    _, base, _, layout = next(e for e in ALL_ENCODINGS if e[0] == tag)
    fields = {(31, 1): 1, (30, 1): 1, (0, 5): 3, (5, 5): 1, (16, 5): 2,
              (10, 5): 4, (13, 3): 3, (22, 1): 1, (10, 1): 1,
              (5, 19): 2, (5, 14): 2, (0, 26): 2, (10, 6): 1,
              (5, 16): 7, (12, 9): 8, (10, 12): 1, (15, 7): 2}
    special = {"ret": (30,), "mrs": (1, 3, 4, 2, 5, 3), "msr": (1, 3, 4, 2, 5, 3),
               "msrImm": (3, 1, 2), "ldrbPost": (1, 1, 3), "strbPost": (1, 1, 3)}
    args = special.get(tag, tuple(fields.get(f, 0) for f in layout))
    word = base + sum(x << start for x, (start, _) in zip(args, layout))
    return decode("coverage", 0, word, ALL_ENCODINGS, allow_dit_sys=True)


class Coverage(unittest.TestCase):
    def test_lean_inventory(self):
        decl = (WALK / "Listing.lean").read_text().split("inductive Op where")[1]
        tags = set(re.findall(r"^\s*\|\s+(\w+)", decl.split("def Op.form")[0], re.M))
        self.assertFalse(NO_STEP & TABLE.keys())
        self.assertEqual(tags, TABLE.keys() | NO_STEP)
        rules = set()
        for path in WALK.glob("OpStep*.lean"):
            names = re.findall(r"\btheorem\s+(step\w+)", path.read_text())
            rules.update(name.removesuffix("Timed") for name in names)
        self.assertEqual(rules, {name for entry in TABLE.values() for name in entry.rules})
        for module, prefix, name in (("IndexedLoad", "IndexedRead", "stepIndexedLoad"),
                                     ("Unscaled", "OffsetRead", "stepOffsetLoad")):
            text = (WALK / (module + ".lean")).read_text()
            family = set(re.findall(r"\bdef " + prefix + r"\.(\w+)", text))
            self.assertEqual(family, {t for t, e in TABLE.items() if name in e.rules})

    def test_effects(self):
        for tag, entry in TABLE.items():
            with self.subTest(tag=tag):
                row = example(tag)
                self.assertEqual(row.tag, tag)
                mem = memory(row)
                self.assertEqual(mem is not None, entry.mode == "memory")
                self.assertEqual(writes(row), entry.writes(row, mem))
                self.assertEqual(writes_flags(row), entry.flags_out)
                if entry.mode == "scalar":
                    self.assertEqual(writes(row), {3})
                if entry.mode == "memory":
                    base, _, lanes, off, wb = mem
                    self.assertEqual(base, 1)
                    reads = {1, 2} if off is None else {1}
                    if tag.startswith("st"):
                        reads.update(lanes)
                    self.assertEqual(entry.reads(row, mem), reads)
                    dest = set(lanes) if tag.startswith("ld") else set()
                    self.assertEqual(writes(row), dest | ({1} if wb is not None else set()))

    def test_page_gaps(self):
        for tags, reason in (("br blr", "target set"), ("bl", "callee contract"),
                             ("mrs msr msrImm sb", "envelope"),
                             ("ldpPre", "step theorem")):
            for tag in tags.split():
                with self.subTest(tag=tag), self.assertRaisesRegex(Gap, reason) as ctx:
                    _page_row("test", 2, example(tag).word)
                self.assertEqual((ctx.exception.word, ctx.exception.tag), (2, tag))

    def test_sturb_gap_only_on_reached_instructions(self):
        row = decode("store", 0, 0x381f93ff, ALL_ENCODINGS)
        ret = example("ret")
        with self.assertRaisesRegex(Gap, "STURB recorded") as ctx:
            compose([row, ret])
        self.assertEqual((ctx.exception.word, ctx.exception.tag), (0, "sturb"))
        row = decode("store", 1, row.word, ALL_ENCODINGS)
        self.assertEqual(compose([ret, row]).returns, (0,))

    def test_recorded_steps(self):
        for tag, entry in TABLE.items():
            with self.subTest(tag=tag):
                row = example(tag)
                if tag in ("stpPre", "ldpPost"):
                    # These timed lemmas require a 64-bit pair with SP as base.
                    row = decode("stack", 0, row.word | (31 << 5), ALL_ENCODINGS)
                if entry.mode == "system":
                    info = scalar(0, row, "t")
                    self.assertIn(info["step"]("ok", 1).split()[0], entry.rules)
                    with self.assertRaisesRegex(ValueError, "envelope"):
                        _step(0, row)
                elif tag == "sturb":
                    with self.assertRaisesRegex(ValueError, "STURB recorded"):
                        _step(0, row)
                elif entry.mode == "nop":
                    self.assertIn(scalar(0, row, "t")["step"]("ok", 1).split()[0], entry.rules)
                    with self.assertRaisesRegex(ValueError, "NonRaiserWord"):
                        _step(0, row)
                elif entry.mode == "call":
                    with self.assertRaisesRegex(ValueError, "callee contract"):
                        _step(0, row)
                else:
                    step = _step(0, row)
                    self.assertTrue(step.rule)
                    # A rule name alone does not exercise the path renderer.
                    tail = 0 if tag == "ret" else max(row.targets)
                    program = compose([row] + [example("ret")] * tail)
                    source = emit(program, "Coverage")
                    self.assertNotIn(".nop ⟨", source)
                    self.assertNotIn(".jump ⟨", source)
                    if row.flow == "next" and not step.access:
                        self.assertIn(step.rule + " good det", source)
                    self.assertEqual(step.flags_in, entry.flags_in)
                    self.assertEqual(step.flags_out, entry.flags_out)

    def test_register_values(self):
        for tag, entry in TABLE.items():
            if entry.mode != "scalar":
                continue
            with self.subTest(tag=tag):
                row = example(tag)
                values = {reg: f"x{reg}" for reg in entry.reads(row, None)}
                expr, proof = operation(0, row, "g", values)
                self.assertTrue(expr.strip())
                self.assertTrue(proof.strip())
