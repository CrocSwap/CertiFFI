# SPDX-License-Identifier: Apache-2.0
"""Compare the executable emitter registry with Lean and exercise each entry."""
import ast
from dataclasses import replace
from pathlib import Path
import re
import unittest

from ..encodings import decode
from ..kernel_encodings import ALL_ENCODINGS
from .compose import BY_HAND, SIGNING, Gap, _step, compose, scalar
from .compose_listing import emit
from .linked import _page_row
from .loop_memory import OPEN_FRAME
from .loop_pair import moved
from .scalar import operation
from .step_table import TABLE
from .transfer import memory, writes, writes_flags


WALK = Path(__file__).resolve().parents[3] / "CertiFFI/Card/Walk"
# `more` holds the forms of `MoreOp`. They are for proofs by hand; the generator refuses them.
NO_STEP = {"br", "blr", "more"}
# The steps of OpStepPairMoved.lean have no row in TABLE: `loop_pair.moved` chooses them, only for the paths of a proof by hand.
# Nor has the step of OpStepXzr.lean (LDR to the zero register, from the stack): `loop_memory.step` chooses it, only for the paths of a proof by hand.
PAIRS_BY_HAND = {"stepLdpPostX", "stepLdpPostW", "stepLdpPreW", "stepStpPostW", "stepLdrUXzr"}
# Names in the library for instructions with vector registers. The certificate tool refuses them all; see tools/open_door/vectors.py.
VECTORS = {"ldpV", "ldpVPost", "stpV", "ldrVPost", "strVPost", "strVReg", "vec", "plain"}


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
        self.assertFalse((NO_STEP | VECTORS) & TABLE.keys())
        self.assertEqual(tags, TABLE.keys() | NO_STEP | VECTORS)
        rules = set()
        for path in (*(p for p in WALK.glob("OpStep*.lean") if not p.name.startswith("OpStepVector")), WALK / "Divide.lean", WALK / "Pac/Empty.lean", WALK / "Pac/Function.lean"):
            names = re.findall(r"\btheorem\s+(step\w+)", path.read_text())
            rules.update(name.removesuffix("Timed") for name in names)
        table = {name for entry in TABLE.values() for name in entry.rules}
        self.assertFalse(PAIRS_BY_HAND & table)
        self.assertEqual(rules, table | PAIRS_BY_HAND)
        pair = example("ldpPost")       # its pointer is X1, not SP
        for tag in sorted(NO_STEP):
            with self.assertRaisesRegex(ValueError, f"^no recorded step theorem for {tag}$"):
                _step(0, replace(pair, tag=tag))
        self.assertTrue(moved(pair))
        with self.assertRaisesRegex(ValueError, "needs a supported pair base"):
            _step(0, pair)
        self.assertEqual(_step(0, pair, frame=OPEN_FRAME).rule, "loop_pair.render")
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
                             ("mrs msr msrImm sb", "envelope")):
            for tag in tags.split():
                with self.subTest(tag=tag), self.assertRaisesRegex(Gap, reason) as ctx:
                    _page_row("test", 2, example(tag).word)
                self.assertEqual((ctx.exception.word, ctx.exception.tag), (2, tag))

    def test_by_hand_only(self):
        """Every certify line reads its function through `load_image`, which refuses these unless it is asked."""
        self.assertEqual(set(BY_HAND), {"bti", *SIGNING})
        for tag in BY_HAND:
            with self.subTest(tag=tag):
                word = example(tag).word
                with self.assertRaisesRegex(Gap, f"^instruction 2 of test is {tag}.*, which the compiler adds for branch protection. The tool gives no pass") as ctx:
                    _page_row("test", 2, word)
                self.assertEqual((ctx.exception.word, ctx.exception.tag), (2, tag))
                self.assertEqual(_page_row("test", 2, word, by_hand=True).tag, tag)
        tools = Path(__file__).resolve().parents[2]
        def asks(node):     # load_image(..., by_hand=...) or other=... under any name of the module, or with ** where nobody sees what is passed
            return (isinstance(node, ast.Call) and getattr(node.func, "attr", getattr(node.func, "id", "")) == "load_image"
                    and any(k.arg in (None, "by_hand", "other") for k in node.keywords))
        texts = {str(p.relative_to(tools)): p.read_text() for p in tools.rglob("*.py")}
        asking = {name for name, text in texts.items() if "load_image" in text and any(map(asks, ast.walk(ast.parse(text))))}
        # The files of open_door only: what they write goes through Lean and `check`, and is no certificate. No file of the generator may ask.
        self.assertEqual(asking, {"open_door/paths.py", "open_door/memory_ways.py", "open_door/test_check.py", "open_door/test_shared_libraries.py", "open_door/ranges.py"})
        self.assertEqual([a for a in sorted(asking) if not a.startswith("open_door/")], [])

    def test_sturb_reached_and_dead(self):
        row = decode("store", 0, 0x381f93ff, ALL_ENCODINGS)
        ret = example("ret")
        text = emit(compose([row, ret]), "Store")
        self.assertIn("ByteAccess.recordSturb", text)
        self.assertIn("ByteAccess.storeByte", text)
        self.assertIn("stack0 :", text)
        self.assertIn("BitVec.ofInt 64 (-7)", text)
        row = decode("store", 1, row.word, ALL_ENCODINGS)
        self.assertEqual(compose([ret, row]).returns, (0,))

    def test_recorded_steps(self):
        for tag, entry in TABLE.items():
            with self.subTest(tag=tag):
                row = example(tag)
                if tag in ("stpPre", "ldpPost"):
                    # These timed lemmas require a 64-bit pair with SP as base.
                    row = decode("stack", 0, row.word | (31 << 5), ALL_ENCODINGS)
                if tag == "strPre":
                    # Only the prologue store of X30 is accepted, inside a frame.
                    row = decode("stack", 0, 0xf81f0ffe, ALL_ENCODINGS)
                if entry.mode == "system":
                    info = scalar(0, row, "t")
                    self.assertIn(info["step"]("ok", 1).split()[0], entry.rules)
                    with self.assertRaisesRegex(ValueError, "envelope"):
                        _step(0, row)
                elif entry.mode == "call":
                    with self.assertRaisesRegex(ValueError, "callee contract"):
                        _step(0, row)
                elif tag == "clz":
                    # Only the paths of a proof by hand take it. No certificate has it.
                    with self.assertRaisesRegex(ValueError, "no recorded step theorem for clz"):
                        _step(0, row)
                    with self.assertRaisesRegex(Gap, "no recorded step theorem for clz"):
                        compose([row, example("ret")])
                    step = _step(0, row, frame=OPEN_FRAME)
                    self.assertEqual((step.rule, step.access), ("stepClzTimed", None))
                    self.assertIn("stepClz", entry.rules)
                    self.assertEqual((step.flags_in, step.flags_out), (entry.flags_in, entry.flags_out))
                elif entry.mode == "sign":
                    self.assertIn(tag, SIGNING)
                    self.assertEqual(_step(0, row).rule, f"Recorded.{tag}At")
                    # No certify line states what the signing key must be, so none may pass.
                    with self.assertRaisesRegex(Gap, "The tool gives no pass for a function with it"):
                        compose([row, example("ret")])
                else:
                    framed = tag == "strPre"
                    step = _step(0, row, frame=framed)
                    self.assertTrue(step.rule)
                    # A rule name alone does not exercise the path renderer.
                    tail = 0 if tag == "ret" else max(row.targets)
                    program = compose([row] + [example("ret")] * tail,
                                      inputs={30: "lr", 31: "sp"} if framed else None)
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
                if tag == "clz":        # refused by name, as in test_recorded_steps
                    with self.assertRaisesRegex(Gap, "missing register value reduction"):
                        operation(0, row, "g", values)
                    continue
                expr, proof = operation(0, row, "g", values)
                self.assertTrue(expr.strip())
                self.assertTrue(proof.strip())
