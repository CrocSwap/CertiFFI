# SPDX-License-Identifier: Apache-2.0
"""Arrays ending at zero. Check the text and the refusals without running Lean."""
import contextlib
import io
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

from . import memory
from .test_open_door import program, RET

D = "(d : roArray U8 @ x0 until 0)"
LIMIT = "(d : roArray U8 @ x0 until 0 max n) (n : U64 @ x1)"
S = "struct Slots size 16 align 16 [buf : U64 @ 0]\n"
BYTE = 0x39400000


def header(args=D):
    return f"memory {args} returns U32 @ x0"


def generate(source, words, *options):
    with tempfile.TemporaryDirectory() as folder:
        root = Path(folder)
        elf = root / "f.elf"
        elf.write_bytes(program({"f": words + [RET]}))
        desc = root / "f.mem"
        desc.write_text(source)
        (root / "OpenDoor" / "f").mkdir(parents=True)
        args = ["memory", "--function", "f", "--memory", str(desc), "--elf", str(elf), "--out", folder]
        with contextlib.redirect_stdout(io.StringIO()), patch.object(sys, "argv", args + list(options)):
            memory.main()
        name = "Example" if "--example" in options else "Memory"
        return (root / "OpenDoor" / "f" / f"{name}.lean").read_text()


class UntilTests(unittest.TestCase):
    def test_widths(self):
        for size, word in [(1, BYTE), (2, 0x79400000), (4, 0xb9400000), (8, 0xf9400000)]:
            with self.subTest(size=size):
                text = generate(header().replace("U8", f"U{size*8}"), [word])
                for token in [f"d : List (BitVec {size*8})", f"⟨{size}, .reg 0, .upTo [(0, 0)] none, .read⟩",
                              "EndsAt [(0, 0)] none before last", "in0 : 0 < m.d.length", "call.d_given.count",
                              "Call.d_first (call : Call E s m0) : 0 < m0.d.length",
                              "Call.d_next", "Call.d_last", "Call.d_before", "Call.d_ends"]:
                    self.assertIn(token, text)
                self.assertNotIn("Call.d_bound", text)

    def test_limit(self):
        text = generate(header(LIMIT.replace("x1", "x7")), [BYTE])
        for token in [".upTo [(0, 0)] (some (.reg 7))", "EndsAt [(0, 0)] (some s.regs.gpr[7].toNat)",
                      "room : 0 < s.regs.gpr[7].toNat", "room : i + 1 < s.regs.gpr[7].toNat",
                      "Call.d_bound", "theorem prove_at", "model m0 s.regs.gpr[7]"]:
            self.assertIn(token, text)

    def test_two(self):
        text = generate(header(f"{D} (b : roArray U16 @ x1 until 0)"), [BYTE, 0x79400022])
        self.assertEqual(text.count("private theorem zeroEnd"), 1)
        self.assertIn("in1 : 0 < m.b.length", text)
        self.assertIn("Call.d_next", text)
        self.assertIn("Call.b_next", text)

    def test_without_elf(self):
        src = header("(n : U64 @ x3) (d : roArray U32 @ x0 until 0 max n)")
        text = memory.Writer("f", memory.read(src), src, "R").text()
        self.assertIn(".upTo [(0, 0)] (some (.reg 3))", text)
        self.assertIn("Call.d_next", text)

    def test_load_past_first_still_needs_proof(self):
        text = generate(header(), [0x39400400])
        self.assertIn("in0 : 1 < m.d.length", text)

    def test_examples(self):
        self.assertIn("[9, 16], some 0", generate(header(), [BYTE], "--example"))
        for n, expected in [(2, "[9, 16], none"), (3, "[9, 16, 23], none"), (30, "[9, 16], some 0")]:
            text = generate(header(LIMIT), [BYTE], "--example", "--value", f"n={n}")
            self.assertIn(expected, text)
            self.assertIn("rw [number1]", text)
        self.assertIn("[9, 16], some 0", generate(header(LIMIT), [BYTE], "--example"))
        with self.assertRaisesRegex(SystemExit, "ordinary call"):
            generate(header(LIMIT), [BYTE], "--example", "--value", "n=1")

    def test_bad_array(self):
        for old, new in [("roArray", "rwArray"), ("roArray", "outArray"), ("U8", "I8"),
                         ("until 0", "until 1"), ("x0", "l.buf"), ("x0", "sp"),
                         ("until 0", "until 0 or null"), ("x0", "x0 or null")]:
            with self.subTest(new=new), self.assertRaisesRegex(SystemExit, "until.*not supported"):
                memory.read(header().replace(old, new))

    def test_bad_limit(self):
        for ty in ["U8", "U16", "U32", "I32", "I64"]:
            with self.subTest(ty=ty), self.assertRaisesRegex(SystemExit, "all 64 bits"):
                memory.read(header(LIMIT.replace("U64", ty)))
        with self.assertRaisesRegex(SystemExit, "U64 argument"):
            memory.read(header(LIMIT.replace("max n", "max missing")))
        with self.assertRaisesRegex(SystemExit, "holds an address"):
            memory.read(header(LIMIT.replace("x1", "x0")))

    def test_combinations(self):
        for tail, reason in [("stack 16 calls other", "calls"), ("stack 16 assumes other", "assumes"),
                             ("stack 16", "own stack"), ("constants price : U8 length 32", "constant tables"),
                             ("variables ro count : U64", "variables")]:
            with self.subTest(tail=tail), self.assertRaisesRegex(SystemExit, "until.*" + reason):
                memory.read(header() + " " + tail)
        for place, reason in [("sp", "arguments at sp"), ("x1 or null", "or null"), ("tab[idx]", "table read by an index")]:
            with self.subTest(place=place), self.assertRaisesRegex(SystemExit, "until.*" + reason):
                memory.read(S + header(f"{D} (q : roStruct Slots @ {place})"))

    def test_wide(self):
        for word in [0x79400000, 0xb9400000, 0xf9400000]:
            with self.subTest(word=word), self.assertRaisesRegex(SystemExit, "wider than one element"):
                generate(header(), [word])
        with self.assertRaisesRegex(SystemExit, "wider than one element"):
            generate(header(), [0xb9400000], "--any-address", "0")

    def test_vector(self):
        with self.assertRaisesRegex(SystemExit, "vector registers"):
            generate(header(), [0x3dc00000])
