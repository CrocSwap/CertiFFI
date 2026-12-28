# SPDX-License-Identifier: Apache-2.0
"""The messages that name compiler flags or library routines."""
from pathlib import Path
import re
import struct
from tempfile import TemporaryDirectory
import unittest

from . import flags, linked, matrix
from .loop_skeleton import _need

ROOT = Path(__file__).resolve().parents[3]
BASE, RET = 0x80000000, 0xD65F03C0
ONE = "This version cannot use one for this library routine"


def adrp(pages):
    return 0x90000010 | (pages & 3) << 29 | (pages >> 2) % 2**19 << 5


def program(callee=0x300, names=(("memset", 10, 0x500),), stub=None, slot=0x3010, entry=0x500, kind=1032, branch=0x94000000):
    """`top` at 0x200 calls `callee`. A stub there loads its target from `slot`, and one relocation fills the slot."""
    data = bytearray(0x800)
    struct.pack_into("<2I", data, 0x200, branch | (callee - 0x200) // 4, RET)
    struct.pack_into("<5I", data, 0x300, *(stub or (adrp(3), 0xF9400211 | 2 << 10, 0x91004210, 0xD61F0220, RET)))
    strings, symbols = b"\0", bytes(24)
    for name, type_, at in (("top", 2, 0x200), *names):
        symbols += struct.pack("<IBBHQQ", len(strings), 0x10 | type_, 0, 1, BASE + at, 8)
        strings += name.encode() + b"\0"
    parts = {}
    for key, blob in (("rela", struct.pack("<QQQ", BASE + slot, kind, BASE + entry)), ("symbols", symbols), ("strings", strings)):
        parts[key] = len(data), len(blob)
        data += blob + bytes(-len(blob) % 8)
    table = len(data)
    for section in ((0,) * 10, (0, 1, 6, BASE + 0x200, 0x200, 0x600, 0, 0, 4, 0), (0, 4, 2, 0, *parts["rela"], 3, 5, 8, 24),
                    (0, 2, 0, 0, *parts["symbols"], 4, 1, 8, 24), (0, 3, 0, 0, *parts["strings"], 0, 0, 1, 0),
                    (0, 1, 3, 0, 0, 8, 0, 0, 8, 0)):
        data += struct.pack("<IIQQQQIIQQ", *section)
    data[:64] = b"\x7fELF\x02\x01\x01" + bytes(9) + struct.pack(
        "<HHIQQQIHHHHHH", 2, 183, 1, BASE + 0x200, 64, table, 0, 64, 56, 1, 64, 6, 0)
    data[64:120] = struct.pack("<IIQQQQQQ", 1, 5, 0, BASE, BASE, 0x800, 0x800, 0x1000)
    return bytes(data)


class FlagTests(unittest.TestCase):
    def refusal(self, data, name="top"):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "image.elf"
            path.write_bytes(data)
            with self.assertRaises(ValueError) as caught:
                linked.load_image(path, [name])
        return str(caught.exception)

    def named(self, *names, **more):
        return self.refusal(program(names=[(n, 2, 0x300) for n in names], **more))

    def test_library_routines(self):
        for names in (["memset"], ["memcpy"], ["memmove"], ["__libc_memset", "memset"], ["__libc_memcpy"]):
            with self.subTest(names):
                text, name = self.named(*names), names[-1].removeprefix("__libc_")
                self.assertIn(f"in top: calls {name}, which has no certify line in this file. {ONE}", text)
                self.assertIn(flags.KEEP_LOOPS, text)
                self.assertIn("array of fixed length, `[u64; 70]`", text)
        for name in ("strlen", "wcslen"):
            with self.subTest(name):
                text = self.named(name)
                self.assertIn(f"calls {name}, which has no certify line in this file. {ONE}", text)
                self.assertIn("so the compiler flags of the guide do not help", text)
        for name, more in (("memcmp", ()), ("bcmp", ()), ("memcmp", ("__memcmpeq",))):
            with self.subTest(name, more=more):
                text = self.named(name, *more)
                self.assertIn(f"calls {name}, which has no certify line in this file. {ONE}", text)
                self.assertNotIn("-fno", text)
        self.assertIn("calls memset, which has no", self.named("memset", branch=0x14000000))

    def test_copies_made_by_gcc(self):
        for name in ("both.constprop.0", "both.isra.12", "both.part.0", "both.constprop.0.isra.0"):
            with self.subTest(name):
                text = self.named(name)
                self.assertIn(f"calls {name}, which has no certify line in this file and cannot have one, because of its name", text)
                self.assertIn(f"often a copy of `both` that gcc made with other parameters. Adding all three of {flags.ONE_COPY} to", text)

    def test_other_functions(self):
        for names in (["strcmp"], ["__memcpy_chk"], ["mine"], ["alias", "other"], ["mine.cold"], ["x.isra"]):
            with self.subTest(names):
                text = self.named(*names)
                self.assertIn(f"calls {' or '.join(names)}, which has no certify line in this file. If you wrote this function, "
                              "add one before the caller", text)
                self.assertNotIn("-fno", text)
        # Without a name, or without a symbol, there is nothing to say about the function.
        for names in ([""], []):
            with self.subTest(names):
                self.assertIn("target 0x80000300 is not the entry of a function in the ELF", self.named(*names, kind=0))

    def test_functions_chosen_at_the_start(self):
        load = 0xF9400211 | 2 << 10
        for name, more in (("plain", {}), ("BTI", dict(stub=(0xD503245F, adrp(3), load, 0x91004210, 0xD61F0220))),
                           ("page before", dict(stub=(adrp(-1), load, 0, 0, 0), slot=-0xff0))):
            with self.subTest(name):
                self.assertIn(f"in top: calls memset, which has no certify line in this file. {ONE}", self.refusal(program(**more)))
        text = self.refusal(program(names=[("memchr", 10, 0x500)]))
        self.assertIn("calls memchr, which the program chooses when it starts (IFUNC, as in glibc). So this file does not say "
                      "which code runs, and the call cannot be certified", text)
        # Whatever does not fit, today's text stays.
        for name, more in (("other slot", dict(slot=0x3018)), ("other relocation", dict(kind=1025)), ("no symbol", dict(entry=0x508)),
                           ("no stub", dict(stub=(RET,) * 5)), ("other register", dict(stub=(adrp(3) | 1, load, 0, 0, 0))),
                           ("end of the segment", dict(callee=0x7f0)), ("outside", dict(callee=0x900))):
            with self.subTest(name):
                self.assertRegex(self.refusal(program(**more)), "target 0x[0-9a-f]+ is not the entry of a function in the ELF$")
        self.assertIn("memset is chosen when the program starts (IFUNC, as in glibc). So this file does not say which code runs, "
                      "and neither a certify line nor a proof by hand can name it", self.refusal(program(), "memset"))

    def test_vector_instructions(self):
        for word in (0x4F000400, 0x1E602820, 0x3DC00000):
            with self.subTest(hex(word)):
                text = matrix.vector(f"ambiguous walker form at bump[0] {word:#010x}")
                self.assertTrue(text.startswith(". This is a vector or floating-point instruction, and these are not supported. "))
                self.assertIn(flags.KEEP_LOOPS, text)
        self.assertEqual(matrix.vector("ambiguous walker form at bump[0] 0x91000400"), "")

    def test_several_loops(self):
        with self.assertRaises(ValueError) as caught:
            _need(False, f"expected one loop, found 2. {flags.UNROLLED}")
        self.assertIn("found 2. Often the compiler has unrolled a loop", str(caught.exception))
        self.assertIn(flags.KEEP_LOOPS, str(caught.exception))

    def test_the_guide_has_the_same_flags(self):
        guide = (ROOT / "docs/MATRIX.md").read_text()
        block = re.search(r"### Compiler flags\n.*?```\n(.*?)```", guide, re.S)[1]
        self.assertEqual(block, re.sub("(?m)^  ", "", flags.KEEP_LOOPS.lstrip("\n")))
        self.assertIn("`" + flags.ONE_COPY, guide)
        self.assertIn('See "Compiler flags" in docs/MATRIX.md', flags.GUIDE)


if __name__ == "__main__":
    unittest.main()
