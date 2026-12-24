# SPDX-License-Identifier: Apache-2.0
"""The second ELF reader, and the kernel comparison of its words with the generated image."""
import ast
import json
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from . import elfwords, linked, test_accept
from .test_accept import BUILT, HEAD, ONE, PACKAGES, READY, cert, rendered
from .matrix import ACCEPT, decision
from .test_loader import ADD1, ADD2, RET, image

DUMP = next(filter(None, map(shutil.which, ("aarch64-linux-gnu-objdump", "llvm-objdump"))), None)
AT = 0x80000200


class ReaderTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name) / "image.elf"

    def read(self, data):
        self.path.write_bytes(data)
        return elfwords.read(self.path, ["bump"])[1]["bump"]

    def test_shares_no_code_with_the_generator(self):
        tree = ast.parse(Path(elfwords.__file__).read_text())
        names = {n.module for n in ast.walk(tree) if isinstance(n, ast.ImportFrom)}
        self.assertEqual(names, {"hashlib", "pathlib"})
        self.assertFalse([n for n in ast.walk(tree) if isinstance(n, ast.Import)])

    def test_both_readers_agree(self):
        self.assertEqual(self.read(image()), (AT, [ADD1, RET]))
        fn = linked.load_image(self.path, ["bump"])["bump"]
        self.assertEqual((fn.pc, list(fn.words)), (AT, [ADD1, RET]))

    def test_no_other_segment_on_the_pages(self):
        base, shares = 0x80000000, "bump shares a {}-byte page with another load segment"
        for name, second, page in (
                ("later file page", (5, 0x1400, base+0x400, 16, 16, 0x1000), 4096),
                ("the same bytes and permissions", (5, 0x400, base+0x400, 16, 16, 0x1000), 4096),
                ("ends inside the page", (6, 0x1f00, base-0x100, 0, 0x200, 0x1000), 4096),
                ("no file bytes, starts inside the page", (6, 0x400, base+0x400, 0, 64, 0x1000), 4096),
                ("the same, executable, other file page", (5, 0x1400, base+0x400, 0, 64, 0x1000), 4096),
                ("the same, empty", (5, 0x1400, base+0x400, 0, 0, 0x1000), 4096),
                ("the same 16 KiB page", (6, 0x1010, base+0x1010, 0, 64, 0x1000), 16384),
                ("the same 64 KiB page", (6, 0x1010, base+0x8010, 0, 64, 0x1000), 65536)):
            hint = r"\. Link with -z max-page-size=65536" if page > 4096 else ""
            with self.subTest(name), self.assertRaisesRegex(ValueError, shares.format(page) + hint + "$"):
                self.read(image(second=second))
        for name, second in (
                ("data far away", (6, 0x1400, base + 16 * 4096 + 0x1400, 16, 0x8000, 0x1000)),
                ("no file bytes, far away", (6, 0x123, base + 16 * 4096 + 0x1450, 0, 64, 1)),
                ("empty, at the start of the page", (5, 0x1000, base, 0, 0, 0x1000)),
                ("larger pages cannot map it", (6, 0x1010, base+0x2010, 16, 16, 0x1000))):
            with self.subTest(name):
                self.assertEqual(self.read(image(second=second)), (AT, [ADD1, RET]))
        for perms in (0, 1, 2, 3, 4, 6, 7):
            with self.subTest(perms=perms), self.assertRaisesRegex(ValueError, "must be readable and executable, and not writable"):
                self.read(image(perms=perms))

    def test_code_that_can_still_change(self):
        """The first reader refuses these files as well. Switched off, it would pass them."""
        far = (6, 0x1400, 0x80000000 + 16 * 4096 + 0x1400, 16, 16, 0x1000)
        def relocated(kind, target, size=24):
            data = bytearray(image())
            for at, value, width in ((4, kind, 4), (32, size, 8), (44, target, 4)):  # in the empty first section
                data[0x2000 + at:0x2000 + at + width] = value.to_bytes(width, "little")
            return bytes(data)
        def segment(kind):
            data = bytearray(image(second=far))
            data[64 + 56:64 + 60] = kind.to_bytes(4, "little")
            return bytes(data)
        dynamic, moved = "is linked dynamically or as PIE", "still has relocations for its code"
        refused = [(segment(2), dynamic), (segment(3), dynamic)]
        refused += [(relocated(kind, target), moved) for kind in (4, 9, 19) for target in (0, 1, 4)]
        for number, (data, reason) in enumerate(refused):
            with self.subTest(number), self.assertRaisesRegex(ValueError, reason):
                self.read(data)
            with self.subTest(number, reader="first"), self.assertRaisesRegex(ValueError, "relocation"):
                linked.load_image(self.path, ["bump"])
            with self.subTest(number, reader="first, switched off"), patch.object(linked, "require"):
                self.assertEqual(linked.load_image(self.path, ["bump"])["bump"].words, (ADD1, RET))
        # An object file has no program headers.
        data = bytearray(image())
        data[56:58] = bytes(2)
        with self.assertRaisesRegex(ValueError, "no single loaded extent for bump"):
            self.read(bytes(data))
        # An empty table, one for a section without code, and another kind of segment.
        for data in (relocated(4, 1, size=0), relocated(4, 2), segment(4)):
            self.assertEqual(self.read(data), (AT, [ADD1, RET]))
            self.assertEqual(linked.load_image(self.path, ["bump"])["bump"].words, (ADD1, RET))

    def test_changed_bytes_and_names(self):
        data = bytearray(image())
        data[0x200:0x204] = ADD2.to_bytes(4, "little")
        self.assertEqual(self.read(bytes(data)), (AT, [ADD2, RET]))
        with self.assertRaisesRegex(ValueError, "missing"):
            elfwords.read(self.path, ["bump", "other"])
        for data in (b"", b"\x7fELF\x01\x01", image()[:0x2100]):
            with self.subTest(size=len(data)), self.assertRaises(ValueError):
                self.read(data)

    @unittest.skipUnless(DUMP, "needs an AArch64 objdump")
    def test_against_objdump(self):
        data = bytearray(image())
        data[62:64] = (3).to_bytes(2, "little")  # objdump wants a section name table
        address, words = self.read(bytes(data))
        text = subprocess.run([DUMP, "-d", str(self.path)], text=True, capture_output=True, check=True).stdout
        rows = re.findall(r"(?m)^\s*([0-9a-f]+):\s+([0-9a-f]{8})\s", text)
        self.assertEqual([(int(a, 16), int(w, 16)) for a, w in rows],
                         [(address + 4*i, w) for i, w in enumerate(words)])


IMAGE = """import {ns}.Gen.Paths
import CertiFFI.Card.Entry.CallSafety.Certify
namespace {ns}
open CertiFFI.Card.Entry.CallSafety
namespace Demo.bump
def abi : Certify.Shape := ⟨0, none, 0, 0⟩
def scalarValue (x : BitVec 64) : BitVec 64 := x + 1#64
def Spec (_img : Image) (shape : Certify.Shape) (f : BitVec 64 → BitVec 64) : Prop :=
  shape = abi ∧ ∀ x, scalarValue x = f x
theorem prove (img : Image) (shape : Certify.Shape) (f : BitVec 64 → BitVec 64)
    (fit : shape = abi) (value : ∀ x, scalarValue x = f x) : Spec img shape f := ⟨fit, value⟩
end Demo.bump
end {ns}
"""


@unittest.skipUnless(READY and PACKAGES, "build CertiFFI.Card.Entry.CallSafety.ExitCertify first")
class CodeTests(unittest.TestCase):
    """The image as the generator writes it, compared with a request that may differ."""
    NS, _base = "Stand", test_accept.AcceptTests
    lean, compile = _base.lean, _base.compile

    def setUp(self):
        self._base.setUp(self)
        self.env["LEAN_PATH"] = ":".join(map(str, (self.dir, BUILT, *PACKAGES)))

    def ask(self, *code, symbol="bump"):
        item = dict(symbol=symbol, model="plusOne", shape=["BoundShape.mk", False, 0, ["none"], 0, 0], cases=[],
                    interrupted=False)
        item["code"] = code or "not compared"
        return decision(self.lean("--run", str(ACCEPT), "accept", self.NS, "Demo", json.dumps([item])).stdout)

    def test_code_is_compared_in_the_kernel(self):
        fn = linked._function("bump", AT, (ADD1, RET), ())
        def build(functions, change=lambda text: text):
            self.compile("Gen.Paths", "import CertiFFI.Card.Entry.CallSafety.LayoutPlan\n"
                         "import CertiFFI.Card.Entry.CallSafety.Return\n\nnoncomputable section\n"
                         + change(linked.emit_image(functions, self.NS, "Demo")) + "\nend\n")
            self.compile("Gen.Image", IMAGE.format(ns=self.NS))
            self.compile("Gen.Cases", f"import {self.NS}.Gen.Image\n")
            self.compile("Author", rendered(HEAD + ONE + cert("plusOne"), self.NS))
            self.compile("Gen.Witnesses", f"import {self.NS}.Author\n")
        build({"bump": fn})
        self.assertEqual(self.ask(AT, [ADD1, RET])["code"], ["bump"])
        self.assertEqual(self.ask()["code"], [])
        for name, code, reason in (
                ("word", (AT, [ADD2, RET]), "instructions of bump"),
                ("address", (AT + 4, [ADD1, RET]), "address of bump"),
                ("one word less", (AT, [ADD1]), "instructions of bump"),
                ("one word more", (AT, [ADD1, RET, RET]), "instructions of bump")):
            with self.subTest(name), self.assertRaisesRegex(ValueError, reason):
                self.ask(*code)
        # The listing holds other code, and a false axiom in the generated file says that it does not.
        def lie(text):
            changed, count = re.subn(r"theorem decoded : (.*) = \[.*\] := by\n  decide \+kernel",
                                     rf"axiom decoded : \1 = [{ADD1:#x}, {RET:#x}]", text)
            self.assertEqual(count, 1)
            return changed
        build({"bump": linked._function("bump", AT, (ADD2, RET), ())}, lie)
        with self.assertRaisesRegex(ValueError, "instructions of bump"):
            self.ask(AT, [ADD1, RET])
        # The image names the right address, but the claim enters elsewhere, or a row is not its word.
        def replaced(old, new):
            def change(text):
                self.assertEqual(text.count(old), 1, old)
                return text.replace(old, new)
            return change
        for old, new, reason in (
                ("  entry := 0\n", "  entry := 4\n", "address of bump"),
                ("  | 0 => .addImm ⟨1, 0, 0, 1, 0⟩\n", "  | 0 => .addImm ⟨1, 0, 0, 2, 0⟩\n", None),
                ("def width (_ : Nat) : Nat := 1\n", "def width (_ : Nat) : Nat := 0\n", None)):
            with self.subTest(new):
                change = replaced(old, new)
                if reason is None:
                    # Keep the words right and drop the proof that the false row spoils.
                    text = change
                    def change(source):
                        source = text(source).replace("(ops i).encode", f"[{ADD1:#x}, {RET:#x}].getD i 0")
                        return source[:source.index("theorem loaded")] + "end Demo.bump\n" + f"end {self.NS}\n"
                    reason = "decoded row of bump"
                build({"bump": fn}, change)
                with self.assertRaisesRegex(ValueError, reason):
                    self.ask(AT, [ADD1, RET])
        # A function of the image that the request does not name.
        build({"bump": fn, "other": linked._function("other", AT + 8, (ADD2, RET), ())})
        with self.assertRaisesRegex(ValueError, "other functions than the request"):
            self.ask(AT, [ADD1, RET])
