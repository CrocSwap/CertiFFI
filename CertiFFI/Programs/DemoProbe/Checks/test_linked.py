# SPDX-License-Identifier: Apache-2.0
"""Check linked fixture reproducibility, declaration order and rejection cases."""
from hashlib import sha256
from pathlib import Path
import struct
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import build_linked
sys.path.insert(0, str(HERE.parents[3] / "tools"))
from walk_gen.safety.compose import Gap
from walk_gen.safety.linked import load_image, emit_image, manifest


NAMES = ("bump", "bump2", "total", "total2")


class Linked(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.path = Path(cls.tmp.name) / "variant.elf"
        if hasattr(cls, "source"):
            cls.data = cls.source.read_bytes()
        else:
            build_linked.build(cls.path)
            cls.data = cls.path.read_bytes()
            build_linked.build(cls.path)
            cls.assert_digest(cls.path.read_bytes())
        print("linked ELF sha256", sha256(cls.data).hexdigest())
        cls.sh = struct.unpack_from("<Q", cls.data, 40)[0]
        ph = struct.unpack_from("<Q", cls.data, 32)[0]
        count = struct.unpack_from("<H", cls.data, 56)[0]
        cls.executable = next(p for p in range(ph, ph + 56 * count, 56)
                              if struct.unpack_from("<I", cls.data, p)[0] == 1
                              and cls.data[p+4] & 1)
        sections = list(struct.iter_unpack("<IIQQQQIIQQ", cls.data[
            cls.sh:cls.sh + 64 * struct.unpack_from("<H", cls.data, 60)[0]]))
        sym = next(s for s in sections if s[1] == 2)
        cls.symbol = {}
        for p in range(sym[4], sym[4] + sym[5], sym[9]):
            pos, info, _, idx, va, size = struct.unpack_from("<IBBHQQ", cls.data, p)
            if info & 15 == 2:
                start = sections[sym[6]][4] + pos
                name = cls.data[start:cls.data.index(b"\0", start)].decode()
                cls.symbol[name] = p
        cls.text = next(s[4] for s in sections if s[1] == 1 and s[2] & 4)

    @classmethod
    def assert_digest(cls, other):
        if sha256(cls.data).digest() != sha256(other).digest():
            raise AssertionError("non-reproducible linked fixture")

    def load(self, data, names=NAMES):
        self.path.write_bytes(data)
        return load_image(self.path, names)

    def test_pin(self):
        self.assertEqual(sha256(self.data).hexdigest(), build_linked.SHA256)
        with patch.object(build_linked, "RET", 0), self.assertRaisesRegex(ValueError, "digest"):
            build_linked.build(self.path)

    def test_image(self):
        fs = self.load(self.data, NAMES[::-1])
        self.assertEqual(tuple(fs), NAMES[::-1])
        self.assertEqual([fs[n].pc for n in NAMES], [72, 80, 88, 120])
        self.assertEqual([fs[n].rows[0].fields[3] for n in NAMES[:2]], [1, 9])
        for name, regs in zip(NAMES[2:], [(3, 2), (5, 4)]):
            f = fs[name]
            self.assertEqual(f.rows[3].fields[-2:], regs)
            self.assertEqual(f.rows[2].targets, (7, 3))
            self.assertEqual(f.rows[6].targets, (3, 7))
            self.assertEqual(f.widths, (1, 1, 1, 8, 1, 1, 1, 1))
        report = manifest(fs)
        body = emit_image(fs, "Probe.Function", "Demo")
        for n, f in fs.items():
            self.assertEqual(report[n]["returns"], [f.pc + 4 * (len(f.words)-1)])
            self.assertIn(f"namespace Demo.{n}\n", body)
            self.assertIn(", ".join(f"{w:#010x}" for w in f.words), body)
        self.assertEqual(body.count("theorem loaded "), 4)

    def test_declarations(self):
        for names in [(), ("missing",), ("bump", "bump"), ("a\nb",)]:
            with self.subTest(names=names), self.assertRaises(ValueError):
                self.load(self.data, names)

    def test_composition_registry(self):
        from walk_gen.safety.compose import ENCODINGS
        from walk_gen.encodings import decode
        for word, tag in ((0x38626800, "ldrbReg"), (0x38226800, "strbReg")):
            data = bytearray(self.data)
            struct.pack_into("<I", data, self.text, word)
            f = self.load(data, ["bump"])["bump"]
            self.assertEqual(f.rows[0], decode(f.name, 0, word, ENCODINGS))
            self.assertEqual((f.rows[0].tag, f.widths[0]), (tag, 1))

    def test_multiple_returns(self):
        data = bytearray(self.data)
        # Both arms of the forward branch may return through X30.
        first = self.text + 16
        struct.pack_into("<I", data, first + 12, build_linked.RET)
        fs = self.load(data, ["total"])
        self.assertEqual(manifest(fs)["total"]["returns"], [100, 116])
        struct.pack_into("<I", data, first + 12, 0xd65f0020)
        with self.assertRaisesRegex(ValueError, "RET X30"):
            self.load(data)

    def test_final_jump(self):
        data = bytearray(self.data)
        first = self.text + 16
        struct.pack_into("<I", data, first + 12, build_linked.RET)
        struct.pack_into("<I", data, first + 28, 0x17fffffc)  # b -16
        f = self.load(data)["total"]
        self.assertEqual(f.rows[-1].targets, (3,))
        # A final BL has no child contract, even when its destination is in range.
        struct.pack_into("<I", data, first + 28, 0x97fffffc)
        with self.assertRaises(Gap) as caught:
            self.load(data)
        gap = caught.exception
        self.assertEqual((gap.word, gap.tag, gap.phase, gap.reason),
                         (7, "bl", "call", "in total: a call is the last instruction, so it would return past the end of "
                          "the function"))
        # A jump into the next function is read as a tail call; an instruction before the end has no next one.
        for invalid, why in ((0x14000001, "calls total2, which is certified later"),
                             (build_linked.scalar(1)[0], "control edge")):
            struct.pack_into("<I", data, first + 28, invalid)
            with self.subTest(word=invalid), self.assertRaisesRegex(ValueError, why):
                self.load(data)

    def test_relink(self):
        original = self.load(self.data)
        moved = self.load(build_linked.elf(build_linked.ENTRY + 16))
        for name, fn in moved.items():
            self.assertEqual(fn.pc, original[name].pc + 16)
            self.assertEqual(fn.rows, original[name].rows)
            self.assertEqual(fn.widths, original[name].widths)
            self.assertEqual(manifest(moved)[name]["returns"],
                             [pc + 16 for pc in manifest(original)[name]["returns"]])
        self.assertNotEqual(emit_image(moved, "Probe", "Demo"),
                            emit_image(original, "Probe", "Demo"))

    def test_symbol_rebinding(self):
        a, b = self.symbol["bump"], self.symbol["bump2"]
        data = bytearray(self.data)
        data[a:a+4], data[b:b+4] = data[b:b+4], data[a:a+4]
        f = self.load(data)["bump"]
        self.assertEqual((f.pc, f.rows[0].fields[3]), (80, 9))
        self.assertNotEqual(sha256(data).digest(), sha256(self.data).digest())

    def test_malformed(self):
        a, b = self.symbol["bump"], self.symbol["bump2"]
        name = struct.unpack_from("<I", self.data, b)[0]
        cases = [(0, "B", 0), (5, "B", 2), (16, "H", 1), (18, "H", 62),
                 (a, "I", name), (a+4, "B", 0), (a+8, "Q", 80), (a+8, "Q", 73),
                 (a+16, "Q", 0), (a+16, "Q", 7), (a+16, "Q", 1024),
                 (self.executable, "I", 3), (self.executable+48, "Q", 17),
                 (self.executable+4, "I", 4), (self.executable+8, "Q", 1),
                 (self.executable+32, "Q", 0), (self.executable+16, "Q", 88),
                 (self.text, "I", 0), (self.text, "I", 0x14000003),
                 (self.text+4, "I", 0xd65f0020)]
        for pos, fmt, value in cases:
            data = bytearray(self.data)
            struct.pack_into("<" + fmt, data, pos, value)
            with self.subTest(pos=pos, value=value), self.assertRaises(ValueError):
                self.load(data)
        for end in [0, 24, self.sh + 1]:
            with self.subTest(end=end), self.assertRaises(ValueError):
                self.load(self.data[:end])


if __name__ == "__main__":
    if sys.argv[1:2] == ["--elf"]:
        Linked.source = Path(sys.argv[2])
        del sys.argv[1:3]
    unittest.main()
