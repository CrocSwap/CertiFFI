# SPDX-License-Identifier: Apache-2.0
import hashlib
import struct
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from .receipts import claims
from .wire import census, listing, operands, validate


def sample(words):
    data = b"".join(struct.pack("<I", w) for w, _, _ in words)
    asm = {0x1000+4*j: x for j, x in enumerate(words)}
    m = dict(id="demo", extents=[dict(i=3, file=0, va=0x1000, size=len(data))])
    rows = list(census(m, data, asm, claims))
    keyed = {(r["off"], r["kind"], r["index"], r["goal"]): r for r in rows}
    assert len(keyed) == len(rows)
    assert all(r["status"] == "gap" and r["reason"] and r["evidence"] is None for r in rows)
    return keyed


class DriverTests(unittest.TestCase):
    def test_operands(self):
        self.assertEqual(operands("x0, x1, [sp, #8]!"), ["x0", "x1", "[sp, #8]!"])
        self.assertEqual(operands("{v1.8b, v2.8b}, [x3], #16"),
                         ["{v1.8b, v2.8b}", "[x3]", "#16"])
        with patch("subprocess.run") as run:
            run.return_value.stdout = "  1000: 94000001  bl 1004 <next>\n 1004: d65f03c0 ret\n"
            self.assertEqual(listing("x")[4096][2], ["1004"])

    def test_return(self):
        rows = sample([(0xd65f03c0, "ret", [])])
        self.assertEqual(len(rows), 3)
        self.assertIn((0, "return", 0, "resume"), rows)
        self.assertEqual(rows[0, "word", 0, "decode"]["claim"], "decode d65f03c0 as ret 30")

    def test_loop_pair(self):
        rows = sample([(0xa9400400, "ldp", ["x0", "x1", "[x0]"]),
                       (0x54ffffe1, "b.ne", ["1000"])])
        self.assertEqual(sum(k[1] == "access" for k in rows), 6)
        for j, addr in enumerate(("1000", "1008")):
            self.assertTrue(rows[4, "edge", j, "target"]["claim"].endswith(addr))
        self.assertIn("invariant", rows[4, "loop", 0, "target"]["reason"])

    def test_unresolved(self):
        rows = sample([(0xd63f0000, "blr", ["x0"]), (0xffffffff, ".inst", ["0xffffffff"])])
        self.assertEqual(sum(k[1] == "call" for k in rows), 6)
        self.assertIn("indirect", rows[0, "edge", 0, "target"]["reason"])
        self.assertEqual(rows[4, "word", 0, "decode"]["reason"], "undecodable")

    def test_mapping(self):
        data = bytearray(188)
        data[:7] = b"\x7fELF\x02\x01\x01"
        struct.pack_into("<HHIQQQ", data, 16, 2, 183, 1, 4096, 64, 120)
        struct.pack_into("<HHHH", data, 54, 56, 1, 64, 1)
        struct.pack_into("<IIQQQQ", data, 64, 1, 5, 184, 4096, 0, 4)
        m = dict(v=1, id="demo", elf="x", sha256=hashlib.sha256(data).hexdigest(),
                 entry=[0, 0], extents=[dict(i=0, file=184, va=4096, size=4)])
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            (root / "x").write_bytes(data)
            validate(m, root, "a"*64)
            for bad in (dict(m, sha256="a"*64), dict(m, elf="../x"),
                        dict(m, entry=[0, 4]), dict(m, extents=m["extents"]*2),
                        dict(m, extents=[dict(m["extents"][0], file=180)])):
                with self.assertRaises(ValueError):
                    validate(bad, root, "a"*64)
