# SPDX-License-Identifier: Apache-2.0
"""Synthetic receipt transport checks. These tests never produce Lean evidence."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from . import receipts as r


class ReceiptTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.tool = "0" * 64
        # RET, B.eq -4, BL +8, unallocated.
        data = b"head" + bytes.fromhex("c0035fd6 e0ffff54 02000094 ffffffff")
        (self.root / "obj").write_bytes(data)
        self.m = dict(v=1, id="x", elf="obj", sha256=sha256(data).hexdigest(),
                      extents=[dict(i=9, file=4, va=4096, size=16)], entry=[9, 0], abi=None)
        self.name, self.src, sites = r.render(self.m, self.tool, self.root)
        self.rows = [dict(row, status="gap", reason="pending", evidence=None, depends=[])
                     for row, _ in sites]

    def test_site(self):
        self.assertEqual(len(self.rows), 6)
        self.assertEqual(self.rows[0]["claim"], "decode d65f03c0 as ret 30")
        self.assertEqual(self.rows[2]["claim"], "edge 0 from 0000000000001004 to 0000000000001000")
        self.assertEqual(self.rows[3]["claim"], "edge 1 from 0000000000001004 to 0000000000001008")
        self.assertEqual(self.rows[5]["claim"], "edge 0 from 0000000000001008 to 0000000000001010")
        self.assertIn(".branch 0x1000#64 0x1008#64", self.src)
        self.assertIn(".call 0x1010#64 0x100c#64", self.src)
        self.assertNotIn("site9_12", self.src)

    def fixture(self):
        def mock(cmd, *, stdout, **kwargs):
            self.assertEqual(cmd, ["lake", "build", self.name])
            self.assertTrue(kwargs["check"])
            stdout.write(b"Build completed successfully (10 jobs).\n")

        with patch.object(subprocess, "run", mock):
            return r.build(self.m, self.tool, self.root, self.root)

    def test_round_trip(self):
        path = self.fixture()
        extra = dict(self.rows[0], kind="return", goal="resume", claim="unproved")
        merged = r.join([*self.rows, extra], self.m, self.tool, path, self.root)
        self.assertEqual(merged[-1], extra)
        self.assertTrue(all(row["status"] == "proved" for row in merged[:-1]))
        self.assertEqual(merged[2]["evidence"]["decl"], self.name + ".site9_4")

    def test_stale_or_duplicate(self):
        path = self.fixture()
        def join(rows):
            r.join(rows, self.m, self.tool, path, self.root)
        for k, v in dict(i=0, off=8, shape="br", word="ffffffff", claim="x", guard="x").items():
            self.assertRaises(ValueError, join, [dict(self.rows[0], **{k:v}), *self.rows[1:]])
        self.assertRaises(ValueError, join, self.rows[1:])
        self.assertRaises(ValueError, join, self.rows * 2)
        self.assertRaises(ValueError, r.join, self.rows, self.m, "1"*64, path, self.root)
        first, *rest = path.read_text().splitlines()
        item = json.loads(first)
        item["evidence"]["decl"] += "x"
        path.write_text("\n".join([json.dumps(item), *rest]))
        self.assertRaises(ValueError, join, self.rows)

    def test_binding(self):
        path = self.fixture()
        self.m["extents"][0]["va"] += 4
        self.assertRaises(ValueError, r.join, self.rows, self.m, self.tool, path, self.root)
        self.m["extents"][0]["va"] -= 4
        log = next(self.root.glob("*.log"))
        log.write_bytes(log.read_bytes() + b"\n")
        self.assertRaises(ValueError, r.join, self.rows, self.m, self.tool, path, self.root)
        (self.root / "obj").write_bytes(b"changed")
        self.assertRaises(ValueError, r.join, self.rows, self.m, self.tool, path, self.root)

    def test_bad_path(self):
        self.assertRaises(ValueError, r._local, self.root, str(self.root / "obj"))
        (self.root / "out").symlink_to(Path(__file__).resolve())
        self.assertRaises(ValueError, r._local, self.root, "out")

    def test_build_failure(self):
        with patch.object(subprocess, "run", side_effect=subprocess.CalledProcessError(1, [])):
            self.assertRaises(subprocess.CalledProcessError, r.build, self.m, self.tool,
                              self.root, self.root)
        self.assertFalse(list(self.root.glob("*.jsonl")))

    def test_duplicate_field(self):
        path = self.fixture()
        self.assertEqual(path.with_suffix(".lean").read_text(), self.src)
        path.write_text(path.read_text().replace('{"claim":', '{"v":1,"claim":', 1))
        self.assertRaisesRegex(ValueError, "duplicate JSON key", r.join, self.rows,
                               self.m, self.tool, path, self.root)
