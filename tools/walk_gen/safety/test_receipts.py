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

    def batch(self):
        peer = self.root / "peer"
        peer.mkdir()
        (peer / "obj").write_bytes((self.root / "obj").read_bytes())
        return [(self.m, self.root), (dict(self.m, id="y"), peer)]

    def test_batch(self):
        inputs = self.batch()
        names = [r.render(m, self.tool, root)[0] for m, root in inputs]
        command = ["lake", "build", *sorted(names)]
        def mock(cmd, *, stdout, **kwargs):
            self.assertEqual(cmd, command)
            self.assertTrue(kwargs["check"])
            stdout.write(b"Build completed successfully (20 jobs).\n")

        with patch.object(subprocess, "run", side_effect=mock) as run:
            paths = r.build_many(inputs, self.tool, self.root)
            run.assert_called_once()
        for (m, root), name, path in zip(inputs, names, paths, strict=True):
            self.assertEqual(path.parent, root.resolve())
            rows = [dict(row, id=m["id"]) for row in self.rows]
            merged = r.join(rows, m, self.tool, path, root)
            self.assertTrue(all(x["status"] == "proved" for x in merged))
            self.assertEqual(merged[0]["evidence"]["decl"], name + ".site9_0")
        peer_log = paths[1].with_suffix(".log")
        (self.root / peer_log.name).write_bytes(peer_log.read_bytes())
        self.assertRaises(ValueError, r.join, self.rows, self.m, self.tool, paths[1], self.root)

        # Even if all log digests are updated, reject a build that omits this
        # module, repeats targets, changes the command or supplies an option.
        log = paths[0].with_suffix(".log")
        header, text = log.read_bytes().split(b"\n", 1)
        meta = json.loads(header)
        self.assertEqual(meta["command"], command)
        proofs = [json.loads(x) for x in paths[0].read_text().splitlines()]
        for cmd in (["lake", "build", names[1]], [*command, names[0]], [*command, "--help"],
                    ["lake", "env", *sorted(names)], ["lake", "build", *sorted(names, reverse=True)]):
            log.write_bytes(r._json(dict(meta, command=cmd)).encode() + b"\n" + text)
            for proof in proofs:
                proof["evidence"]["sha256"] = sha256(log.read_bytes()).hexdigest()
            paths[0].write_text("".join(r._json(p) + "\n" for p in proofs))
            self.assertRaises(ValueError, r.join, self.rows, self.m, self.tool, paths[0], self.root)

    def test_duplicate_inputs(self):
        (a, root), (b, peer) = self.batch()
        with patch.object(subprocess, "run") as run:
            for items in ([], [(a, root), (a, peer)], [(a, root), (b, root)]):
                self.assertRaises(ValueError, r.build_many, items, self.tool, self.root)
            run.assert_not_called()

    def test_failed_batch(self):
        inputs = self.batch()
        def failed(cmd, *, stdout, **kwargs):
            stdout.write(b"failed\n")
            raise subprocess.CalledProcessError(1, cmd)

        with patch.object(subprocess, "run", failed):
            self.assertRaises(subprocess.CalledProcessError, r.build_many,
                              inputs, self.tool, self.root)
        for _, root in inputs:
            self.assertFalse(list(root.glob("*.jsonl")))
            self.assertTrue(next(root.glob("*.log")).read_bytes().endswith(b"failed\n"))

    def test_truncated_success(self):
        with patch.object(subprocess, "run"):
            self.assertRaisesRegex(ValueError, "incomplete Lake build", r.build_many,
                                   self.batch(), self.tool, self.root)
        self.assertFalse(list(self.root.rglob("*.jsonl")))
