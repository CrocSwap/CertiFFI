#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Offline regression tests. Every write is in a fresh synthetic repository."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import gates
import lockmerge
import regen
import relock

OWNER = regen.PROGRAMS + "/Example"
DRIVER = OWNER + "/Checks/generate.py"
MANIFEST = OWNER + "/Inputs/regen.tsv"
RECIPE = OWNER + "/Inputs/recipe.json"
OUTPUT = OWNER + "/Function/Entry.lean"
SHA = hashlib.sha256(b"module\n").hexdigest()
SCRIPT = '''import sys
from pathlib import Path
tree = Path(sys.argv[-1])
p = tree / %r
p.parent.mkdir(parents=True)
p.write_bytes(b"module\\n")
''' % OUTPUT


class RegenTests(unittest.TestCase):
    def write(self, name, data):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(data)
        return path

    def git(self, *args):
        subprocess.run(["git", "-c", "user.name=fixture", "-c", "user.email=test@localhost",
                        *args], cwd=self.root, check=True)

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.git("init", "-q")
        self.write(".gitignore", "/" + OUTPUT + "\n")
        for path in (*gates.LOCKED_TOOLS, "tools/landcheck", "tools/regen.py", "tools/lockmerge.py"):
            self.write(path, "# fixture\n")
        self.write(DRIVER, SCRIPT)
        self.write(RECIPE, json.dumps({"outputs": [OUTPUT]}))
        self.table = f"generator\tpath\tsha256\n{DRIVER}\t{OUTPUT}\t{SHA}\n"
        self.write(MANIFEST, self.table)
        self.write(regen.CATALOG, regen.catalog_text(self.root))
        self.write("tools/old.tsv", "legacy")
        self.lock = self.write("tools/lock.tsv", "kind\tpath\tsha256\nfile\ttools/old.tsv\t" + SHA + "\n")
        relock.relock(self.root, gates.LOCKED_TOOLS)
        self.git("add", ".")
        self.git("commit", "-qm", "fixture")
        self.local = self.write("inputs.local", "--source\t/unused\n")
        env = patch.dict(os.environ, CF_REGEN_INPUTS=str(self.local))
        env.start()
        self.addCleanup(env.stop)
        base = patch.object(gates.ARGS, "base", "HEAD")
        base.start()
        self.addCleanup(base.stop)

    def install(self):
        regen.reproduce(self.root, regen.registry(self.root), regen.input_args(self.local), True)

    def failure(self, expected, fn=gates.g_lock, mods=()):
        self.assertIn(expected, "\n".join(fn(self.root, mods)))

    def test_literal_exemption(self):
        self.install()
        out = SimpleNamespace(raw="module\n", rel=OUTPUT)
        other = SimpleNamespace(raw="module\n", rel=OWNER + "/Function/Other.lean")
        self.assertEqual(gates.verified_generated_sources(self.root, [out, other]), {OUTPUT})
        for mods in ([], [out, out], [SimpleNamespace(raw="module\n-- stale\n", rel=OUTPUT)]):
            with self.assertRaises(ValueError):
                gates.verified_generated_sources(self.root, mods)
        self.write(OUTPUT, "changed\n")
        with self.assertRaises(ValueError):
            gates.verified_generated_sources(self.root, [out])
        self.write(OUTPUT, out.raw)
        self.git("add", "-f", OUTPUT)
        with self.assertRaisesRegex(ValueError, "tracked"):
            gates.verified_generated_sources(self.root, [out])

    def test_claim_image_closure(self):
        old, new = "a" * 64, "b" * 64
        data = SimpleNamespace(rel="Demo/Data.lean", name="Demo.Data",
                               raw=f"{gates.FACTS_DATA_MARKER}\n`{old}`")
        line = "C-imgbind MODS Main.claim Main Main.TypedReference"
        def check(lines, image=new, verified=True):
            paths = {data.rel} if verified else set()
            with patch.object(gates, "verified_generated_sources", return_value=paths), \
                 patch.object(gates, "semantic", return_value=(lines, None)):
                return gates.check_fact_closures(self.root, [data], {"Main.claim": image}, {old, new})

        hit = line + " Demo.Data"
        self.assertFalse(check([line]))
        self.assertFalse(check([hit], old))
        self.assertIn("different image", check([hit])[0])
        self.assertIn("missing closure", check([])[0])
        self.assertIn("duplicate closure", check([line, line])[0])
        self.assertIn("unverified", check([line], verified=False)[0])
        data.raw += data.raw
        self.assertIn("ambiguous", check([line])[0])

    def test_budget(self):
        for line in ("set_option maxHeartbeats 1800000", "  set_option maxHeartbeats 4000000 in"):
            self.assertFalse(list(gates.image_literals(line)))
        for line in ("set_option maxHeartbeats 4000001", "set_option maxHeartbeats 0",
                     "set_option maxHeartbeats 1800000;", "def x := 1800000",
                     "set_option maxHeartbeats 1800000 in def x := 1800000",
                     "set_option anotherOption 1800000"):
            self.assertTrue(list(gates.image_literals(line)))

    def test_replay(self):
        self.assertEqual(gates.g_lock(self.root, []), [])
        old = self.lock.read_bytes()
        relock.relock(self.root, [])
        self.assertEqual(old, self.lock.read_bytes())
        self.install()
        self.install()
        self.assertFalse(gates.c_regen(self.root, []))
        relock.relock(self.root, [])
        self.assertEqual(old, self.lock.read_bytes())
        for marker in (gates.FACTS_DATA_MARKER, "GENERATED by tools/evidence/cc-image/gen-demo-image.py", gates.SEAL_DATA_MARKER,
                       gates.P2FACTS_MARKER, "Generated by tools/cardgen/gen_x.py",
                       f"Generated by {OWNER}/Checks/gen_x.py"):
            self.failure("marker", gates.c_regen, [SimpleNamespace(raw=marker, rel="Orphan.lean")])
        path = self.write(OUTPUT, "stale")
        self.failure("stale", gates.c_regen)
        with self.assertRaisesRegex(ValueError, "stale"):
            self.install()
        self.assertEqual(path.read_text(), "stale")
        path.unlink()
        self.failure("missing", gates.c_regen)
        path.symlink_to(self.local)
        self.failure("linked path", gates.c_regen)

    def test_output_shape(self):
        for edit, reason in (('p.write_bytes(b"wrong")', "digest"),
                             ('p.unlink()', "missing generated"),
                             ('(tree / "other").touch()', "extra output"),
                             ('(tree / "dir").mkdir()', "extra directory"),
                             ('p.chmod(0o755)', "linked output"),
                             ('p.unlink(); p.symlink_to(tree)', "linked output")):
            with self.subTest(edit=edit):
                self.write(DRIVER, SCRIPT + edit + "\n")
                relock.relock(self.root, [])
                with self.assertRaisesRegex(ValueError, reason):
                    self.install()
                self.assertFalse((self.root / OUTPUT).exists())

    def test_manifest(self):
        for text in (self.table + self.table.splitlines(True)[1], self.table.replace(SHA, "short"),
                     self.table.replace(DRIVER, "tools/other.py"), self.table.replace("generator", "script"),
                     self.table.replace(OUTPUT, "../out.lean"), self.table.replace(OUTPUT, "/tmp/out.lean"),
                     self.table.replace("/Function/", "/Checks/"), self.table.replace("/Function/", "/Inputs/"),
                     self.table.replace("/Function/", "/Evidence/"), self.table.replace("Entry", "Missing")):
            with self.subTest(text=text), self.assertRaises(ValueError):
                self.write(MANIFEST, text)
                self.write(regen.CATALOG, regen.catalog_text(self.root))
                regen.registry(self.root)
        self.write(MANIFEST, self.table.replace(SHA, "0" * 64))
        self.failure("unregistered")
        self.write(regen.CATALOG, regen.catalog_text(self.root))
        self.failure("hash differs")
        relock.relock(self.root, [])
        self.failure("wrong generated digest", gates.c_regen)
        self.write(regen.CATALOG, regen.catalog_text(self.root) * 2)
        self.failure("unregistered")

    def test_tracking(self):
        self.install()
        self.git("add", "-f", OUTPUT)
        self.failure("tracked generated")
        self.failure("tracked generated", gates.c_regen)
        with self.assertRaises(ValueError):
            relock.relock(self.root, [])

    def test_lock(self):
        old = self.lock.read_text()
        for file in (DRIVER, MANIFEST, RECIPE, "tools/old.tsv"):
            self.lock.write_text("".join(l for l in old.splitlines(True) if "\t" + file + "\t" not in l))
            self.failure("D2440")
        self.lock.write_text(old + old.splitlines(True)[-1])
        self.failure("duplicate")
        self.lock.write_text(old.replace("sha256", "hash"))
        self.failure("bad header")
        self.lock.write_text(old)
        self.write(OWNER + "/Checks/helper.py", "pass\n")
        self.failure("not locked")
        self.failure("unlocked generator input", gates.c_regen)
        with self.assertRaisesRegex(ValueError, "generated outputs"):
            relock.relock(self.root, [OUTPUT])
        self.assertEqual(old, self.lock.read_text())

    def test_claim_files(self):
        """D4416: one changed letter in a file that states a claim makes G-lock red, and so does a missing row."""
        source = Path(gates.__file__).resolve().parent.parent
        names = [f"CertiFFI/Card/Entry/CallSafety/{n}.lean" for n in ("Works", "Claim", "StructClaim", "ArrayCalls", "WorksEnd")]
        for name in names:  # the real files, not the short ones of the fixture
            self.write(name, (source / name).read_text())
        relock.relock(self.root, [])
        self.git("add", "-A")
        self.git("commit", "-qm", "claim files")
        self.assertEqual(gates.g_lock(self.root, []), [])
        rows = self.lock.read_text()
        for name in names:
            with self.subTest(name):
                text = (self.root / name).read_text()
                at = text.index("theorem") if "theorem" in text else text.index("def ")
                self.write(name, text[:at] + text[at].upper() + text[at + 1:])
                self.assertEqual(gates.g_lock(self.root, []), [f"{name}: hash differs from lock.tsv"])
                self.write(name, text)
                # Without its row the file is named also if the base had no row, so not only by the check against the base.
                self.lock.write_text("".join(l for l in rows.splitlines(True) if f"\t{name}\t" not in l))
                self.git("commit", "-qam", "row gone")
                self.failure(f"{name}: must be locked")
                self.lock.write_text(rows)
                self.git("commit", "-qam", "row back")
                (self.root / name).unlink()
                self.failure(f"{name}: locked but missing")
                self.write(name, text)
        self.assertEqual(gates.g_lock(self.root, []), [])

    def test_spec_scripts(self):
        name = OWNER + "/Spec/flow-check.py"
        path = self.write(name, "pass\n")
        self.failure(name + ": in the executed-script closure")
        relock.relock(self.root, [])
        self.assertFalse(gates.g_lock(self.root, []))
        path.write_text("raise SystemExit(1)\n")
        self.failure(name + ": hash differs")
        self.failure(name, gates.c_regen)
        path.unlink()
        self.failure(name + ": locked but missing")
        self.failure(name, gates.c_regen)
        with self.assertRaisesRegex(ValueError, "missing lock input"):
            relock.relock(self.root, [])
        path.write_text("pass\n")
        extra = OWNER + "/Spec/check-extra.sh"
        self.write(extra, "exit 0\n")
        self.failure(extra + ": in the executed-script closure")
        self.failure(extra, gates.c_regen)

    def test_local(self):
        for content in ("", "--a\tfoo", "--out\t/tmp", "--a\t/a\n--a\t/b", "--a\t/a\t/b"):
            self.local.write_text(content)
            with self.assertRaises(ValueError):
                regen.input_args(self.local)

    def test_merge(self):
        def table(**entries):
            return "header", {("file", k): v for k, v in entries.items()}
        ok, bad = lockmerge.merge(table(), table(z="z"), table(a="a"))
        self.assertEqual(ok, ["header", "a", "z"])
        self.assertFalse(bad)
        _, bad = lockmerge.merge(table(x="0"), table(x="1"), table(x="2"))
        self.assertEqual(bad, ["x"])


if __name__ == "__main__":
    unittest.main()
