# SPDX-License-Identifier: Apache-2.0
"""C-tests on small trees: what it must refuse, and what it must say."""
from pathlib import Path
import os
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gates

GOOD = "import unittest\nclass T(unittest.TestCase):\n    def test_a(self): self.assertEqual(1, 1)\n"
BAD = GOOD.replace("(1, 1)", "(1, 2)")


class GateTests(unittest.TestCase):
    def look(self, files, not_run=(), extra=(), silent=()):
        """The findings of C-tests on a new repository with these files."""
        with tempfile.TemporaryDirectory() as tmp:
            for name, text in files.items():
                path = Path(tmp) / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text)
            subprocess.run(["git", "init", "-q"], cwd=tmp, check=True)
            subprocess.run(["git", "add", "."], cwd=tmp, check=True)
            before = sorted(str(p) for p in Path(tmp).rglob("*") if ".git/" not in str(p))
            with patch.object(gates, "TESTS_NOT_RUN", not_run), patch.object(gates, "TESTS_EXTRA", extra), \
                    patch.object(gates, "TESTS_ALL_SKIPPED", silent):
                found = gates.c_tests(tmp, [])
            self.assertEqual(before, sorted(str(p) for p in Path(tmp).rglob("*") if ".git/" not in str(p)))
            return [x for x in found if not x.startswith("INFO ")], [x for x in found if x.startswith("INFO ")]

    def test_good(self):
        bad, info = self.look({"tools/test_a.py": GOOD, "tools/p/q/test_b.py": GOOD, "tools/test-c.py": "print(1)\n"})
        self.assertEqual((bad, info), ([], ["INFO 3 test files, 2 tests, 0 of them skipped",
                                            "INFO script, green by its exit code and some output alone: tools/test-c.py"]))

    def test_names_of_packages(self):
        """Tests of walk_gen find walk_gen; the others find tools."""
        text = GOOD.replace("import unittest", "import unittest, {}.a")
        files = {"tools/walk_gen/a.py": "", "tools/walk_gen/p/test_b.py": text.format("walk_gen"),
                 "tools/q/a.py": "", "tools/q/test_c.py": text.format("tools.q")}
        self.assertEqual(self.look(files)[0], [])

    def test_red(self):
        for text in (BAD, "import nothing_of_this_name\n", "import unittest\n", "import os\nos._exit(0)\n",
                     "print('OK')\nraise SystemExit(0)\n"):
            bad, _ = self.look({"tools/test_a.py": GOOD, "tools/p/test_b.py": text})
            self.assertEqual([x.split(":")[0] for x in bad], ["tools/p/test_b.py"], text)
        bad, _ = self.look({"tools/test-c.py": "assert False\n"})
        self.assertEqual([x.split(":")[0] for x in bad], ["tools/test-c.py"])
        self.assertEqual(self.look({"tools/test-c.py": ""})[0], ["tools/test-c.py: exit code 0, but no output"])

    def test_no_end(self):
        with patch.object(gates, "TEST_SECONDS", 1):
            bad, _ = self.look({"tools/test_a.py": "import time\ntime.sleep(60)\n"})
        self.assertEqual(bad, ["tools/test_a.py: no end after 1 s"])

    def test_nothing_to_run(self):
        self.assertEqual(self.look({"tools/a.py": ""})[0], ["C-tests: no test files under tools/"])

    def test_lists(self):
        files = {"tools/test_a.py": GOOD, "tools/test-c.py": "assert False\n", "tools/d_test.py": "assert False\n"}
        bad, info = self.look(files, not_run=("tools/test-c.py",))
        self.assertEqual(bad, [])
        self.assertIn("INFO not run (needs Lean or a package): tools/test-c.py", info)
        self.assertIn(gates.PART + "1 test files, 1 tests, 0 of them skipped; 1 scripts not run. ", "\n".join(info))
        self.assertTrue(self.look(files, not_run=("tools/test-c.py",), extra=("tools/d_test.py",))[0])
        self.assertTrue(self.look({"tools/test_a.py": GOOD}, not_run=("tools/test-gone.py",))[0])

    def test_skips(self):
        def text(why):
            return GOOD.replace("    def", f"    @unittest.skip({why!r})\n    def")
        name = "tools/test_a.py"
        bad, info = self.look({name: text("needs Lean")}, silent=(name,))
        self.assertEqual(bad, [])
        self.assertIn("INFO skipped 1: needs Lean", info)
        self.assertIn(gates.PART + "1 test files, 1 tests, 1 of them skipped; 0 scripts not run. ", "\n".join(info))
        self.assertIn(f"INFO every test skipped, shows nothing here: {name} (1)", info)
        self.assertIn("not in TESTS_ALL_SKIPPED", self.look({name: text("needs Lean")})[0][0])
        self.assertIn("drop the row", self.look({name: GOOD}, silent=(name,))[0][0])
        self.assertIn("but not run", self.look({name: GOOD}, silent=("tools/test_gone.py",))[0][0])
        part = text("switched off") + "    def test_b(self): pass\n"
        self.assertIn("not in SKIP_REASON: switched off", self.look({name: part})[0][0])
        self.assertEqual(self.look({name: part.replace("switched off", "build CertiFFI.A.B first")})[0], [])

    def test_result(self):
        """Python before 3.12 ends with code 0 for a file without a test."""
        for out in ("Ran 0 tests in 0.000s\n\nOK\n", "Ran 2 tests in 0.1s\n\nOK (skipped=1)\n", "OK\n", ""):
            self.assertTrue(gates.unittest_result(out)[0], out)
        self.assertEqual(gates.unittest_result("Ran 2 tests in 0.1s\n\nOK\n"), (None, 2, {}))

    def test_no_lean(self):
        text = GOOD.replace("self.assertEqual(1, 1)", "import shutil; self.assertIsNone(shutil.which('lake') or shutil.which('lean'))")
        with tempfile.TemporaryDirectory() as tmp:
            for name in ("lean", "lake"):
                (Path(tmp) / name).write_text("#!/bin/sh\n")
                (Path(tmp) / name).chmod(0o755)
            with patch.dict(os.environ, PATH=tmp + ":" + os.environ["PATH"]):
                self.assertEqual(self.look({"tools/test_a.py": text})[0], [])


if __name__ == "__main__":
    unittest.main()
