# SPDX-License-Identifier: Apache-2.0
"""prebuild.py installs and checks the sources before it prepares OSWitness."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


class Prebuild(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.osw = self.root / ".lake/packages/OSWitness"
        self.gen = self.osw / "tools/generate.py"
        self.profile = self.osw / ".lake/osw/profile.json"
        tools = self.root / "tools"
        tools.mkdir()
        shutil.copy(Path(__file__).with_name("prebuild.py"), tools)
        (tools / "regen.py").write_text("import sys\nprint(sys.argv[-1])\n")
        (tools / "machine_facts.py").write_text("def other_computer(): return False\n")

    def prebuild(self, code, output=""):
        result = subprocess.run([sys.executable, "-I", "-B", "tools/prebuild.py", "--inputs", self.root / "inputs.local"],
                                cwd=self.root, capture_output=True, text=True)
        self.assertEqual(result.returncode, code, result.stderr)
        self.assertEqual(result.stdout, "--install\n--check\n" + output)
        return result.stderr

    def test_missing(self):
        err = self.prebuild(3)
        self.assertIn("OSWitness package is missing", err)
        self.assertIn("lake env true, then run python3 tools/prebuild.py again", err)

    def test_incomplete(self):
        self.osw.mkdir(parents=True)
        err = self.prebuild(1)
        self.assertIn("OSWitness package is damaged or incomplete", err)
        self.assertIn("delete the folder .lake/packages/OSWitness and begin with lake env true.", err)
        self.osw.rmdir()
        self.osw.symlink_to("broken")
        self.assertIn("OSWitness package is damaged or incomplete", self.prebuild(1))

    def test_prepared(self):
        self.profile.parent.mkdir(parents=True)
        self.profile.write_text("{}")
        self.assertEqual(self.prebuild(0), "")
        self.gen.parent.mkdir()
        self.gen.write_text("raise SystemExit(1)\n")
        self.assertEqual(self.prebuild(0), "")

    def test_generator(self):
        self.gen.parent.mkdir(parents=True)
        self.gen.write_text("print('generated')\n")
        self.assertEqual(self.prebuild(0, "generated\n"), "")
        self.gen.write_text("raise SystemExit(1)\n")
        self.assertIn("could not be read", self.prebuild(1))


if __name__ == "__main__":
    unittest.main()
