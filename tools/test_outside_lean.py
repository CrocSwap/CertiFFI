# SPDX-License-Identifier: Apache-2.0
"""C-const on Lean files outside CertiFFI/: each spelling of an image constant is refused."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gates

ADDRESS = 0x7654320                     # invented; in no pinned image
V = {ADDRESS: "symbol f of 89abcdef"}
SPELLINGS = ("124076832", "124_076_832", "0x7654320", "0X7654320", "0x765_4320", "0x7654320#64", "124076832#64",
             bin(ADDRESS), oct(ADDRESS), "0x007654320", "(124076832:Nat)", "[1,124076832,2]",
             "0x7654320.toNat", "124076832.succ", "124076832#64.toNat", "[0x7654320..]", "[124076832...]", "[1..124076832]")


class OutsideTests(unittest.TestCase):
    def look(self, files, rows=()):
        with patch.object(gates, "OUTSIDE_NUMBERS", dict.fromkeys(rows, "why")), tempfile.TemporaryDirectory() as tmp:
            subprocess.run(["git", "init", "-q"], cwd=tmp, check=True)
            for name, text in files.items():
                path = Path(tmp) / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text)
            return gates.outside_constants(gates.outside_lean(tmp), V)

    def test_each_spelling(self):
        for text in SPELLINGS:
            for name in ("docs/by-hand/examples/a/Example.lean", "tools/x.lean", "New.lean"):
                found = self.look({name: f"def a := 1\ndef pc := {text}\n"})
                self.assertEqual([f.split(": ")[0] for f in found], [name + ":2"], text)

    def test_own_address(self):
        for text in ("0x10000000", "268435456", "124076833", "0x7654321", "1 -- 124076832", "1 /- 0x7654320 -/", "x124076832", "1.124076832", "124076832.5"):
            self.assertEqual(self.look({"docs/a.lean": f"def pc := {text}\n"}), [], text)

    def test_other_places(self):
        """Files under CertiFFI/ belong to the older part of C-const; other kinds of file to A6-PINMAP."""
        self.assertEqual(self.look({"CertiFFI/A.lean": "def a := 124076832\n", "docs/a.md": "124076832\n"}), [])

    def test_row_is_for_one_number_of_one_file(self):
        row, text = ("inputs/a.lean", ADDRESS), "def a := 124076832\n"
        self.assertEqual(self.look({"inputs/a.lean": text}, [row]), [])
        self.assertEqual(len(self.look({"inputs/a.lean": text, "inputs/b.lean": text}, [row])), 1)
        self.assertEqual(len(self.look({"inputs/a.lean": "def a := 1\n"}, [row])), 1)

    def test_untracked(self):
        self.assertIn("git does not track this file", self.look({"New.lean": "def a := 124076832\n"})[0])

    def test_not_readable(self):
        with tempfile.TemporaryDirectory() as tmp, self.assertRaises(OSError):
            gates.outside_lean(tmp)


if __name__ == "__main__":
    unittest.main()
