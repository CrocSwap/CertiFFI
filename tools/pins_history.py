# SPDX-License-Identifier: Apache-2.0
"""Repeat the change of versions of 27 December 2026 (0b09f0d6, made by hand) with tools/pins.py and compare every byte.

  python3 -B tools/pins_history.py
Run by hand on a machine with the registry of sealed versions. It works in copies of its own. A missing history is an error here."""
import sys
import unittest

import pins
from test_pins import HERE, Case, git

COMMIT = "0b09f0d6"


class History(Case):
    def setUp(self):
        """This repository just before the change."""
        super().setUp()
        want = pins.release_revs(git(HERE, "show", f"{COMMIT}:tools/release.tsv"))
        self.tag, self.osw = want["OSWitness"]
        self.isaw = want["IsaWitness"][1]
        self.root = self.tmp / "before"
        git(self.tmp, "clone", "-q", "--shared", "--no-checkout", str(HERE), "before")
        git(self.root, "checkout", "-q", "--detach", f"{COMMIT}~1")

    def stops(self, words, *args):
        self.refused(words, pins.take, self.root, *args)
        self.assertEqual(git(self.root, "status", "--porcelain"), "")

    def append(self, name, text):
        with open(self.root / name, "a") as f:
            f.write(text)
        git(self.root, "commit", "-qam", name)

    def test_same_bytes(self):
        self.assertEqual(len(pins.take(self.root, self.tag, self.osw)), 8)
        git(self.root, "add", "-A")
        self.assertEqual(git(self.root, "write-tree"), git(self.root, "rev-parse", f"{COMMIT}^{{tree}}"))
        self.refused("not committed", pins.take, self.root, self.tag, self.osw)

    def test_versions_that_do_not_fit(self):
        self.stops("name of the release", None, self.osw)
        other = next(r[1] for r in pins.registry(HERE) if r[0] == "IsaWitness" and r[1] != self.isaw)
        self.stops("Lake takes one version only", self.tag, self.osw, other)

    def test_lock_out_of_date(self):
        self.append("tools/relock.py", "\n")
        self.stops("tools/lock.tsv was out of date.*tools/relock.py", self.tag, self.osw)

    def test_index_out_of_date(self):
        self.append("tools/owner-index.tsv", "x\n")
        self.stops("owner-index.tsv was out of date", self.tag, self.osw)

    def test_records_of_another_program_out_of_date(self):
        for name, text in (("Checks/x.py", ""), ("Evidence/records.tsv", f"kind\tpath\tsha256\ncheck\tx.py\t{'0' * 64}\n")):
            path = self.root / "CertiFFI/Programs/Other" / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        git(self.root, "add", "-A")
        git(self.root, "commit", "-qm", "another program")
        self.stops("records.tsv or tools/owner-index.tsv was out of date", self.tag, self.osw)


if __name__ == "__main__":
    sys.exit(unittest.main())
