# SPDX-License-Identifier: Apache-2.0
"""Tests of what matrix.py removes at its end: `main` runs in a small folder of its own, without Lean or Lake."""
import contextlib
import io
import os
import pathlib
import tempfile
import unittest
from unittest import mock

from ..walk_gen.safety import matrix

BUILD = [pathlib.Path(".lake/build", kind, "CertiFFI/Programs") for kind in ("lib/lean", "ir")]
MADE = ("Author.olean", "Author.olean.hash", "Author.trace", "Gen/Image.ilean", "Gen/Image.setup.json")


def lay(folder, names=MADE):
    for name in names:
        (folder / name).parent.mkdir(parents=True, exist_ok=True)
        (folder / name).write_text(name)


def files(folder):
    return sorted(p.relative_to(folder).as_posix() for p in folder.rglob("*") if not p.is_dir() or p.is_symlink())


class Clears(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.addCleanup(os.chdir, os.getcwd())
        self.root = pathlib.Path(temporary.name).resolve()
        (self.root / "checkout").mkdir()
        os.chdir(self.root / "checkout")
        pathlib.Path("lakefile.toml").write_text("")
        pathlib.Path("CertiFFI/Programs").mkdir(parents=True)
        (self.root / "author.lean").write_text("text\n")
        self.top = "Matrix" + matrix.sha256(b"a").hexdigest()[:20]
        self.own = [place / self.top for place in BUILD]
        self.other = [place / ("Matrix" + 20 * "0") for place in BUILD]
        for folder in self.other:
            lay(folder)

    def run_main(self, end=None, extra=lambda: None):
        """One run. Its case writes two sources, `compiles` them and ends with `end`: None is a pass."""
        def case(elf, user, attempt, out, ns, folder, result, by_hand):
            self.assertEqual(folder.name, self.top)
            for module in ("Author", "Gen.Image"):
                source = folder.joinpath(*module.split(".")).with_suffix(".lean")
                source.parent.mkdir(exist_ok=True)
                source.write_text(module)
                (out / (module + ".lean")).write_text(module)
                result["sources"][module] = matrix.digest(source)
            for place in self.own:
                lay(place)
            extra()
            if end:
                raise end
            result.update(status="pass", stage="complete", author="same", proofs=None)

        told = io.StringIO()
        seen = dict(head="h", tracked_status="", author="a", elf="e")
        argv = ["matrix", "--author", str(self.root / "author.lean"), "--elf", str(self.root / "elf"),
                "--out", str(self.root / "out"), "--head", "h"]
        with (mock.patch.object(matrix, "run_case", case), mock.patch.object(matrix, "inventory", lambda *a: dict(seen)),
              mock.patch.object(matrix, "summary", lambda result: "SUMMARY " + result["status"]),
              mock.patch.object(matrix, "goal_left", lambda result: False),
              mock.patch.object(matrix.user_text, "files", lambda *a: "same"),
              mock.patch("sys.argv", argv), contextlib.redirect_stdout(told)):
            try:
                self.code = matrix.main()
            finally:
                for folder in self.other:  # Whatever happens, the files of another run stay.
                    self.assertEqual(files(folder), sorted(MADE))
                self.assertFalse(pathlib.Path("CertiFFI/Programs", self.top).exists())
        return told.getvalue()

    def stays(self, told, place, why):
        self.assertIn(f"The folder {place} with compiled files stays: {why}.\n", told)

    def test_pass(self):
        self.assertEqual(self.run_main(), "SUMMARY pass\n")
        self.assertEqual(self.code, 0)
        self.assertEqual([place.exists() for place in self.own], [False, False])

    def test_error_after_compiling(self):
        self.assertEqual(self.run_main(end=ValueError("late")), "SUMMARY error\n")
        self.assertEqual(self.code, 1)
        self.assertEqual([place.exists() for place in self.own], [False, False])

    def test_stopped_by_hand(self):
        with self.assertRaises(KeyboardInterrupt):
            self.run_main(end=KeyboardInterrupt())
        self.assertEqual([place.exists() for place in self.own], [False, False])

    def test_there_before(self):
        lay(self.own[0], ["Author.olean"])
        told = self.run_main()
        self.assertEqual(self.code, 0)
        self.stays(told, self.own[0], "it was there before this run")
        self.assertEqual(files(self.own[0]), sorted(MADE))
        self.assertFalse(self.own[1].exists())

    def test_strange_entry(self):
        for name in ("Notes.txt", "Gen/Cases.olean", "Author2.olean", ".keep", "Author", "Gen/Author.olean", "Other/Image.olean"):
            with self.subTest(name), tempfile.TemporaryDirectory(dir=self.root) as out:
                self.root = pathlib.Path(out)
                (self.root / "author.lean").write_text("text\n")
                told = self.run_main(extra=lambda: lay(self.own[0], [name]))
                self.stays(told, self.own[0], "this run did not make " + ("Other" if name.startswith("Other") else name))
                self.assertEqual(files(self.own[0]), sorted((*MADE, name)))
                self.assertFalse(self.own[1].exists())
                matrix.shutil.rmtree(self.own[0])
            self.root = self.root.parent

    def test_link_in_the_folder(self):
        (self.root / "away").write_text("away")
        told = self.run_main(extra=lambda: (self.own[0] / "Gen/Image.olean").symlink_to(self.root / "away"))
        self.stays(told, self.own[0], "this run did not make Gen/Image.olean")
        self.assertEqual(files(self.own[0]), sorted((*MADE, "Gen/Image.olean")))
        self.assertEqual((self.root / "away").read_text(), "away")

    def test_link_on_the_way(self):
        pathlib.Path(".lake").rename(self.root / "shared")
        pathlib.Path(".lake").symlink_to(self.root / "shared")
        told = self.run_main()
        self.assertEqual(self.code, 0)
        for place in self.own:
            self.stays(told, place, "a link leads there")
            self.assertEqual(files(place), sorted(MADE))


if __name__ == "__main__":
    unittest.main()
