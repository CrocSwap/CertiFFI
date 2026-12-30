# SPDX-License-Identifier: Apache-2.0
"""Tests of states.py: text only, no Lean."""
import contextlib
import io
import pathlib
import re
import tempfile
import unittest

from . import check, paths, states as ps
from .test_shifted import program, RET

HEAD = "import OpenDoor.f\nnoncomputable section\nnamespace OpenDoor.f.Steps.f\n\n"
PATHS = HEAD + """namespace path0

def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds 1 (h t.g, 2), t.sp, t.fl, t.V⟩

def after1 (img : Image) (t : StateSnap) (d : BitVec 64) : StateSnap :=
  (⟨((after0 img t)).g, ((after0 img t).sp + 32), ((after0 img t)).fl, patch ((after0 img t)).V 8⟩ : StateSnap)

def after2 (img : Image) (t : StateSnap) (d : BitVec 64) : StateSnap :=
  { (after1 img t d) with fl := none }

def out (img : Image) (t : StateSnap) (d : BitVec 64) : StateSnap := (after2 img t d)

theorem body : True := trivial

end path0

namespace path1

def after3 (img : Image) (t : StateSnap) : StateSnap :=
  ByteAccess.savePair t x y

def out (img : Image) (t : StateSnap) : StateSnap := (after3 img t)

end path1

end OpenDoor.f.Steps.f
end
"""


def run(text, times=1):
    with tempfile.TemporaryDirectory() as d:
        folder = pathlib.Path(d) / "OpenDoor" / "f"
        folder.mkdir(parents=True)
        (folder / "Paths.lean").write_text(text, encoding="utf-8")
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            for _ in range(times):
                ps.main(["--function", "f", "--out", d])
        return {p.name: p.read_text(encoding="utf-8") for p in folder.iterdir()}, out.getvalue()


class States(unittest.TestCase):
    def test_split_keeps_brackets_together(self):
        self.assertEqual(ps.split("a (b, c), ⟨d, e⟩, {f, g}, h"), ["a (b, c)", "⟨d, e⟩", "{f, g}", "h"])

    def test_which_parts_get_a_lemma(self):
        _, names, left = ps.lemmas(PATHS)
        # after0 changes a register; after1 the stack pointer (said) and memory (not said); after2 the flags.
        self.assertEqual(names["path0"], ["path0." + n for n in (
            "after0_sp", "after0_V", "after0_fl", "after1_sp", "after1_g", "after1_fl", "after2_sp", "after2_V", "after2_g",
            "out_sp", "out_V", "out_g", "out_fl")])
        self.assertEqual(left, ["path1.after3"])
        self.assertEqual(len(names["path1"]), 4)

    def test_text_of_a_lemma(self):
        body, _, _ = ps.lemmas(PATHS)
        self.assertIn("theorem after1_sp (img : Image) (t : StateSnap) (d : BitVec 64) : (after1 img t d).sp = ((after0 img t).sp + 32) "
                      ":= by rw [after1]", body)
        self.assertIn("theorem after1_g (img : Image) (t : StateSnap) (d : BitVec 64) : (after1 img t d).g = (after0 img t).g "
                      ":= by rw [after1]", body)

    def test_after_a_pair_store(self):
        """The registers are as before. An author who proves that with `dsimp only` or `rfl` runs out of memory in the kernel."""
        body, names, left = ps.lemmas(PATHS.replace("savePair t x y", "savePair t ⟨1, 124, 30, 31, 29⟩ (t.sp + offset ⟨1, 124⟩)"))
        self.assertEqual((names["path1"][:2], left), (["path1.after3_sp", "path1.after3_g"], []))
        self.assertIn("theorem after3_g (img : Image) (t : StateSnap) : (after3 img t).g = t.g := by rw [after3, ByteAccess.savePair]", body)
        self.assertIn("(after3 img t).sp = (t.sp + offset ⟨1, 124⟩) := by rw [after3, ByteAccess.savePair]", "".join(body))
        self.assertNotIn("dsimp", "".join(body))

    def test_a_state_that_is_left_out_is_named(self):
        files, out = run(PATHS)
        self.assertIn("left out, a form that this script does not know: path1.after3\n", out)
        self.assertTrue(out.startswith("17 lemmas added to "))
        self.assertNotIn("after3_", files["Paths.lean"])

    def test_flat_has_the_lemmas_of_all_paths(self):
        files, _ = run(PATHS)
        macro = [x for x in files["Paths.lean"].splitlines() if x.startswith("macro")]
        self.assertEqual(len(macro), 1)
        for name in ("OpenDoor.f.Steps.f.path0.after2_g", "OpenDoor.f.Steps.f.path1.out_sp", "OpenDoor.f.Steps.f.base31"):
            self.assertIn(name, macro[0])

    def test_the_lemmas_can_be_seen_from_the_proof(self):
        """Paths.lean is a module: what isn't public there doesn't exist for the file that imports it."""
        text = ps.written(PATHS)[0]
        self.assertTrue(text.startswith("@[expose] public noncomputable section\n"))
        self.assertEqual(text.count("section"), 1)

    def test_twice_is_once(self):
        once, twice = run(PATHS)[0], run(PATHS, 2)[0]
        self.assertEqual(once, twice)
        self.assertEqual(list(once), ["Paths.lean"])
        self.assertTrue(once["Paths.lean"].startswith(PATHS))
        self.assertEqual(once["Paths.lean"].count('macro "flat_f"'), 1)

    def test_two_functions_have_two_tactics(self):
        both = [run(text)[0]["Paths.lean"] for text in (PATHS, PATHS.replace("OpenDoor.f", "OpenDoor.g").replace("Steps.f", "Steps.g"))]
        self.assertEqual([re.findall(r'^macro "(\w+)"', t, re.M) for t in both], [["flat_f"], ["flat_g"]])

    def test_check_takes_what_paths_and_states_write(self):
        # A whole file of `paths`, not the short text above: with a frame, a branch and a store.
        words = [0xA9BE7BFD, 0x910003FD, 0xB4000041, 0xF9000040, 0xA8C27BFD, RET]
        with tempfile.TemporaryDirectory() as d:
            root = pathlib.Path(d)
            (root / "input").write_bytes(program(words))
            with contextlib.redirect_stdout(io.StringIO()):
                _, file = paths.write(root / "input", "f", [], root)
                ps.main(["--function", "f", "--out", d])
            (root / "OpenDoor" / "f.lean").touch()
            (file.parent / "Proof.lean").write_text("import OpenDoor.f.Paths\n")
            (file.parent / "Example.lean").write_text("import OpenDoor.f.Proof\n")
            text = file.read_text(encoding="utf-8")
            self.assertIn('macro "flat_f"', text)
            self.assertIn(file, check.sources(root, "f"))
            self.assertEqual(text.split("\n")[ps.flat_line(text, "f")][:14], 'macro "flat_f"')
            self.assertIsNone(ps.flat_line(text, "g"))
            file.write_text(text.replace("(try simp only [", "(try simp only [OpenDoor.f.mine, ", 1), encoding="utf-8")
            with self.assertRaisesRegex(SystemExit, "contains `macro`"):
                check.sources(root, "f")

    def test_unknown_forms(self):
        for rhs in ("f t", "⟨a, b, c⟩", "{ t with sp := a, fl := none }", "{ (f t) with fl := none }", "{ t with pc := a }"):
            self.assertIsNone(ps.parts(rhs), rhs)

    def test_refusals(self):
        for text in ("", HEAD + "end\n", PATHS.replace("namespace OpenDoor.f.Steps.f", "namespace Other")):
            with self.assertRaises(SystemExit):
                run(text)
        with self.assertRaises(SystemExit):
            ps.main(["--function", "../f", "--out", "."])


if __name__ == "__main__":
    unittest.main()
