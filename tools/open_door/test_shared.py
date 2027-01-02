# SPDX-License-Identifier: Apache-2.0
"""Descriptions that several statements use, OpenDoor/Shared/X.lean: which files belong to a check, what is refused, and what the answer says. Without Lean; the judge's side is in tricks_shared.py."""
import hashlib
import pathlib
import subprocess
import sys
import tempfile
import unittest

from tools.open_door import check, joint, shared, tricks_examples, tricks_sealed, tricks_shared

GOOD = "import CertiFFI.Card.Entry.CallSafety.JointClaim\n@[expose] public noncomputable section\nnamespace OpenDoor.Shared.{0}\ndef says : Nat := 0\nend OpenDoor.Shared.{0}\n"


class Without_words(unittest.TestCase):
    def test_the_trials_can_switch_the_list_of_words_off(self):
        """Slow trials do that, and nobody sees before they run that `check` calls the list in another way now."""
        self.assertEqual("axiom", check.refused("axiom a : False", but=("sorry",)))
        for source in (tricks_examples.NO_WORDS, tricks_sealed.NO_WORDS):
            front, end, _ = source.rpartition("sys.exit(")
            self.assertTrue(end)
            done = subprocess.run([sys.executable, "-B", "-c", front + "\nprint(check.refused('axiom a : False'), check.refused('axiom a : False', but=('sorry',)))"], cwd=check.ROOT, text=True, capture_output=True)
            self.assertEqual(("None None\n", ""), (done.stdout, done.stderr))


class Files(unittest.TestCase):
    def setUp(self):
        place = tempfile.TemporaryDirectory()
        self.addCleanup(place.cleanup)
        self.dir = pathlib.Path(place.name)
        for part in ("Proof", "Example", "Paths"):
            self.write("f", part, "import OpenDoor.f\n")
        self.write("Shared", "Debug", GOOD.format("Debug"))
        self.write("Shared", "Words", GOOD.format("Words"))

    def write(self, folder, name, text):
        file = self.dir / "OpenDoor" / folder / f"{name}.lean"
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(text, encoding="utf-8")
        return file

    def found(self, functions=("f",)):
        files = [self.dir / "OpenDoor" / "f" / f"{part}.lean" for part in ("Paths", "Proof", "Example")]
        return [file.stem for file in check.shared_files(self.dir, files, functions)]

    def refused(self):
        with self.assertRaises(SystemExit) as stop:
            self.found()
        return str(stop.exception.code)

    def uses(self, *names):
        self.write("f", "Proof", "".join(f"import OpenDoor.Shared.{n}\n" for n in names))

    def test_only_what_is_imported(self):
        self.assertEqual(self.found(), [])
        self.uses("Debug")
        self.assertEqual(self.found(), ["Debug"])

    def test_each_behind_what_it_imports_and_once(self):
        self.write("Shared", "Debug", "import OpenDoor.Shared.Words\n" + GOOD.format("Debug"))
        self.uses("Debug", "Words")
        self.write("f", "Example", "public import OpenDoor.Shared.Debug\n")
        self.assertEqual(self.found(), ["Words", "Debug"])

    def test_a_function_with_this_name_keeps_its_folder(self):
        self.uses("Debug")
        self.assertEqual(self.found(("f", "Shared")), [])

    def test_no_file_of_a_function(self):
        self.uses("Debug")
        for module in ("OpenDoor.f", "OpenDoor.f.Paths", "OpenDoor.Sharedx.A"):
            self.write("Shared", "Debug", f"import {module}\n" + GOOD.format("Debug"))
            self.assertIn(f"imports {module}. A shared file may import only the library and other shared files", self.refused())

    def test_a_circle(self):
        self.write("Shared", "Debug", "import OpenDoor.Shared.Words\n")
        self.write("Shared", "Words", "import OpenDoor.Shared.Debug\n")
        self.uses("Debug")
        self.assertIn("in a circle: Debug -> Words -> Debug", self.refused())

    def test_names(self):
        for name, why in (("Gone", "missing"), ("«a.b»", "letters, digits and _ only"), ("A.B", "letters, digits and _ only"), ("Proof", "is a file of a function"), ("memory", "is a file of a function")):
            self.uses(name)
            self.assertIn(why, self.refused())
        self.write("Shared", "debug", GOOD.format("debug"))
        self.uses("Debug", "debug")
        self.assertIn("differs from Debug only in capitals", self.refused())

    def test_words(self):
        self.uses("Debug")
        for line, word in (("theorem a : False := sorry", "sorry"), ("axiom a : False", "axiom"), ('notation "x" => 1', "notation"), ("@[simp] theorem a : 1 = 1 := rfl", "@["), ("instance : Inhabited Nat := ⟨0⟩", "instance"),
                           ("attribute [simp] a", "attribute"), ("#eval 1", "#eval"), ("  deriving BEq", "deriving")):
            self.write("Shared", "Debug", GOOD.format("Debug") + line + "\n")
            self.assertIn(f"contains `{word}`. A shared file may hold only definitions and theorems", self.refused())

    def test_only_for_the_joint_claim(self):
        """Without --joint nobody collects the files, so the import is one of a file that is not there."""
        self.uses("Debug")
        files = [self.dir / "OpenDoor" / "f" / "Proof.lean"]
        real, check.imported = check.imported, lambda command, folder, file: check.imports(file.read_text(encoding="utf-8"))
        self.addCleanup(setattr, check, "imported", real)
        with self.assertRaises(SystemExit) as stop:
            check.only_own(["lean"], self.dir, files)
        self.assertIn("Shared descriptions go only with --joint", str(stop.exception.code))
        both = [self.dir / "OpenDoor" / "Shared" / "Debug.lean", *files]
        self.assertEqual(check.only_own(["lean"], self.dir, both)["OpenDoor.f.Proof"], ["OpenDoor.Shared.Debug"])
        paths = self.write("f", "Paths", "import OpenDoor.Shared.Debug\n")
        with self.assertRaises(SystemExit):
            check.only_own(["lean"], self.dir, [*both, paths])

    def test_compiled_alone_and_before_the_others(self):
        """Lean sees a folder with nothing but the shared files, and the others get what came out of it."""
        self.uses("Debug")
        files = [self.dir / "OpenDoor" / "Shared" / "Debug.lean"]
        seen = []

        def compile_file(command, folder, file):
            seen.append(sorted(str(x.relative_to(folder)) for x in folder.rglob("*.lean")))
            file.with_suffix(".olean").write_bytes(b"made alone")
        for name, new in (("compile_file", compile_file), ("as_text", lambda command, folder, modules, goal: goal.write_text(" ".join(modules)))):
            self.addCleanup(setattr, check, name, getattr(check, name))
            setattr(check, name, new)
        with tempfile.TemporaryDirectory() as own:
            (name, text), = check.compile_shared(None, self.dir, files, pathlib.Path(own))
            self.assertEqual((name, text.read_text()), ("Debug", "OpenDoor.Shared.Debug"))
        self.assertEqual(seen, [["OpenDoor/Shared/Debug.lean"]])
        self.assertEqual(files[0].with_suffix(".olean").read_bytes(), b"made alone")


class Answer(unittest.TestCase):
    SHARED = {"file": "Debug", "says": "OpenDoor.Shared.Debug.says", "model": "OpenDoor.Shared.Debug.model", "adds": [["room", "512"], ["outside", "Outside.system\n  Blocks.none"]]}

    def lines(self, shared, sums, library=("ee", 7)):
        return "\n".join(joint.shared_lines([{"function": "g", "shared": shared}], sums, {"g": " at 0x40"}, library))

    def test_nothing_without_a_shared_file(self):
        self.assertEqual(joint.shared_lines([{"function": "g", "shared": None}], {}, {}, None), [])

    def test_each_sum_that_counts(self):
        said = self.lines(self.SHARED, {"Words": ("aa", []), "Debug": ("bb", ["Words"])})
        for part in ("SHARED DESCRIPTION of g: `OpenDoor.Shared.Debug.says`", "OpenDoor/Shared/Debug.lean, sha256 bb. It imports OpenDoor/Shared/Words.lean, sha256 aa.", "uses it for g at 0x40", "shows the same two names, the same sums and the same library", "nobody has reviewed it",
                     "room 512; outside Outside.system Blocks.none.", "This check has not looked at other answers", "sha256 ee over its 7 source files"):
            self.assertIn(part, said)
        self.assertNotIn("SHARED FILE from", said)

    def test_a_changed_description_is_not_called_shared(self):
        said = self.lines(None, {"Debug": ("bb", [])})
        self.assertIn("SHARED FILE from which the header takes no description together with its model as it stands: OpenDoor/Shared/Debug.lean, sha256 bb", said)
        self.assertNotIn("SHARED DESCRIPTION", said)
        self.assertNotIn("uses the same words", said)

    def test_what_the_statement_adds_is_short(self):
        front = "CertiFFI.Card.Entry.CallSafety.Claim.Joint."
        for field, text, said in (("entry", f"{front}Entry.at_ 2032", "entry Entry.at_ 0x7f0"), ("calls", "[2124, 8]", "calls [0x84c, 0x8]"), ("room", "512", "room 512"), ("keeps", "[2]", "keeps [2]"),
                                  ("entry", f"{front}Entry.at_ x2.y3", "entry Entry.at_ x2.y3"), ("outside", f"{front}Outside.system\n {front}Blocks.none", "outside Outside.system Blocks.none")):
            self.assertEqual(joint.added_text(field, text), said)

    def test_the_sum_of_the_library_sees_every_source_file(self):
        with tempfile.TemporaryDirectory() as place:
            root = pathlib.Path(place)
            (root / "CertiFFI" / "Card").mkdir(parents=True)
            (root / "CertiFFI" / "Card" / "A.lean").write_text("a")
            (root / "lake-manifest.json").write_text("{}")
            first = joint.library_sum(root)
            self.assertEqual(first[1], 2)
            (root / "CertiFFI" / "Card" / "A.olean").write_text("not a source")
            self.assertEqual(joint.library_sum(root), first)
            for file, text in (("CertiFFI/Card/A.lean", "b"), ("lake-manifest.json", "[]"), ("CertiFFI/B.lean", "")):
                before = joint.library_sum(root)
                (root / file).write_text(text)
                self.assertNotEqual(joint.library_sum(root)[0], before[0], file)

    def test_a_library_that_nobody_can_name(self):
        self.assertIn("This check can't say which library it used", self.lines(self.SHARED, {"Debug": ("bb", [])}, None))

    def test_sums_reach_through_imports(self):
        with tempfile.TemporaryDirectory() as place:
            files = []
            for name, text in (("A", "def a := 1\n"), ("B", "import OpenDoor.Shared.A\n"), ("C", "import OpenDoor.Shared.B\n")):
                files.append(pathlib.Path(place) / f"{name}.lean")
                files[-1].write_text(text)
            sums = joint.shared_sums(pathlib.Path(place), files)
            self.assertEqual(sums["C"][1], ["A", "B"])
            self.assertEqual(sums["A"][0], hashlib.sha256(b"def a := 1\n").hexdigest())


class Report(unittest.TestCase):
    """The command `shared`: it reads what `check` printed."""
    def answer(self, name, who, sums, room, outside="Outside.quiet", says="a", model="b", library=None):
        entry = {"function": who, "shared": {"file": "Debug", "says": says, "model": model, "adds": [["entry", "Entry.at_ 5"], ["room", room], ["calls", "[1, 2]"], ["outside", outside]]}}
        return "\n".join([f"THE STATEMENT, OpenDoor.{name}.result:", *joint.shared_lines([entry], sums, {}, library), "VERDICT: conditional"])

    def setUp(self):
        place = tempfile.TemporaryDirectory()
        self.addCleanup(place.cleanup)
        self.dir = pathlib.Path(place.name)
        for file, text in {"Shared/Words": "def a := 1\n", "Shared/Debug": "import OpenDoor.Shared.Words\n", "f/Proof": "import OpenDoor.Shared.Debug\n", "g/Proof": "import OpenDoor.Shared.Debug\n", "g/Paths": "import OpenDoor.g\n"}.items():
            (self.dir / "OpenDoor" / file).parent.mkdir(parents=True, exist_ok=True)
            (self.dir / "OpenDoor" / f"{file}.lean").write_text(text)
        self.sums = joint.shared_sums(self.dir, [self.dir / "OpenDoor" / "Shared" / f"{x}.lean" for x in ("Words", "Debug")])

    def test_who_imports(self):
        said = "\n".join(shared.report(self.dir, {}))
        self.assertIn("NO VERDICT", said)
        self.assertRegex(said, r"Shared/Words\.lean, sha256 [0-9a-f]{64}: imported by f/Proof\.lean, g/Proof\.lean")
        (self.dir / "OpenDoor" / "Shared" / "Words.lean").unlink()
        self.assertIn("OpenDoor/Shared/Words.lean, MISSING: imported by f/Proof.lean", "\n".join(shared.report(self.dir, {})))

    def test_what_differs_beside_one_description(self):
        said = "\n".join(shared.report(self.dir, {"1": self.answer("f", "log", self.sums, "512"), "2": self.answer("g", "log", self.sums, "64"), "3": "VERDICT: refused"}))
        self.assertIn("DIFFERENT `room` beside the same description, `a` with the model `b` from OpenDoor/Shared/Debug.lean: 512 in f (of log); 64 in g (of log)", said)
        self.assertNotIn("DIFFERENT `outside`", said)
        self.assertIn("f (1): the description of log is `a` with the model `b` from OpenDoor/Shared/Debug.lean, as it is now", said)
        self.assertNotIn("DIFFERENT DESCRIPTIONS", said)
        self.assertIn("THE LIBRARY IS NOT KNOWN in f (1), g (2): ", said)
        self.assertIn("3: NOT READ", said)

    def test_two_descriptions_in_one_file_are_not_the_same(self):
        for says, model in (("quiet", "b"), ("a", "weak")):
            for room in ("64", "512"):
                said = "\n".join(shared.report(self.dir, {"1": self.answer("f", "log", self.sums, "512"), "2": self.answer("g", "log", self.sums, room, says=says, model=model)}))
                self.assertNotIn("beside the same description", said)
                self.assertIn(f"DIFFERENT DESCRIPTIONS of log: `a` with the model `b` in f; `{says}` with the model `{model}` in g", said)
        said = "\n".join(shared.report(self.dir, {"1": self.answer("f", "log", self.sums, "512"), "2": self.answer("g", "warn", self.sums, "64", says="quiet")}))
        self.assertNotIn("DIFFERENT", said)

    def test_which_last_lines_are_accepted(self):
        body = self.answer("f", "log", self.sums, "512").rpartition("\n")[0]
        good = ["checked", "conditional", *(f"{x}, {y}" for x in ("statement by the user", "can arrive at a trap", "no covered call returns") for y in ("checked", "conditional"))]
        self.assertEqual(shared.accepted(), {f"VERDICT: {x}" for x in good})
        for last in good:
            with self.subTest(last):
                self.assertTrue(shared.told(f"{body}\nVERDICT: {last}")[1])
        for last in ("VERDICT: refused", "VERDICT: not judged", "VERDICT: refused, checked", "VERDICT: checked, statement by the user", check.NOTHING_PROVED):
            with self.subTest(last):
                self.assertFalse(shared.told(f"{body}\n{last}")[1])

    def test_the_library_counts(self):
        one, other = ("1" * 64, 7), ("2" * 64, 7)
        def said(*libraries):
            return "\n".join(shared.report(self.dir, {str(i): self.answer(f"f{i}", "log", self.sums, "512", library=x) for i, x in enumerate(libraries)}))
        self.assertNotIn("LIBRAR", said(one, one))
        self.assertIn(f"DIFFERENT LIBRARIES, so the same words can mean something else: sha256 {one[0]} in f0 (0); sha256 {other[0]} in f1 (1)", said(one, other))
        self.assertIn("THE LIBRARY IS NOT KNOWN in f1 (1): ", said(one, None))
        self.assertNotIn("DIFFERENT LIBRARIES", said(one, None))

    def test_an_answer_from_another_version(self):
        text = self.answer("f", "log", self.sums, "512")
        (self.dir / "OpenDoor" / "Shared" / "Words.lean").write_text("def a := 2\n")
        self.assertIn("BUT NOT AS IT IS NOW: Words changed or gone", "\n".join(shared.report(self.dir, {"1": text})))


class Trials(unittest.TestCase):
    """The trials fit the example: each one changes what it says. Lean is not started."""
    def test_each_shared_file_is_one_that_check_takes(self):
        text = (check.ROOT / "docs/by-hand/examples/soft/Proof.lean").read_text(encoding="utf-8")
        self.assertTrue(tricks_shared.OLD_SAYS.search(text))
        model = tricks_shared.OLD_MODEL.search(text)[2]
        self.assertIn("4095", model)
        for name, (parts, says, its, _, wanted, _, no_words) in tricks_shared.trials(model).items():
            for part in parts.values():
                if not no_words:
                    self.assertIsNone(check.refused(part) or check.refused("\n".join(x for x in part.split("\n") if x not in check.WRITTEN), check.IN_HELPERS), name)
            self.assertTrue(wanted and says and its, name)

    def test_the_example_with_blocks_has_what_the_trial_moves(self):
        base = check.ROOT / "docs/by-hand/examples/enlarge"
        own = tricks_shared.GROW.search((base / "Proof.lean").read_text(encoding="utf-8"))[0]
        self.assertTrue("abbrev growSays : Described" in own and "def growModel : growSays.Dealing" in own and "Assumption" not in own)
        self.assertIsNone(check.refused(own) or check.refused(own, check.IN_HELPERS))
        self.assertEqual((base / "Example.lean").read_text(encoding="utf-8").count("\nnoncomputable section\n"), 1)


if __name__ == "__main__":
    unittest.main()
