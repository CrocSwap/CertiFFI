# SPDX-License-Identifier: Apache-2.0
"""Tests of `check --variable`, without gcc and Lean: what is given to the judge, what is printed, and what is refused before the judge is asked."""
import pathlib
import tempfile
import unittest
from unittest import mock

from tools.open_door import check, memory, test_check, variables
from tools.open_door.test_variables import build_elf

COUNT, LAST, TABLE, FIXED = 0x60494200, 0x60494208, 0x60412000, 0x60412020
SYMBOLS = [("f", 2, 1, 0x60401000, 4), ("count", variables.STT_OBJECT, 6, COUNT, 8), ("last", variables.STT_OBJECT, 6, LAST, 4),
           ("twin", variables.STT_OBJECT, 6, 0x60494210, 8), ("twin", variables.STT_OBJECT, 6, 0x60494218, 8), ("price", variables.STT_OBJECT, 2, TABLE, 8),
           ("fixed", variables.STT_OBJECT, 2, FIXED, 4), ("errno", variables.STT_TLS, 7, 0, 4), ("empty", variables.STT_OBJECT, 6, 0x60494220, 0),
           ("slot", variables.STT_OBJECT, 8, 0x60494100, 8)]
LINE = "memory (x : U32 @ x0) returns U64 @ x0 variables rw count : U64, rw last : U32"
PLACES = {"count": ("count", COUNT, 8, True), "last": ("last", LAST, 4, True)}


def setUpModule():
    """The tests here are about check.py with the claim CertifiedVars open. Not every version opens it: `claimsOpen` in judge.lean."""
    patch = mock.patch.object(check, "claims_open", return_value={"CertifiedVars"})
    patch.start()
    unittest.addModuleCleanup(patch.stop)
    test_check.without_lean()


class VariableTests(unittest.TestCase):
    judged, judged_again = test_check.CallTests.judged, test_check.CallTests.judged_again

    def setUp(self):
        held = tempfile.TemporaryDirectory()
        self.addCleanup(held.cleanup)
        self.dir, self.symbols, self.more = pathlib.Path(held.name).resolve(), SYMBOLS, {}

    def elf(self, functions):
        path = self.dir / "program"
        path.write_bytes(build_elf(symbols=self.symbols, **self.more))
        return path

    def asked(self, *options, answer=(True, True), text=None):
        """The whole of check with Lean played. `answer`: for each variable whether the statement says that it may change, as the judge gives it back."""
        if text is not None:
            (self.dir / "OpenDoor" / "f").mkdir(parents=True, exist_ok=True)
            (self.dir / "OpenDoor" / "f" / "Memory.lean").write_text(text, encoding="utf-8")
        said, run = self.judged({"f": None}, "f", options, {
            "claim": check.CLAIMS + "Memory.CertifiedVars", "statement": "S", "example": "E", "definitions": [], "axioms": [], "replayed": 1, "variables": list(answer)})
        judge = [c.args for c in run.call_args_list if test_check.judges(c.args[0])]
        return said, judge[-1] if judge else None

    def written(self, line=LINE, places=PLACES):
        writer = memory.Writer("f", memory.read(line), line, memory.RULES)
        writer.var_places = places
        return writer.text()

    def test_variables_are_read_from_the_file_and_given_to_the_judge(self):
        said, judge = self.asked("--variable", "count", "--variable", "fixed", answer=(True, False))
        self.assertEqual(self.code, 0, said)
        self.assertEqual(judge[-2:], (f"variable:count:{COUNT}:8:rw", f"variable:fixed:{FIXED}:4:ro"))
        self.assertIn(f"  count at {COUNT:#x}, 8 bytes, .bss, may change\n  fixed at {FIXED:#x}, 4 bytes, .rodata, only read\n", said)
        self.assertIn("It holds only if nothing else changes them during the call", said)
        self.assertIn("there is a run without interruption", said)      # The words for the library's claim
        said, judge = self.asked("--variable", f"twin={0x60494218:#x}", answer=(False,))
        self.assertEqual(judge[-1], f"variable:twin:{0x60494218}:8:rw")
        self.assertIn("8 bytes, .bss, only read", said)                 # What the statement says, not what the file allows
        said, judge = self.asked(answer=())
        self.assertFalse([x for x in judge if str(x).startswith("variable:")])
        self.assertNotIn("VARIABLES OF THE PROGRAM", said)

    def test_a_version_that_does_not_open_the_claim(self):
        with mock.patch.object(check, "claims_open", return_value=set()):
            said, judge = self.asked("--variable", "count", answer=(True,))
        self.assertEqual(said, "ERROR: --variable: this check does not support that claim yet")
        self.assertIsNone(judge)

    def test_a_constant_may_stand_beside_a_variable(self):
        said, judge = self.asked("--constant", "price", "--variable", "count", answer=(True,))
        self.assertEqual(judge[-2:], (f"constant:{TABLE}:0,0,0,0,0,0,0,0", f"variable:count:{COUNT}:8:rw"))
        self.assertIn("CONSTANTS OF THE PROGRAM FILE", said)
        self.assertIn("VARIABLES OF THE PROGRAM", said)

    def test_a_wrong_variable_is_refused_before_the_judge(self):
        for asked, why in (("other", "no symbol named other"), ("twin", "2 symbols named twin"), (f"count={LAST:#x}", "no symbol named count stands at"),
                           ("errno", "thread-local"), ("empty", "size 0"), ("slot", "loader table"), ("f", "is not a variable")):
            with self.subTest(asked=asked):
                said, judge = self.asked("--variable", asked)
                self.assertTrue(said.startswith("ERROR: --variable"), said)
                self.assertIn(why, said)
                self.assertIsNone(judge)

    def test_not_yet_with_other_options(self):
        for more in (["--callee", "g"], ["--assumed", "g"], ["--library", "memcpy"], ["--never", "g"]):
            with self.subTest(more=more):
                said, judge = self.asked("--variable", "count", *more)
                self.assertIn("--variable doesn't go together with", said)
                self.assertIsNone(judge)

    def test_in_a_file_that_is_loaded_at_any_address_only_the_joint_claim(self):
        self.more = {"e_type": 3, "add_dynamic": True}
        said, judge = self.asked("--variable", "count")
        self.assertIn("ERROR: the first load segment doesn't begin in the first page", said)       # joint.py reads the file more strictly. Its own tests: test_joint.py.
        self.assertIsNone(judge)

    def test_a_judge_that_leaves_a_variable_out_is_refused(self):
        for answer in ((), (True,), (True, True, True)):
            with self.subTest(answer=answer):
                said, _ = self.asked("--variable", "count", "--variable", "last", answer=answer)
                self.assertIn("NOT CHECKED: the judging program did not answer for each variable", said)

    def test_the_description_names_the_variables_that_are_compared(self):
        both = ("--variable", "count", "--variable", "last")
        real = self.judged

        def keep(functions, name, options, answer):     # `judged` writes an empty Memory.lean. Here it must be the one under test.
            real(functions, name, options, answer)
            (self.dir / "OpenDoor" / "f" / "Memory.lean").write_text(self.text, encoding="utf-8")
            return self.judged_again(self.dir / "program", name, options, answer)
        self.judged = keep
        self.text = good = self.written()
        said, judge = self.asked(*both)
        self.assertIsNotNone(judge, said)
        self.assertIn("  " + LINE, said)
        self.assertEqual([x for x in judge if str(x).startswith("variable:")], [f"variable:count:{COUNT}:8:rw", f"variable:last:{LAST}:4:rw"])
        moved = self.written(places={**PLACES, "count": ("count", 0x60494210, 8, True)})
        for old, new in (("rw count", "ro count"), ("last : U32", "last : U64"), ("rw last : U32", "rw last = count : U32"), ("[⟨0, 8, 1, []⟩], true⟩", "[⟨0, 8, 1, []⟩], false⟩")):
            self.assertEqual(good.count(old), 1, old)
        for text, options, why in ((good, (), "--variable gives 0"), (good, both[:2], "--variable gives 1"), (good, both[2:] + both[:2], "in the same order"),
                                   (good, ("--variable", "count", "--variable", "fixed"), "in the same order"), (moved, both, "8 bytes at 0x60494210 there"),
                                   (good.replace("rw count", "ro count"), both, "Memory.lean"), (good.replace("last : U32", "last : U64"), both, "Memory.lean"),
                                   (good.replace("rw last : U32", "rw last = count : U32"), both, "Memory.lean"),
                                   (good.replace("[⟨0, 8, 1, []⟩], true⟩", "[⟨0, 8, 1, []⟩], false⟩"), both, "Memory.lean")):
            with self.subTest(options=options, why=why):
                self.text = text
                said, judge = self.asked(*options)
                self.assertIn("NOT CHECKED: OpenDoor/f/Memory.lean", said)
                self.assertIn(why, said)
                self.assertIsNone(judge)


if __name__ == "__main__":
    unittest.main()
