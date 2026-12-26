# SPDX-License-Identifier: Apache-2.0
"""Test the example on which program and model differ, and the file with the goals alone."""
import json
import re
import shutil
import subprocess
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from . import alone, differ, matrix

FILE = """abbrev U := BitVec 64
abbrev U32 := BitVec 32
layout Demo from image using AAPCS64
def m (y : U32) : U32 := y + 1
certify Demo.f (y : U32 @ x0) returns U32 @ x0 frame 0 keeps abi models m
"""
BEFORE = "import X.Gen.Image\nopen CertiFFI X\nopen scoped Y\n"


def found(*inputs, name="Demo.f", program="1", model="2"):
    return dict(name=name, found=True, tried=3, program=program, model=model,
                inputs=[dict(dict(given=True, low=None), **x) for x in inputs])


def vector(*xs):
    items = [".List.nil"]
    for x in reversed(xs):
        items = [".List.cons", x, items]
    return [".Vector.mk", [".Array.mk", items]]


def values(*xs):
    return vector(*xs)[1][1]


class MessageTests(unittest.TestCase):
    def said(self, entry, text=FILE):
        entry["shown"] = differ.shown(entry, text)
        return differ.message(dict(ran=True, functions=[entry]))

    def test_both_values_and_the_input_are_shown(self):
        said = self.said(found(dict(name="y", value="4294967295")))
        self.assertTrue(said.startswith("The program and the model of Demo.f differ for this input:\n  y = 4294967295 (0xffffffff)\n"
                                        "  The program gives 1\n  The model gives   2\n"), said)
        # It never says which of the two is wrong.
        self.assertIn("the tool can't know which of the two is wrong, the program or the model.", said)
        # The part of the guide that the message names is there.
        part = re.search(r'see "(.*?)" in docs/MATRIX\.md\.', said)[1]
        self.assertIn(f"\n### {part}\n", (Path(__file__).parents[3] / "docs/MATRIX.md").read_text())

    def test_a_register_that_is_wider_than_the_argument(self):
        self.assertIn("  y = 4294967297 (0x100000001). This is the whole register. Your model gets its low 32 bits: 1\n",
                      self.said(found(dict(name="y", value=str(2**32 + 1), low=32))))
        self.assertNotIn("register", self.said(found(dict(name="y", value="7", low=32))))

    def test_fields_and_names_come_from_the_file_of_the_author(self):
        text = FILE.replace("AAPCS64\n", "AAPCS64\n  struct T size 8 [a : U32 @ 0, b : U32 @ 4]\n").replace("(y : U32 @ x0)", "(t : roStruct T @ x0)")
        pair = [".Prod.mk", vector("5"), [".Prod.mk", vector("6"), [".PUnit.unit"]]]
        self.assertIn("  t = (a = 5, b = 6)\n", self.said(found(dict(name="s✝", given=False, value=pair)), text))
        lists = FILE.replace("(y : U32 @ x0)", "(out : woArray U32 @ x3 length x2) (a : roArray U32 @ x0 length x2) (k : U32 @ x1)")
        said = self.said(found(dict(name="xs", given=False, value=values("1", "2")), dict(name="key", given=False, value="3")), lists)
        self.assertIn("  a = [1, 2]\n  k = 3\n", said)
        # The names do not fit: then none is claimed.
        self.assertIn("  input 1 = 3\n", self.said(found(dict(name="key", given=False, value="3")), lists))

    def test_a_long_list_is_short(self):
        self.assertEqual(differ.show(values(*["0"] * 256)), "256 values, all 0")
        self.assertEqual(differ.show(values(*["0"] * 3, "7", *["0"] * 252)), "256 values, 0 except [3] = 7")
        self.assertIn(" and 239 others", differ.show(values("0", *map(str, range(256)))))
        self.assertEqual(differ.show(values()), "[]")

    def test_none_found_shows_nothing(self):
        none = dict(name="Demo.f", found=False, tried=20000)
        said = differ.message(dict(ran=True, functions=[none]))
        self.assertIn("This does not show that they agree: they can still differ for another input.", said)
        # Of several functions only one with an open goal is named.
        two = dict(ran=True, functions=[none, dict(none, name="Demo.g")])
        self.assertEqual(re.findall(r"inputs for (\S+)", differ.message(two, "In certify Demo.g:\n⊢ x = 1")), ["Demo.g"])
        for silent in ({}, dict(ran=False, reason="x"), dict(ran=True, functions=[dict(name="f", skipped="no equation")]),
                       dict(ran=True, functions=[dict(none, tried=0)])):
            self.assertEqual(differ.message(silent), "")


class HookTests(unittest.TestCase):
    OPEN = dict(status="command_failed", stage="Author", attempt=1, abi="scalar", value_goals="⊢ x = 1")

    def test_only_after_an_open_goal_of_pass_1(self):
        self.assertTrue(matrix.goal_left(self.OPEN))
        self.assertTrue(matrix.goal_left(dict(self.OPEN, value_goals=None, undecided=True)))
        for change in (dict(status="pass"), dict(status="gap"), dict(stage="Gen.Image"), dict(attempt=2), dict(by_hand=True),
                       dict(abi="array"), dict(abi="values"), dict(abi="overlap"), dict(abi="structwrite"), dict(value_goals=None), dict(first_error="x"),
                       dict(wrong_type=["m", "a", "b"]), dict(stopped_after=3)):
            self.assertFalse(matrix.goal_left({**self.OPEN, **change}), change)

    def test_the_message_changes_no_other_word(self):
        report = dict(self.OPEN, author_errors="Author-errors.txt")
        entry = found(dict(name="y", value="0"))
        entry["shown"] = differ.shown(entry, FILE)
        more = matrix.summary(dict(report, differ=dict(ran=True, functions=[entry]), alone="Goals-alone.lean"))
        self.assertTrue(more.startswith(matrix.summary(report) + "\nThe program and the model of Demo.f differ"))
        self.assertIn("\nGoals-alone.lean in the output folder has each open goal alone", more)

    def test_an_open_comparison_begins_with_not_passed(self):
        report = dict(self.OPEN, author_errors="Author-errors.txt")
        for more in ({}, dict(exhausted=True), dict(value_goals=None, undecided=True), dict(value_goals=None, program_value="x")):
            self.assertTrue(matrix.summary({**report, **more}).startswith("NOT PASSED. This alone doesn't mean that the function has a fault.\n"), more)
        # The other refusals say so themselves, and pass 2 and the way by hand have their own words.
        for other in (dict(attempt=2), dict(status="gap", stage="generate", reason="x"), dict(value_goals=None), dict(first_error="x"),
                      dict(said="x", by_hand=True), dict(wrong_type=["m", "a", "b"])):
            self.assertNotIn("NOT PASSED", matrix.summary({**report, **other}), other)

    def test_a_failure_of_the_step_is_only_noted(self):
        with TemporaryDirectory() as tmp:
            out = Path(tmp)
            self.assertEqual(differ.look(out, ["lake", "build", "X"], {"f"}), dict(ran=False, reason="FileNotFoundError"))
            (out / "input.lean").write_text(FILE)
            (out / "Author.lean").write_text(BEFORE + FILE + "    by rfl\n")
            self.assertEqual(differ.look(out, ["true", "build", "X"], {"f"}), dict(ran=False, reason="see differ.log"))
            with patch.object(differ, "SECONDS", 0.2):
                self.assertEqual(differ.look(out, ["sh", "-c", "sleep 60", "build", "X"], {"f"}), dict(ran=False, reason="see differ.log"))

    def test_a_caller_needs_a_proof_of_what_it_calls(self):
        """f returns g(x) * 2 and has the right model. The model of g is wrong, and it stands in the goal of f (R1)."""
        lines = [dict(found(dict(name="x", value="0"), name="Demo.g.certified"), calls=False),
                 dict(found(dict(name="x", value="0"), name="Demo.f.certified", program="4"), calls=True),
                 dict(name="Demo.h.certified", found=False, tried=9, calls=True)]
        with TemporaryDirectory() as tmp:
            out = Path(tmp)
            (out / "input.lean").write_text(FILE)
            (out / "Author.lean").write_text(BEFORE + FILE)
            (out / "said").write_text("".join(f"DIFFER\t{json.dumps(x)}\n" for x in lines))
            lake = ["sh", "-c", f"cat {out / 'said'}", "build", "X"]
            for open_ones, kept in (({"g"}, ["Demo.g"]), ({"g", "f"}, ["Demo.g"]), ({"f"}, ["Demo.g", "Demo.f"]), (None, ["Demo.g"])):
                result = differ.look(out, lake, open_ones)
                self.assertEqual([x["name"] for x in result["functions"] if "skipped" not in x], kept, open_ones)
                self.assertNotIn("Demo.h", differ.message(result, "In certify Demo.h:\n⊢ x = 1"))
            self.assertNotIn("The program gives 4", differ.message(differ.look(out, lake, {"g"})))

    def test_which_functions_have_no_proof(self):
        author = "theorem own : 1 = 1 := by\n  rfl\ncertify Demo.g models m\n    by x\ncertify Demo.f models m\n    by x\n"
        with TemporaryDirectory() as tmp:
            out = Path(tmp)
            (out / "Author.lean").write_text(author)
            for lines, want in (((3,), {"g"}), ((3, 6), {"g", "f"}), ((6, 6), {"f"}), ((2, 3), None), ((), None)):
                (out / "Author.log").write_text("".join(f"error: X/Author.lean:{n}:0: unsolved goals\n⊢ x = 1\n" for n in lines))
                self.assertEqual(matrix.unproved(out), want, lines)

    def test_the_rules_have_a_row_in_the_lock(self):
        lock = (Path(__file__).parents[2] / "lock.tsv").read_text()
        for name in ("differ.lean", "differ.py", "alone.py"):
            self.assertIn(f"\ttools/walk_gen/safety/{name}\t", lock)

    def test_the_proofs_are_replaced_and_the_text_stays(self):
        text = FILE + "certify Demo.g (y : U32 @ x0) returns U32 @ x0 frame 0 keeps abi models m\n"
        whole = differ.program(text, BEFORE)
        self.assertEqual(whole.count(f"\n  by differ {differ.COUNT} "), 2)
        self.assertLess(whole.index("import X.Gen.Image"), whole.index("namespace Differ"))
        self.assertLess(whole.index("end Differ"), whole.index("open CertiFFI X"))
        rest = re.sub(r"\n  by differ \d+ \d+\n", "", whole)
        self.assertTrue(rest.endswith("open scoped Y\n" + text))


class AloneTests(unittest.TestCase):
    ERRORS = """error: X/Author.lean:15:0: unsolved goals
case isTrue
y✝ k✝ : BitVec 64
y : BitVec 32
h✝¹ : y =
  1#32
h✝ : 2 < k✝.toNat
⊢ y + 1#32 =
    y

case isFalse
y : BitVec 32
⊢ y = 0#32
error: X/Author.lean:19:0: something else
z : Nat
⊢ z = 1
"""

    def test_goals_as_statements(self):
        first, second = alone.goals(self.ERRORS)
        self.assertEqual(alone.example(*first), "example (k_1 : BitVec 64) (y : BitVec 32) (h_2 : y =\n  1#32) (h_1 : 2 < k_1.toNat) :\n"
                         "    y + 1#32 =\n    y := by\n  sorry\n")
        self.assertEqual(alone.example(*second), "example (y : BitVec 32) :\n    y = 0#32 := by\n  sorry\n")

    def test_every_goal_is_in_the_file(self):
        with TemporaryDirectory() as tmp:
            out = Path(tmp)
            (out / "input.lean").write_text(FILE)
            (out / "e.txt").write_text("error: X/Author.lean:1:0: unsolved goals\n" + "".join(f"y : BitVec 32\n⊢ y = {i}#32\n\n" for i in range(9)))
            self.assertEqual(alone.write(out, "e.txt", ["sh", "-c", "echo 'declaration uses `sorry`'", "build", "X"]), alone.FILE)
            self.assertEqual((out / alone.FILE).read_text().count("\nexample "), 9)

    def test_the_layout_gives_the_types(self):
        text = FILE.replace("AAPCS64\n", "AAPCS64\n  struct T size 12 [a : U32 @ 0, b : U32 @ 4, c : U8[4] @ 8]\n").replace("(y : U32 @ x0)", "(t : roStruct T @ x0)")
        shown = alone.definitions(text)
        self.assertIn("structure T where\n  a : BitVec 32\n  b : BitVec 32\n", shown)
        self.assertNotRegex(shown, "certify|layout")
        self.assertIn("def m (y : U32) : U32 := y + 1", shown)

    def test_a_file_that_lean_does_not_read_is_not_offered(self):
        with TemporaryDirectory() as tmp:
            out = Path(tmp)
            (out / "input.lean").write_text(FILE)
            (out / "Author-errors.txt").write_text(self.ERRORS)
            self.assertIsNone(alone.write(out, "Author-errors.txt", ["false", "build", "X"]))
            self.assertFalse((out / alone.FILE).exists())
            good = ["sh", "-c", "echo 'declaration uses `sorry`'", "build", "X"]
            self.assertEqual(alone.write(out, "Author-errors.txt", good), alone.FILE)
            self.assertIsNone(alone.write(out, "missing.txt", good))


@unittest.skipUnless(shutil.which("lean"), "needs Lean")
class LeanTests(unittest.TestCase):
    """The rules on statements alone, without the library."""

    def run_on(self, *statements, head=""):
        body = "".join(f"theorem t{i} {s} := by differ 3000 4000\n" for i, s in enumerate(statements))
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "Test.lean"
            path.write_text(differ.RULES.read_text() + head + body)
            done = subprocess.run(["lean", "-j1", "-DElab.async=false", str(path)], capture_output=True, text=True)
        self.assertEqual(done.returncode, 0, done.stdout)
        entries = [json.loads(line.split("\t")[1]) for line in done.stdout.splitlines() if line.startswith("DIFFER\t")]
        self.assertEqual([x["name"] for x in entries], [f"t{i}" for i in range(len(statements))])
        return entries

    def test_an_edge_is_found(self):
        pages, up = self.run_on("(n : BitVec 32) : (n + 4095#32) >>> 12 = n / 4096 + (if n % 4096 = 0 then 0 else 1)",
                                "(a : BitVec 32) : (a + 1000#32) >>> 10 = (a + 1001) / 1024")
        n = int(pages["inputs"][0]["value"])
        self.assertTrue(4294963201 <= n <= 4294967295)
        self.assertEqual((int(pages["program"]), int(pages["model"])), ((n + 4095) % 2**32 >> 12, n // 4096 + 1))
        self.assertEqual(int(up["inputs"][0]["value"]) % 1024, 23)

    def test_equal_sides_get_no_input(self):
        for entry in self.run_on(
                "(p b m : BitVec 32) : (if m ≤ p then m else if b ≤ m - p then p + b else m) = if p.toNat + b.toNat ≤ m.toNat then p + b else m",
                "(v : BitVec 64) : BitVec.sshiftRight (0#64 - ((v &&& 3) >>> (1 : Nat))) 62 = BitVec.sshiftRight (0#64 - ((v &&& 3) >>> (1 : Nat))) 63",
                "(xs : List (BitVec 8)) : xs.reverse.reverse = xs"):
            self.assertFalse(entry["found"], entry)
            self.assertGreater(entry["tried"], 50, entry)

    def test_a_caller_is_recognized(self):
        head = """def program (child : BitVec 64 → BitVec 64) (x : BitVec 64) : BitVec 64 := child x * 2
def mg (x : BitVec 64) : BitVec 64 := x + 2
def mf (x : BitVec 64) : BitVec 64 := (x + 1) * 2
"""
        calls, handed, alone_ = self.run_on("(x : BitVec 64) : program mg x = mf x", "(x : BitVec 64) : program id x = mf x",
                                            "(x : BitVec 64) : x + 1 = mf x", head=head)
        self.assertEqual([x["calls"] for x in (calls, handed, alone_)], [True, True, False])
        self.assertEqual((calls["program"], calls["model"]), ("4", "2"))

    def test_a_condition_is_respected(self):
        small, size, both = self.run_on("(x : BitVec 64) (h : x ≤ 9#64) : x / 10 = 0#64", "(xs : List (BitVec 8)) (h : xs.length = 4) : xs.length = 4",
                                        "(xs ys : List (BitVec 8)) (h : xs.length = ys.length) : xs.length = 5")
        self.assertFalse(small["found"] or size["found"])
        self.assertGreater(min(small["tried"], size["tried"]), 50)
        xs, ys = (differ._items(x["value"]) for x in both["inputs"])
        self.assertEqual(len(xs), len(ys))

    def test_a_rare_difference_is_not_found(self):
        """As in the function toZero (D4565): the sides differ for few of the 2^64 inputs, and finding nothing shows nothing."""
        entry, = self.run_on("(x : BitVec 64) : x * 4294968273#64 = if x * 4294968273#64 = 81985529216486895#64 then 0#64 else x * 4294968273#64")
        self.assertFalse(entry["found"])
        self.assertIn("This does not show that they agree", differ.message(dict(ran=True, functions=[entry])))

    def test_what_the_kernel_does_not_compute_is_dropped(self):
        entry, loop = self.run_on("(x : BitVec 64) : hidden x = x", "(inv : Nat → Prop) : inv 0 ∧ inv 1", head="opaque hidden (x : BitVec 64) : BitVec 64\n")
        self.assertEqual((entry["found"], entry["tried"]), (False, 0))
        self.assertEqual(loop["skipped"], "no equation")


if __name__ == "__main__":
    unittest.main()
