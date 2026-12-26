# SPDX-License-Identifier: Apache-2.0
"""Test the public command contract on synthetic declarations and probe logs."""
from contextlib import redirect_stdout
from io import StringIO
import ast
import json
import os
import re
import sys
import unittest
from pathlib import Path
from types import SimpleNamespace
from tempfile import TemporaryDirectory
from unittest.mock import patch

from . import certification, divide_value, typed_spec, write_spec
from .compose import Gap
from .loop_paths import Path as Segment
from . import compiled, matrix, result_regs, scalar_value
from .matrix import (FULL, author, author_errors, check_reading, decision, declared_shape, main, other_reading, record_command,
                     run_case, summary)


class Told:
    """Stands in for the compiled checker (test_compiled.py). `steps` has what a run did with it, in order."""
    steps = []

    def __init__(self, text, folder, lake):
        self.steps.append("start")

    def finish(self, report):
        self.steps.append("finish")
        report["acceptance_files"] = {"Run.lean": "hash"}

    def question(self, key, *args):
        self.steps.append(key)
        return ["compiled", key, *args], {}

    def end(self):
        self.steps.append("end")


def setUpModule():
    stand_in = patch.object(matrix, "Compiled", Told)
    stand_in.start()
    unittest.addModuleCleanup(stand_in.stop)


class MatrixTests(unittest.TestCase):
    def test_pass_2_shows_the_first_error_of_the_author(self):
        head = "import A\nopen A\n"
        text = ("def m (x : BitVec 64) := x\nlayout Demo from image using AAPCS64\n"
                "certify Demo.f (x : U @ x0) returns x0 frame 0 keeps abi models m by\n  exact wrong x\n")
        def shown(errors, attempt=2, text=text, author=None):
            report = dict(stage="Author", status="command_failed", commands={}, attempt=attempt, abi="scalar", symbols=["f"], layout="Demo")
            with TemporaryDirectory() as tmp, self.assertRaises(RuntimeError):
                (Path(tmp) / "input.lean").write_text(text)
                (Path(tmp) / "Author.lean").write_text(head + text if author is None else author)
                record_command(Path(tmp), "Author", [sys.executable, "-c", f"print({errors!r}); raise SystemExit(1)"], report)
            return summary(report)
        place = "error: X/Author.lean:6:8: "
        one, two = place + "Unknown identifier `wrong`", "error: X/Author.lean:7:0: a later one"
        # The two lines that the tool puts above the file are not counted.
        self.assertEqual(shown(one + "\n" + two), "Author check failed. See Author-errors.txt\nLean's first error:\n"
                         "line 4, column 9: Unknown identifier `wrong`")
        # Pass 1 is the tool's own proof.
        self.assertEqual(shown(one, attempt=1), "Author check failed. See Author-errors.txt")
        # An open goal is shown once.
        goal = shown(place + "unsolved goals\nx : BitVec 64\n⊢ x = 1#64")
        self.assertEqual((goal.count("⊢ x = 1#64"), goal.count("first error")), (1, 0))
        # An error before the open goal is named too.
        both = shown(one + "\nerror: X/Author.lean:5:0: unsolved goals\nx : BitVec 64\n⊢ x = 1#64")
        self.assertIn("⊢ x = 1#64\nLean's first error:\nline 4, column 9: Unknown identifier `wrong`", both)
        late = shown(place + "(deterministic) timeout at `whnf`, maximum number of heartbeats (200000) has been reached")
        self.assertIn("This decides nothing", late)
        self.assertIn("\nline 4, column 9: (deterministic) timeout", late)
        long = shown(place + "no\n" + "\n".join(f"  row {i}" for i in range(80)))
        self.assertIn("  row 23\nThis is only the start of it. All of it is in Author-errors.txt in the output folder.", long)
        self.assertNotIn("row 24", long)
        # If the author's text is not found in the file that Lean read, Lean's own place stays.
        self.assertIn(one, shown(one, author="something else"))

    def test_word_reduction_precedes_reordering(self):
        source = """abbrev U32 := BitVec 32
layout Unit from image using AAPCS64
certify Unit.f (a : U32 @ x3) (b : U32 @ x2) returns U32 @ x1 frame 0 keeps abi
  models calculate"""
        first = author(source, "Test", 1)[0]
        self.assertIn(source, first)
        self.assertIn("(try unfold Unit.f.branchTaken); (try unfold Unit.f.onTaken); (try unfold Unit.f.onFall);", first)
        # The low halves become the declared words before either tactic sees the goal.
        for word in ("a", "b"):
            self.assertEqual(first.count(f"(try generalize BitVec.setWidth 32 {word} = {word})"), 5)
        for rule in ("lowWord", "oneBit", "signFill"):
            self.assertLess(first.index("CompareValue." + rule), first.index("BitVec.add_comm"))
        self.assertLess(first.index("bv_omega"), first.index("BitVec.add_comm"))
        self.assertNotIn("maxHeartbeats", first)
        self.assertNotIn("CompareValue.", author(source + " by rfl", "Test", 2)[0])
        wide = author(source.replace("U32", "U").replace("BitVec 32", "BitVec 64")
                      .replace("returns U @", "returns"), "Test", 1)[0]
        self.assertNotIn("generalize", wide)

    def test_word_reduction_in_block_proofs(self):
        source = """abbrev U32 := BitVec 32
layout Unit from image using AAPCS64
certify Unit.f (a : U32 @ x3) (b : U32 @ x2) returns U32 @ x1 frame 0 keeps abi
  models calculate"""
        first = author(source, "Test", 1, {"f": 1})[0]
        self.assertIn(source, first)
        # A chain of updates is matched first, then the cases, then the goal is shown.
        _, chain, cases, *shown = first.split(" | (unfold Unit.f.scalarValue;")
        self.assertTrue(chain.startswith(" simp (config := {zeta := false}) only [calculate, "))
        self.assertIn("extract_lets", chain)
        self.assertEqual(len(shown), 4)
        self.assertIn("Scalar.mask_low", shown[0])
        # Two values that differ in one bit are tried late, then the full rfl, then the goal is shown.
        self.assertEqual([matrix.ONE_BIT in s for s in (chain, cases, *shown)], [False, False, False, True, False, False])
        self.assertEqual([FULL in s for s in (chain, cases, *shown)], [False, False, False, False, True, False])
        self.assertNotIn("Scalar.mask_low", shown[3])
        self.assertTrue(shown[3].rstrip().endswith("skip)"))
        # The low halves become the declared words before any tactic compares the values.
        for word in ("a", "b"):
            self.assertEqual(first.count(f"(try generalize BitVec.setWidth 32 {word} = {word})"), 6)
        for rule in ("CompareValue.lowWord", "CompareValue.oneBit", "CompareValue.signFill",
                     "BranchValue.listBits", "BranchValue.maskValue", "bv_omega"):
            self.assertIn(rule, cases)
        self.assertNotIn("BitVec.add_comm", cases)
        self.assertEqual(first.count("set_option maxHeartbeats 2000000\n"), 1)
        self.assertNotIn("maxHeartbeats", author(source, "Test", 1, {})[0])
        self.assertNotIn("CompareValue.", author(source + " by rfl", "Test", 2)[0])
        wide = author(source.replace("U32", "U").replace("BitVec 32", "BitVec 64")
                      .replace("returns U @", "returns"), "Test", 1, {"f": 1})[0]
        self.assertNotIn("generalize", wide)

    def test_many_cases(self):
        """A long chain is matched step by step. If that fails the author sees the chain."""
        source = ("layout Unit from image using AAPCS64\n"
                  "certify Unit.f (x : U @ x0) returns x0 frame 0 keeps abi\n  models steps\n")
        self.assertIn("(repeat' split)", author(source, "Test", 1, {"f": matrix.SPLIT})[0])
        text = author(source, "Test", 1, {"f": matrix.SPLIT + 1})[0]
        self.assertNotIn("split", text)
        self.assertEqual(text.count("zeta := false"), 2)
        self.assertNotIn("zeta := false", text.replace("{zeta := false}", ""))

    def test_undecided_comparison_shows_the_program(self):
        """The message shows the value of the function that failed, or none."""
        def value(k):
            return f"def scalarValue (x : BitVec 64) : BitVec 64 :=\n  x + {k}#64"
        source = ("/- the comment\ncertify Demo.other -/\n"
                  "certify Demo.f (x : U @ x0) returns x0\n  models one by simp\n"
                  "certify Demo.g (x : U @ x0) returns x0\n  models two\n    by simp\n")
        image = "".join(f"namespace Test.Demo.{f}\nopen A\n\nabbrev steps := 2\n\n{value(k)}\n\n"
                        f"theorem prove : True := trivial\n\nend Test.Demo.{f}\n\n" for k, f in ((1, "f"), (2, "g")))

        def message(place, text=source):
            with TemporaryDirectory() as tmp:
                out = Path(tmp)
                (out / "Author.lean").write_text(text)
                (out / "Gen.Image.lean").write_text(image)
                log = place + "(deterministic) timeout at `whnf`, maximum number of heartbeats (200000) has been reached"
                report = {"commands": {}, "abi": "scalar", "status": "command_failed", "stage": "Author", "attempt": 1}
                with self.assertRaises(RuntimeError):
                    record_command(out, "Author", [sys.executable, "-c", f"import sys; print({log!r}); sys.exit(1)"],
                                   report)
                return summary(report)
        for place, name, k in (("Author.lean:4:16: error: ", "f", 1), ("error: Test/Author.lean:7:7: ", "g", 2)):
            text = message(place)
            self.assertIn("did not finish", text)
            self.assertIn("This decides nothing: the model can be right or wrong.", text)
            self.assertTrue(text.endswith(f"Demo.{name}:\n{value(k)}"), text)
        for text in (message("Author.lean:8:0: error: ", source + "theorem late : True := by simp\n"),
                     message("Author.lean:1:0: error: "), message("Author.lean:4:0: error: ", source.replace("Demo.f", "Demo.h"))):
            self.assertIn("did not finish", text)
            self.assertIn("This decides nothing: the model can be right or wrong.", text)
            self.assertNotIn("scalarValue", text)

    def test_a_full_rfl_only_comes_last(self):
        """D4465: for (a + 65535) / 65536 rfl reaches the recursion depth, `first` does not catch that, and nothing after it runs."""
        text = ("layout Demo from image using AAPCS64\ndef up (a : BitVec 64) : BitVec 64 := (a + 65535) / 65536\n"
                "certify Demo.g (a : BitVec 64 @ x0) returns x0 frame 0 keeps abi models up")
        for cases in (None, {"g": 1}, {"g": 4}):
            proof = author(text, "Test", 1, cases)[0].split("models up", 1)[1]
            early, late = proof.split(FULL)
            self.assertNotIn("| rfl", early)
            # The goal after broad simp gets its turn first: a deep rfl in FULL would end that attempt, too.
            self.assertIn("<;> first | with_reducible rfl | grind only | decide)", early)
            self.assertEqual(late.count("| rfl"), 1)
            self.assertIn("| rfl | skip)", late)
            self.assertNotIn("| rfl", author(text, "Test", 1, cases, short=True)[0])

    def test_a_constant_of_two_moves_is_one_number(self):
        """MOVZ and MOVK leave `updateSubrange 16960 31 16 15`; a right model with 1000000 stayed open."""
        text = ("layout Demo from image using AAPCS64\ndef cap (a : BitVec 64) : BitVec 64 := if a > 1000000 then 1000000 else a\n"
                "certify Demo.g (a : BitVec 64 @ x0) returns x0 frame 0 keeps abi models cap")
        for cases in (None, {"g": 1}, {"g": 4}):
            for short in (False, True):
                proof = author(text, "Test", 1, cases, short=short)[0].split("models cap", 1)[1]
                self.assertIn("Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange'", proof)

    def test_unsigned_comparisons_in_a_model(self):
        def proof(test):
            text = (f"layout Demo from image using AAPCS64\ndef gap (a b : BitVec 64) : BitVec 64 := if {test} then 0 else b - a\n"
                    "certify Demo.g (a : BitVec 64 @ x0) (b : BitVec 64 @ x1) returns x0 frame 0 keeps abi models gap")
            return author(text, "Test", 1)[0].split("models gap", 1)[1]
        rules = ", BitVec.ult_eq_decide, BitVec.ule_eq_decide"
        for test in ("b.ule a", "BitVec.ult b a", "!a.ult b"):
            self.assertIn(rules, proof(test))
            self.assertEqual(proof(test).replace(rules, ""), proof("b ≤ a"))
        self.assertNotIn(rules, proof("b.sle a"))

    def test_a_model_named_like_its_argument(self):
        def proof(model, first, helper="twice"):
            text = (f"layout Demo from image using AAPCS64\ndef {helper} (x : BitVec 64) : BitVec 64 := x + x\n"
                    f"def {model} (m d : BitVec 64) : BitVec 64 := {helper} m - d\n"
                    f"certify Demo.g ({first} : BitVec 64 @ x0) (d : BitVec 64 @ x1) returns x0 frame 0 keeps abi models {model}")
            views = [author(text, "Test", 1, cases, short=short, divided=divided)[0].split(f"models {model}", 1)[1]
                     for cases, divided in ((None, {}), ({"g": 4}, {}), ({"g": 4}, {"g": "done"})) for short in (False, True)]
            return "\n".join(views)
        plain = proof("total", "m")
        self.assertNotIn("_root_", plain)
        # Only the definition gets its full name. Everything else is as with a name of its own.
        self.assertEqual(proof("m", "m").replace("_root_.m", "total"), plain)
        self.assertEqual(proof("total", "m", helper="d").count("_root_.d"), plain.count("twice"))
        self.assertNotIn("_root_", proof("m", "a"))

    def test_pass_two_file(self):
        source = """abbrev U32 := BitVec 32
layout Unit from image using AAPCS64
def calculate (a : U32) : U32 := a
certify Unit.f (a : U32 @ x0) returns U32 @ x0 frame 0 keeps abi
  models calculate -- the model
"""
        for cases in ({}, {"f": 1}, {"f": matrix.SPLIT + 1}):
            text = matrix.pass_two(source, "Test", cases, "⊢ a = b\n    c")
            head, rest = text.split("models calculate")
            self.assertEqual(head, source.split("models calculate")[0])
            self.assertTrue(rest.startswith(" by -- the model\n  -- These steps"))
            steps, gap = rest.split("\n  -- Prove what is shown below.")
            self.assertIn("\n  all_goals (", steps)
            self.assertNotIn("first |", steps)
            # What is known about the full register stays available, so a true goal stays true.
            self.assertIn("generalize low_a : BitVec.setWidth 32 a = a", steps)
            self.assertTrue(gap.endswith("\n  --   ⊢ a = b\n  --       c\n"))
            self.assertTrue(all(line.startswith("  --") for line in gap.splitlines()[1:]))
            self.assertNotIn("certify", gap)
            self.assertIn(text, author(text, "Test", 2)[0])
        report = {"status": "command_failed", "stage": "Author", "attempt": 1, "value_goals": "⊢ a = b"}
        self.assertNotIn("Author-pass2.lean", matrix.summary(report))
        self.assertIn("\nAuthor-pass2.lean in the output folder is your file", matrix.summary(report | {"pass2": "Author-pass2.lean"}))

    def test_open_goal_links_a_register_to_its_low_part(self):
        source = """abbrev U16 := BitVec 16
abbrev U32 := BitVec 32
layout Demo from image using AAPCS64
def topBits (x : U16) : U32 := (x.extractLsb' 5 6).setWidth 32
certify Demo.top_bits (x : U16 @ x0) returns U32 @ x0 frame 0 keeps abi models topBits
"""
        goal = ("⊢ (BitVec.setWidth 32 x✝).rotateRight 5 &&& 63#32 =\n    BitVec.setWidth 32 (BitVec.extractLsb' 5 6 x)")
        link = "low_x : BitVec.setWidth 16 x✝ = x\n"
        def report(context, goal=goal, line=5, source=source, attempt=1, abi="scalar", symbols=("top_bits",)):
            log = f"error: Test/Author.lean:{line}:0: unsolved goals\n{context}{goal}\nerror: build failed"
            with TemporaryDirectory() as tmp:
                out = Path(tmp)
                (out / "input.lean").write_text(source)
                (out / "Author.lean").write_text(source)
                r = dict(status="command_failed", stage="Author", attempt=attempt, abi=abi, commands={},
                         symbols=list(symbols), layout="Demo")
                with self.assertRaises(RuntimeError):
                    record_command(out, "Author", [sys.executable, "-c",
                                                   f"import sys; sys.stdout.reconfigure(encoding='utf-8'); print({log!r}); sys.exit(1)"], r)
                return r, matrix.full_goals(out, matrix._narrow(source))
        both = "x✝ : BitVec 64\nx : BitVec 16\n"
        r, whole = report(both)
        self.assertEqual(r["value_goals"], link + goal)
        self.assertEqual(whole, link + goal)
        text = matrix.summary(r)
        self.assertIn("can be false for an input that fits the lines above it.", text)
        self.assertIn("\n" + link + goal, text)
        # Two registers in one line, and only the one that the goal names.
        two = source.replace("(x : U16 @ x0)", "(x : U16 @ x0) (y : U16 @ x1)")
        r, _ = report("x✝ y✝ : BitVec 64\nx y : BitVec 16\n", source=two)
        self.assertEqual(r["value_goals"], link + goal)
        # Different widths, also beside a wide argument, and one that the goal does not name.
        mixed = source.replace("(x : U16 @ x0)", "(x : U16 @ x0) (y : U8 @ x1) (z : BitVec 64 @ x2) (w : U8 @ x3)").replace(
            "abbrev U32", "abbrev U8 := BitVec 8\nabbrev U32")
        r, _ = report("x✝ y✝ z w✝ : BitVec 64\nx : BitVec 16\ny w : BitVec 8\n", source=mixed, line=6, goal="⊢ y✝ + z = x✝ + f x y")
        self.assertEqual(r["value_goals"], link + "low_y : BitVec.setWidth 8 y✝ = y\n⊢ y✝ + z = x✝ + f x y")
        # Nothing is lost, an own lemma, pass 2.
        for changed in (dict(goal="⊢ x = 0#16"), dict(line=4), dict(attempt=2)):
            with self.subTest(changed):
                r, _ = report(**{"context": both, **changed})
                # Pass 2 shows the lines of Lean itself.
                self.assertTrue(r["value_goals"].startswith(both if "attempt" in changed else "⊢"), r["value_goals"])
                self.assertNotIn("low_x", r["value_goals"])
        # It is not certain which variable belongs to which. Then no equation.
        for context in ("", "x✝ : BitVec 32\nx : BitVec 16\n", "x✝ : BitVec 64\nx : BitVec 8\n", "x✝ : BitVec 64\n",
                        "x✝¹ : BitVec 64\nx✝ x : BitVec 16\n", "x✝¹ x✝ : BitVec 64\nx : BitVec 16\n"):
            with self.subTest(context):
                r, _ = report(context)
                self.assertEqual(r["value_goals"], "The tool can't show here how x✝ and x belong together. So the goal below can "
                                 "be false although your model is right. Test your model with a few inputs, and look at the goal "
                                 "in Author.log.\n" + goal)
                # This line is no fact, so the message must not speak of inputs that fit it. A real link is one.
                self.assertFalse(matrix.has_facts(r["value_goals"]))
                self.assertIn("can be false for some input.", matrix.summary(r))
                self.assertNotIn("lines above it", matrix.summary(r))
                self.assertTrue(matrix.has_facts(r["value_goals"] + "\n" + link + goal))
        self.assertIn("The tool can't show here how x✝ and x belong together.", report(both, goal="⊢ x✝¹ = x✝")[0]["value_goals"])
        # Several functions, one over an array. Each goal gets only its own link.
        both_text = source.replace("certify", """abbrev U := BitVec 64
def total (xs : List U) : U := xs.foldl (· + ·) 0
certify Demo.total (xs : roArray U @ x0 length x1) returns x0 frame 0 keeps abi
  loop xs.prefix p => total p
  models total
certify""")
        line = both_text[:both_text.index("certify Demo.top_bits")].count("\n") + 1
        r, _ = report(both, source=both_text, line=line, abi="array", symbols=("total", "top_bits"))
        self.assertEqual(r["value_goals"], "In certify Demo.top_bits:\n" + link + goal)
        with TemporaryDirectory() as tmp:
            (Path(tmp) / "Author.lean").write_text(both_text)
            (Path(tmp) / "Author.log").write_text(f"error: Test/Author.lean:{line}:0: unsolved goals\n{both}{goal}\n")
            self.assertEqual(matrix.goals_by_function(Path(tmp), matrix._narrow(both_text)), {"top_bits": link + goal})
        # A struct function with a number argument.
        struct = """layout Demo from image using AAPCS64
  struct One size 4 [v : U32 @ 0]
def f (s : One) (x : BitVec 32) : BitVec 32 := s.v + x
certify Demo.f (s : roStruct One @ x0) (x : U32 @ x1) returns U32 @ x0 frame 0 keeps abi models f
"""
        self.assertEqual(matrix._narrow(struct), [("x", 32)])

    def test_open_goal_says_what_can_be_wrong(self):
        report = dict(status="command_failed", stage="Author", attempt=1, abi="scalar", value_goals="⊢ a = b", pass2="Author-pass2.lean")
        end = ("the tool could not show it: supply a proof in pass 2. Lean has simplified the goal, so a side of it need not be "
               "the whole result of the program or of the model.\n")
        text = matrix.summary(report)
        self.assertTrue(text.startswith(
            matrix.NOT_PASSED + "Value goal for pass 2. Look first whether each goal can be false for some input. If it can, most likely the model, "
            f"the certify line or the program is wrong. If it is true for every input, {end}⊢ a = b\n"), text)
        self.assertIn("It starts where pass 1 stopped. If a goal can be false, find the cause, correct it and run pass 1 again. "
                      "Otherwise write the proof in that file, directly after the steps that lead to the goal, and run it with --pass 2 "
                      "and a new output folder.", text)
        self.assertNotIn("With several certify lines", text)
        self.assertNotIn("for such an input", text)
        many = report | dict(abi="array", symbols=["f", "g"])
        self.assertIn("a new output folder. With several certify lines, each needs a proof: the file has a place for each and shows "
                      "there what is open.", matrix.summary(many))
        # The later rule must not send somebody to repair a correct program (fresh reader, 17:06Z). The facts stand above the goal.
        facts = matrix.summary(many | dict(value_goals="In certify Demo.f:\nh : a < b\n⊢ a = b"))
        self.assertIn("If a goal can be false for such an input, find the cause, correct it and run pass 1 again.", facts)
        self.assertNotIn("But first look at the facts", facts)
        self.assertNotIn("these facts", facts)
        self.assertNotIn("for such an input", matrix.summary(many | dict(value_goals="In certify Demo.f:\n⊢ a = b")))
        self.assertEqual(text.count("Look first"), 1)
        # The message of a value loop shows the hypotheses above the goal, and they limit the inputs.
        text = matrix.summary(report | dict(abi="values", value_goals="case finish\nh : a < b\n⊢ a = b"))
        self.assertIn("can be false for an input that fits the lines above it. If it can, most likely the model, the loop line, the "
                      f"certify line or the program is wrong. If it is true for every such input, {end}case finish\n", text)
        self.assertIn("the model, the loop line, the certify line or the program is wrong. If it is true for every input, ",
                      matrix.summary(report | dict(abi="array", pass2=None)))
        self.assertIn("the model, the certify line, the `struct` line or the program is wrong. If it is true for every input, ",
                      matrix.summary(report | dict(abi="struct")))
        self.assertNotIn("Look first", matrix.summary(report | dict(attempt=2, pass2=None)))

    # Logs of complete runs with right models (D4247). Without the lines above it, each goal is false for some input.
    SEARCH = """error: CertiFFI/Programs/Matrix0db6a6afd04f9ecdeb89/Author.lean:9:0: unsolved goals
a b : List (BitVec 32)
same : a.length = b.length
⊢ Card.Entry.CallSafety.Exit.first2 (fun x y => x != y) (fun x y => 0#32) (1#32) a b = sameWords a b
"""
    ZERO = """error: CertiFFI/Programs/Matrixe7d37d691f79593fd49c/Author.lean:8:0: unsolved goals
case refine_2
p✝ : List (BitVec 64)
a✝¹ : BitVec 64
a✝ : ∀ (b : BitVec 64), b ∈ p✝ → (b.toNat == 0) = false
⊢ if a✝¹.toNat = 0 then
    ∀ (tail : List (BitVec 64)),
      List.foldl (fun t x => t + x) (0#64) (List.takeWhile (fun x => x != 0#64) p✝) =
        List.foldl (fun t x => t + x) (0#64) (List.takeWhile (fun x => x != 0#64) (p✝ +++ a✝¹ :: tail))
  else
    a✝¹ + List.foldl (fun t x => t + x) (0#64) (List.takeWhile (fun x => x != 0#64) p✝) =
      List.foldl (fun t x => t + x) (0#64) (List.takeWhile (fun x => x != 0#64) (p✝ +++ [a✝¹]))
"""
    RECORD = """error: CertiFFI/Programs/Matrixa44985257c821c246ef6/Author.lean:8:0: unsolved goals
case e_f
xs✝ : List Demo.all_flags.Record
key✝ : BitVec 32
acc : BitVec 64
d : Demo.all_flags.Record
⊢ (if (d.fst == key✝) = true then acc ||| BitVec.setWidth 64 d.snd else acc) =
    if (d.fst == key✝) = true then (acc ||| BitVec.setWidth 64 d.snd) &&& 4294967295 else acc
"""

    def _failed(self, log, abi, attempt=1, symbols=("f",), author="", seed=0):
        """The report and the message after Lean refused the author's file with this log."""
        with TemporaryDirectory() as tmp:
            out = Path(tmp)
            (out / "Author.lean").write_text(author)
            (out / "input.lean").write_text(author)
            (out / "Gen.Image.lean").write_text(f"def model (xs : List Record) (key : BitVec 32) := xs.foldl (update key) {seed}\n")
            report = dict(status="command_failed", stage="Author", attempt=attempt, abi=abi, symbols=list(symbols), layout="Demo",
                          commands={})
            with self.assertRaises(RuntimeError):
                record_command(out, "Author", [sys.executable, "-c", f"import sys; sys.stdout.buffer.write({log.encode()!r}); sys.exit(1)"], report)
            return report, matrix.summary(report)

    def test_goals_with_lists_keep_the_facts_above(self):
        for log, abi in ((self.SEARCH, "search"), (self.ZERO, "array")):
            with self.subTest(abi):
                report, text = self._failed(log, abi)
                self.assertEqual(report["value_goals"], log.split("\n", 1)[1].rstrip())
                self.assertIn(report["value_goals"], text)
                self.assertIn("can be false for an input that fits the lines above it. If it can, most likely the model, ", text)
                self.assertIn("If it is true for every such input, ", text)
                self.assertNotIn("some input", text)
        # Text of a message above the variables is no fact. Every goal keeps its own lines.
        noise = "error: M/Author.lean:9:0: The tactic failed\n  because of this\nand that\n  indented\n"
        two = "x : Nat\nh : x <\n    3\n⊢ x = 1\n\ncase b\n⊢ 1 = 2\n    + 0\n"
        self.assertEqual(matrix.goals_with_facts(noise + two), "x : Nat\nh : x <\n    3\n⊢ x = 1\ncase b\n⊢ 1 = 2\n    + 0")
        self.assertFalse(matrix.has_facts("case b\n⊢ ∀ x : Nat, x = 1"))

    def test_goals_of_scalars_and_structs_stay_short_in_pass_one(self):
        log = "error: M/Author.lean:9:0: unsolved goals\nx : BitVec 64\nh : x < 3\n⊢ x = 1\n"
        for abi in ("scalar", "struct", "array", "table", "map", "fixed", "overlap", "search"):
            for attempt in (1, 2):
                with self.subTest(abi, attempt=attempt):
                    report, _ = self._failed(log, abi, attempt)
                    short = attempt == 1 and abi in ("scalar", "struct")
                    self.assertEqual(report["value_goals"], "⊢ x = 1" if short else "x : BitVec 64\nh : x < 3\n⊢ x = 1")

    def test_goal_of_a_record_is_about_every_total(self):
        note = ("is wrong. The goal is about one step from any total `acc`, also from one that your loop never reaches. So first try "
                "the start value of the loop, for example acc = 0. If the goal is false there, most likely the model is wrong. If "
                "you find it false only for totals that the loop cannot reach, the model can still be right. Then prove the whole "
                "loop in pass 2, by induction. If it is true for every input, ")
        report, text = self._failed(self.RECORD, "record")
        self.assertTrue(report["value_goals"].startswith("⊢ (if"))
        self.assertIn(note, text)
        self.assertIn("the start value of the loop, for example acc = 7. If", self._failed(self.RECORD, "record", seed=7)[1])
        self.assertIn("the start value of the loop. If", self._failed(self.RECORD, "record", seed="?")[1])
        self.assertIn("If a goal can be false for a total that the loop reaches, find the cause, ",
                      matrix.summary(report | dict(pass2="Author-pass2.lean")))
        for log, abi in ((self.RECORD.replace("acc", "x"), "record"), (self.RECORD, "array")):
            self.assertNotIn("from any total", self._failed(log, abi)[1])

    def test_a_cut_goal_says_so(self):
        note = "The goals above are cut in the middle: one can end too early or be missing. Author.log in the output folder has all of it."
        long = self.SEARCH.replace(" = sameWords", " +\n    0" * 3000 + " = sameWords")
        self.assertIn(note, self._failed(long, "search")[1])
        self.assertNotIn("cut in the middle", self._failed(self.SEARCH, "search")[1])

    def test_goals_of_several_functions_have_names(self):
        author = """abbrev U := BitVec 64
layout Demo from image using AAPCS64
def total (xs : List U) : U := xs.foldl (· + ·) 0
def same (x : U) : U := x
certify Demo.total (xs : roArray U @ x0 length x1) returns x0 frame 0 keeps abi
  loop xs.prefix p => total p
  models total
certify Demo.same (x : U @ x0) returns x0 frame 0 keeps abi models same
"""
        log = "".join(f"error: M/Author.lean:{n}:0: unsolved goals\nx : U\nh : x < 3\n⊢ x = {n}\n" for n in (5, 8))
        report, text = self._failed(log, "array", symbols=("total", "same"), author=author)
        self.assertEqual(report["value_goals"], "In certify Demo.total:\nx : U\nh : x < 3\n⊢ x = 5\nIn certify Demo.same:\n⊢ x = 8")
        self.assertIn("can be false for an input that fits the lines above it.", text)
        # The file for pass 2 shows the same lines above the goal of the array function.
        with TemporaryDirectory() as tmp:
            out = Path(tmp)
            (out / "Author.lean").write_text(author)
            (out / "Author.log").write_text(log)
            goals = matrix.goals_by_function(out, matrix._narrow(author), matrix._over_arrays(author))
        self.assertEqual(goals, {"total": "x : U\nh : x < 3\n⊢ x = 5", "same": "⊢ x = 8"})
        self.assertIn("  --   x : U\n  --   h : x < 3\n  --   ⊢ x = 5\n", matrix.pass_two_many(author, "Test", {}, goals))

    def test_pass_two_file_only_for_the_comparison(self):
        """The file blames the program or the model, so an open lemma or a number that does not fit gives none."""
        text = ("layout Demo from image using AAPCS64\ndef twice (x : BitVec 64) := x + x\n"
                "theorem small (x : BitVec 64) :\n    twice x = x := by\n  simp [twice]\n"
                "certify Demo.bump (x : BitVec 64 @ x0) returns x0 frame 0 keeps abi\n  models twice\n")

        def run(*places, number=None, goal="⊢ goal = "):
            def command(out, key, command, report):
                if key == "syntax":
                    return '{"certify": []}'
                if key == "pass2":
                    copy = (out / "pass2.lean").read_bytes()
                    start = copy.index(b"models twice by") + len(b"models twice ")
                    return json.dumps({"proofs": [[start, copy.index(b"\n  -- Prove what")]]})
                if key != "Author":
                    return ""
                lines = (out / "Author.lean").read_text().splitlines()
                at = [next(i for i, line in enumerate(lines, 1) if line.startswith(place)) for place in places]
                # An old note of the library stands beside the errors.
                log = "info: Old/Author.lean:1:0: note\n" + "".join(
                    f"error: Test/Author.lean:{n}:2: unsolved goals\n{goal}{n}\n" for n in at)
                (out / "Author.log").write_text(log)
                report["value_goals"] = matrix.value_goals(matrix.author_errors(log))
                raise RuntimeError("Author exited 1")

            with TemporaryDirectory() as tmp:
                out = Path(tmp)
                elf, source = out / "bump.elf", out / "Input.lean"
                elf.write_bytes(b"")
                source.write_text(text)
                report = {"sources": {}, "commands": {}}
                with (patch.object(certification, "generate", return_value={"Image": "", "Witnesses": ""}),
                      patch.object(certification, "cases", return_value={}),
                      patch.object(certification, "divided", return_value={}),
                      patch.object(matrix, "record_command", side_effect=command),
                      patch.object(matrix, "local_mirrors", return_value=["lake"]), patch.object(matrix, "check_reading"), patch.object(matrix.user_text, "files", return_value="same"),
                      patch.object(matrix, "misfit", side_effect=number)):
                    run_case(elf, source, 1, out, "Test", out / "tmp", report)
                file = out / "Author-pass2.lean"
                self.assertEqual(file.is_file(), "pass2" in report)
                self.assertNotEqual(report["status"], "pass")
                return file.read_text() if file.is_file() else None

        self.assertIn("  --   ⊢ goal = ", run("certify"))
        # A long goal is shown to its end.
        self.assertRegex(run("certify", goal="⊢ a +\n" + "    b +\n" * 4000 + "    last"), r"  --       last\d+\n$")
        self.assertIsNone(run("  simp [twice]"))
        self.assertIsNone(run("theorem small"))
        self.assertIsNone(run("theorem small", "certify"))
        self.assertIsNone(run("certify", number=ValueError("author file line 2: 300 does not fit")))

    def test_helper_definitions(self):
        source = """abbrev U := BitVec 64
layout Unit from image using AAPCS64
def clamp (x : U) : U := if x > 9 then 9 else x
theorem small (x : U) : clamp x ≤ 9 := by unfold clamp; grind
def scaled (x : U) : U := clamp x * 3
certify Unit.f (x : U @ x0) returns x0 frame 0 keeps abi
  models scaled"""
        self.assertIn("only [scaled, clamp, ", author(source, "Test", 1, {"f": 1})[0])
        recursive = source.replace("def scaled", "def power (x : U) : Nat → U\n  | 0 => 1\n  | n + 1 => power x n * x\ndef scaled")
        self.assertIn("only [scaled, clamp, gt_iff_lt", author(recursive, "Test", 1, {"f": 1})[0])
        mutual = source.replace("def scaled", "mutual\ndef even (n : Nat) : Bool := if n = 0 then true else odd (n-1)\n"
                                "def odd (n : Nat) : Bool := if n = 0 then false else even (n-1)\nend\ndef scaled")
        self.assertIn("only [scaled, clamp, gt_iff_lt", author(mutual, "Test", 1, {"f": 1})[0])
        self.assertNotIn("small,", author(source, "Test", 1, {"f": 1})[0].split("models scaled")[1])
        self.assertIn("(try unfold U); (try extract_lets)", author(source, "Test", 1, {"f": 1})[0])
        hidden = source.replace("def clamp", "namespace A\ndef clamp").replace("theorem", "end A\ntheorem")
        self.assertIn("only [scaled, gt_iff_lt", author(hidden, "Test", 1, {"f": 1})[0])

    def test_author(self):
        for array in (True, False):
            text = "layout Demo from image using AAPCS64\n"
            arg = "xs : roArray U @ x0 length x1" if array else "x : U @ x0"
            text += f"certify Demo.a ({arg}) returns x0 frame 0 keeps abi\n"
            if array:
                text += "  loop xs.prefix p => total p\n"
            text += "  models total\n"
            source, layout, name, arr = author(text, "Test", 1)
            self.assertEqual((layout, name, arr), ("Demo", ("a",), array))
            self.assertIn(text, source)
            self.assertEqual("scalarValue" in source, not array)
            self.assertEqual("by all_goals first | rfl | " in source, array)
            self.assertEqual("by all_goals first | (unfold Demo.a.scalarValue" in source, not array)
            self.assertIn("(repeat' split)", source)
            for lemma in ("mask_low", "low_sub", "low_or", "low_const"):
                self.assertEqual("CertiFFI.Card.Entry.CallSafety.Scalar." + lemma in source,
                                 not array)
            self.assertEqual("CertiFFI.Card.Walk.WordResult.low_widen" in source, not array)
            for term in ("Scalar.mask_low", "Scalar.shiftFactor", "BitVec.or_comm", "<;> first | with_reducible rfl | grind only | rfl | skip)"):
                self.assertEqual(term in source, not array)
                self.assertNotIn(term, author(text+"  by rfl", "Test", 2)[0])
            with self.assertRaises(ValueError):
                author(text+"  by rfl", "Test", 1)
            with self.assertRaises(ValueError):
                author(text, "Test", 2)
            self.assertTrue(author(text+"  by rfl", "Test", 2)[0].endswith("by rfl"))

    def test_generation_gap_precedes_proof(self):
        path = Segment("skip", (0, 3, 4), ((0, 3),))
        gap = Gap(0, "cbz", "array fold", "unproved empty result", paths=(path,))
        with TemporaryDirectory() as tmp:
            out = Path(tmp)
            source = out / "Input.lean"
            source.write_text("layout Demo from image using AAPCS64\n"
                              "certify Demo.a (xs : roArray U @ x0 length x1) returns x0 frame 0 keeps abi\n"
                              "  loop xs.prefix p => total p\n  models total by rfl\n")
            report = {"sources": {}, "commands": {}}
            with patch.object(certification, "generate", side_effect=gap):
                run_case(out / "sample.elf", source, 2, out, "Test", out / "tmp", report)
        self.assertEqual(report["status"], "gap")
        self.assertEqual(report["stage"], "generate")
        self.assertEqual(report["commands"], {})
        self.assertIn("before checking the value proof", report["reason"])
        self.assertIn("skip path [0 → 3 → 4]", report["reason"])
        self.assertEqual(report["gap"]["paths"], [{"kind": "skip", "words": [0, 3, 4]}])

    def test_every_function_must_be_compared(self):
        """accept.lean allows a request that says "not compared". A real run must never pass with one, nor with a
        function whose claim was not compared with the library."""
        text = ("layout Demo from image using AAPCS64\n"
                "certify Demo.bump (x : U @ x0) returns x0 frame 0 keeps abi\n  models plusOne\n")
        reading = {"models": ["plusOne"], "certify": ["certify Demo.bump (x : U @ x0) returns x0 frame 0 keeps abi"],
                   "proofs": [], "theorems": []}

        def checker(out, key, command, result):
            if key == "syntax":
                return json.dumps(reading)
            if key == "model":
                return json.dumps({**reading, "shown": [], "parameters": [["x"]], "unsure": [], "calls": [], "rebound": []})
            if key != "acceptance":
                return ""
            asked = json.loads(command[-1])
            return json.dumps({"code": [r["symbol"] for r in asked if r["code"] != "not compared"],
                               "claims": claims, "unclaimed": left,
                               "limits": [{"symbol": "bump", "constant": 2, "each": 0}], "interrupted": [{"symbol": "bump"}],
                               "certificates": [{"theorem": "Demo.bump.certified", "model": "plusOne"}],
                               "theorems": ["Demo.bump.certified"]})

        done = ["bump: Scalar, keeps x9 to x30"]
        for code, claims, left, status, reason in (
                ([0x9000, [1, 2]], done, [], "pass", None),
                ("not compared", done, [], "invalid", "not every function was compared"),
                ([0x7FFC, [1, 2]], done, [], "invalid", "`bump` lies at address 0x7ffc in the program file"),
                ([0x9000, [1, 2]], [], [], "invalid", "the tool did not compare every generated claim"),
                ([0x9000, [1, 2]], done, done, "invalid", "the tool did not compare every generated claim"),
                ([0x9000, [1, 2]], [], ["bump: this shape has no claim in the library"], "invalid",
                 "was not compared with the library, and did not expect that")):
            with self.subTest(code=code, claims=claims, left=left), TemporaryDirectory() as tmp:
                out = Path(tmp)
                elf, source = out / "bump.elf", out / "Input.lean"
                elf.write_bytes(b"")
                source.write_text(text)
                (out / "before.json").write_text('{"elf": "same"}')
                (out / "Author.log").write_text("")
                report = {"sources": {}, "commands": {}}
                with (patch.object(certification, "generate", return_value={"Image": "", "Witnesses": ""}),
                      patch.object(certification, "cases", return_value={}),
                      patch.object(matrix, "record_command", side_effect=checker),
                      patch.object(matrix, "local_mirrors", return_value=["lake"]),
                      patch.object(matrix, "check_reading"), patch.object(matrix.user_text, "files", return_value="same"), patch.object(matrix, "witnessed", return_value=[]),
                      patch.object(matrix.linked, "load_image", return_value={"bump": SimpleNamespace(rows=(), calls=())}),
                      patch.object(matrix.elfwords, "read", return_value=("same", {"bump": code}))):
                    run_case(elf, source, 1, out, "Test", out / "tmp", report)
                self.assertEqual((report["stage"], report["status"]), ("complete" if status == "pass" else "acceptance", status),
                                 report.get("reason"))
                if reason:
                    self.assertIn(reason, report["reason"])

    def test_the_acceptance_is_compiled_before_code_of_the_author_runs(self):
        """Only the first question runs from the text. The compiled form is checked before the first build that runs the author's
        code, all later questions use it, and each run ends it, also a run that stops early."""
        text = ("layout Demo from image using AAPCS64\n"
                "certify Demo.bump (x : U @ x0) returns x0 frame 0 keeps abi\n  models plusOne\n")
        reading = {"models": ["plusOne"], "certify": ["certify Demo.bump (x : U @ x0) returns x0 frame 0 keeps abi"],
                   "proofs": [], "theorems": []}
        answers = {"syntax": reading, "model": {**reading, "shown": [], "parameters": [["x"]], "unsure": [], "calls": [], "rebound": []}}

        def run(stop):
            commands, Told.steps[:] = {}, []

            def command(out, key, args, report):
                commands[key] = args
                Told.steps.append("run " + key)
                if key == stop == "Author":  # An open goal, so that the tool writes a file for pass 2.
                    log = "error: Author.lean:9:4: unsolved goals\nx : BitVec 64\n⊢ x + 1 = x + 2\n"
                    (out / "Author.log").write_text(log)
                    report["value_goals"] = matrix.value_goals(matrix.author_errors(log))
                if key == stop:
                    raise RuntimeError(f"{key} exited 1")
                return json.dumps(answers[key]) if key in answers else ""
            with TemporaryDirectory() as tmp:
                out = Path(tmp)
                elf, source = out / "bump.elf", out / "Input.lean"
                elf.write_bytes(b"")
                source.write_text(text)
                (out / "before.json").write_text('{"elf": "same"}')
                for log in ("Author", "syntax", "model", "acceptance"):
                    (out / f"{log}.log").write_text("")
                report = {"sources": {}, "commands": {}}
                with (patch.object(certification, "generate", return_value={"Image": "", "Witnesses": ""}),
                      patch.object(certification, "cases", return_value={}),
                      patch.object(certification, "divided", return_value={}),
                      patch.object(matrix, "record_command", side_effect=command), patch.object(matrix, "misfit"),
                      patch.object(matrix, "local_mirrors", return_value=["lake"]),
                      patch.object(matrix, "check_reading"), patch.object(matrix.user_text, "files", return_value="same"),
                      patch.object(matrix, "witnessed", return_value=[]),
                      patch.object(matrix.linked, "load_image", return_value={"bump": SimpleNamespace(rows=(), calls=())}),
                      patch.object(matrix.elfwords, "read", return_value=("same", {"bump": [0x9000, [1, 2]]}))):
                    run_case(elf, source, 1, out, "Test", out / "tmp", report)
            self.assertNotEqual(report["status"], "pass")
            return commands, [s for s in Told.steps if not s.startswith("run ") or s[4:] in ("syntax", "Author", "model", "acceptance")], report

        commands, steps, report = run("acceptance")
        self.assertEqual(steps, ["start", "run syntax", "finish", "run Author", "model", "run model", "accept", "run acceptance", "end"])
        self.assertIn(str(matrix.ACCEPT), commands["syntax"])
        self.assertEqual([commands[k][0] for k in ("model", "acceptance")], ["compiled", "compiled"])
        self.assertEqual(report["acceptance_files"], {"Run.lean": "hash"})
        self.assertEqual(run("syntax")[1], ["start", "run syntax", "end"])
        self.assertEqual(run("Author")[1][:4], ["start", "run syntax", "finish", "run Author"])
        self.assertEqual((Told.steps[-1], Told.steps.count("end")), ("end", 1))
        self.assertEqual(run("Certify")[1], [])
        # If the checker itself fails, the message must not blame the author's file.
        for kill, why in ((False, compiled.BROKEN), (False, compiled.CHANGED), (True, "Lean was stopped from outside after 7 seconds")):
            def finish(told, report):
                if kill:
                    report["stopped_after"] = 7
                raise compiled.CheckerError(why)
            with patch.object(Told, "finish", finish):
                commands, steps, report = run(None)
            self.assertEqual((steps, "Author" in commands), (["start", "run syntax", "end"], False))
            self.assertTrue(summary(report).startswith(why if kill else f"Check failed at the tool's own checker. {why}"), summary(report))
            self.assertNotIn("may contain only", summary(report))
        for key, stop in (("model", None), ("accept", None), ("syntax", "Author")):  # The last one reads the file for pass 2.
            asked = []

            def question(told, name, *args):
                asked.append(name)
                if name == key:
                    raise compiled.CheckerError(compiled.CHANGED)
                return ["compiled", name, *args], {}
            with patch.object(Told, "question", question):
                report = run(stop)[2]
            self.assertEqual((asked[-1], summary(report)), (key, f"Check failed at the tool's own checker. {compiled.CHANGED}"))

    def test_an_answer_of_a_checker_that_crashed_does_not_count(self):
        """The checker prints its whole answer and dies at its end. The answer looks right, but the run must not pass."""
        text = ("layout Demo from image using AAPCS64\n"
                "certify Demo.bump (x : U @ x0) returns x0 frame 0 keeps abi\n  models plusOne\n")
        reading = {"models": ["plusOne"], "certify": ["certify Demo.bump (x : U @ x0) returns x0 frame 0 keeps abi"],
                   "proofs": [], "theorems": []}
        answers = {"syntax": reading, "model": {**reading, "shown": [], "parameters": [["x"]], "unsure": [], "calls": [], "rebound": []},
                   "acceptance": {"code": ["bump"], "claims": ["bump: Scalar, keeps x9 to x30"], "unclaimed": [],
                                  "limits": [{"symbol": "bump", "constant": 2, "each": 0}], "interrupted": [{"symbol": "bump"}],
                                  "certificates": [{"theorem": "Demo.bump.certified", "model": "plusOne"}],
                                  "theorems": ["Demo.bump.certified"]}}
        # `lake env` turns a signal of its child into 128 + the number of the signal.
        ends = {"signal": "os.kill(os.getpid(), signal.SIGKILL)", "exit 139": "os._exit(139)"}
        for broken, end in [(None, "")] + [(key, end) for key in answers for end in ends]:
            def command(out, key, args, report):
                if key not in answers:
                    return ""
                last = ends[end] if key == broken else ""
                return record_command(out, key, [sys.executable, "-c", "import os, signal, sys\nprint(sys.argv[1], flush=True)\n" + last,
                                                 json.dumps(answers[key])], report)
            with self.subTest(broken=broken, end=end), TemporaryDirectory() as tmp:
                out = Path(tmp)
                elf, source = out / "bump.elf", out / "Input.lean"
                elf.write_bytes(b"")
                source.write_text(text)
                (out / "before.json").write_text('{"elf": "same"}')
                (out / "Author.log").write_text("")
                report = {"sources": {}, "commands": {}}
                with (patch.object(certification, "generate", return_value={"Image": "", "Witnesses": ""}),
                      patch.object(certification, "cases", return_value={}),
                      patch.object(matrix, "record_command", side_effect=command),
                      patch.object(matrix, "local_mirrors", return_value=["lake"]),
                      patch.object(matrix, "check_reading"), patch.object(matrix.user_text, "files", return_value="same"),
                      patch.object(matrix, "witnessed", return_value=[]),
                      patch.object(matrix.linked, "load_image", return_value={"bump": SimpleNamespace(rows=(), calls=())}),
                      patch.object(matrix.elfwords, "read", return_value=("same", {"bump": [0x9000, [1, 2]]}))):
                    run_case(elf, source, 1, out, "Test", out / "tmp", report)
                if broken is None:
                    self.assertEqual((report["stage"], report["status"]), ("complete", "pass"), report.get("reason"))
                    continue
                self.assertEqual(json.loads((out / f"{broken}.log").read_text()), answers[broken])
                self.assertEqual(report["status"], "command_failed", report.get("reason"))
                self.assertIn(f"{broken} exited {-9 if end == 'signal' else 139}", report["reason"])
                self.assertNotIn("accepted", report)

    def test_a_caller_with_an_array(self):
        """`some_total` hands its array to `total` (example/w2-O2.elf). Its claim `ArrayCalls` is stated only with the
        functions that the program file says it reaches, each with code read from that file, with kept up to 18,
        and with an example state. Every other request is refused before or after accept.lean."""
        text = ("layout Demo from image using AAPCS64\n"
                "def total (xs : List (BitVec 64)) : BitVec 64 := 0\n"
                "def someTotal (xs : List (BitVec 64)) : BitVec 64 := 7\n"
                "certify Demo.total (xs : roArray U @ x0 length x1) returns x0 frame 0 keeps abi\n"
                "  loop xs.prefix p => total p\n  models total\n"
                "certify Demo.some_total (xs : roArray U @ x0 length x1) returns x0 frame 16 keeps abi\n"
                "  models someTotal\n")
        models = ["total", "someTotal"]
        reading = {"models": models, "certify": ["certify Demo.total", "certify Demo.some_total"], "proofs": [],
                   "theorems": []}
        names = ["total", "some_total"]
        code = {"total": [0x1000110, [0xB4000141] + [0xD503201F] * 10],
                "some_total": [0x1000140, [0xB40000E1, 0xA9BF7BFD, 0x910003FD, 0x97FFFFF1, 0x91000400, 0xA8C17BFD,
                                          0xD65F03C0, 0xD28000E0, 0xD65F03C0]]}
        graph = {"total": SimpleNamespace(rows=(), calls=()),
                 "some_total": SimpleNamespace(rows=(), calls=(matrix.call_graph.Call("some_total", 3, "bl", 0x1000110,
                                                                                      "total"),))}
        good = ["total: Array, keeps x4 to x30", "some_total: ArrayCalls, keeps x4 to x30, with total loaded"]

        def run(claims=good, read=code, cases=("empty", "one")):
            asked = []

            def checker(out, key, command, result):
                if key == "syntax":
                    return json.dumps(reading)
                if key == "model":
                    return json.dumps({**reading, "shown": [], "parameters": [["xs"], ["xs"]], "unsure": []})
                if key != "acceptance":
                    return ""
                asked.extend(json.loads(command[-1]))
                return json.dumps({"code": names, "claims": claims, "unclaimed": [], "limits": [dict(symbol=n, constant=9, each=5) for n in names],
                                   "interrupted": [dict(symbol=n) for n in names],
                                   "certificates": [{"theorem": f"Demo.{n}.certified", "model": m}
                                                    for n, m in zip(names, models)],
                                   "theorems": [t for n in names for t in (f"Demo.{n}.certified", *(
                                       f"Test.Concrete.{n}.{k}Case.witnessed" for k in cases))]})
            with TemporaryDirectory() as tmp:
                out = Path(tmp)
                elf, source = out / "w2.elf", out / "Input.lean"
                elf.write_bytes(b"")
                source.write_text(text)
                (out / "before.json").write_text('{"elf": "same"}')
                (out / "Author.log").write_text("")
                report = {"sources": {}, "commands": {}}
                with (patch.object(certification, "generate", return_value={"Image": "", "Witnesses": ""}),
                      patch.object(certification, "cases", return_value={}),
                      patch.object(matrix, "record_command", side_effect=checker),
                      patch.object(matrix, "local_mirrors", return_value=["lake"]),
                      patch.object(matrix, "check_reading"), patch.object(matrix.user_text, "files", return_value="same"),
                      patch.object(matrix, "witnessed", return_value=list(cases)),
                      patch.object(matrix.linked, "load_image", return_value=graph),
                      patch.object(matrix.elfwords, "read", return_value=("same", read))):
                    run_case(elf, source, 1, out, "Test", out / "tmp", report)
            return report, asked

        report, asked = run()
        self.assertEqual((report["stage"], report["status"]), ("complete", "pass"), report.get("reason"))
        caller = asked[1]
        self.assertEqual((caller["widths"][0], caller["reaches"], caller["code"]), ("calls", ["total"], code["some_total"]))
        self.assertNotIn("reaches", asked[0])
        for name, change, reason in (
                ("callee at 2^60", dict(read={**code, "total": [2**60, code["total"][1]]}),
                 "the code of total at 0x1000000000000000 does not lie aligned below 2\\^55"),
                ("second code at the caller's address", dict(read={**code, "total": [0x1000140, [0xD2800000, 0xD65F03C0]]}),
                 "the code of total and of some_total overlap"),
                ("kept 19", dict(claims=[good[0], "some_total: ArrayCalls, keeps x19 to x30, with total loaded"]),
                 "some_total: the claim keeps x19 to x30 only"),
                ("no example state", dict(cases=()), "some_total: Gen.Witnesses has no example state")):
            with self.subTest(name):
                report, asked = run(**change)
                self.assertEqual((report["stage"], report["status"]), ("acceptance", "invalid"), report.get("reason"))
                self.assertRegex(report["reason"], reason)
                # Only the kept bound is a second look at the answer. The rest never reaches accept.lean.
                self.assertEqual(bool(asked), name == "kept 19")

    def test_what_a_caller_reaches(self):
        """The request that accept.lean gets: `reaches` from the call graph, and the code of each function."""
        calls = {"total": (), "some_total": (matrix.call_graph.Call("some_total", 3, "bl", 0x1000110, "total"),)}
        code = {"total": [0x1000110, [1] * 11], "some_total": [0x1000140, [1] * 9]}

        def item(symbol, **more):
            return dict(symbol=symbol, cases=["emptyCase", "oneCase"], code=code[symbol], **more)
        total, caller = item("total", widths=["array", [8], 64, []]), item("some_total", widths=["calls", [8], 64, []],
                                                                         reaches=["total"])
        matrix.checked_calls([total, caller], calls, code)
        for name, request, reason in (
                ("callee not in the call graph", [total, {**caller, "reaches": ["total", "other"]}],
                 "the call graph of the program file says total"),
                ("no reaches", [total, {k: v for k, v in caller.items() if k != "reaches"}],
                 "does not say which functions it reaches"),
                ("reaches of a function that is not a caller", [{**total, "reaches": []}, caller],
                 "only a caller with an array lists"),
                ("no example state", [total, {**caller, "cases": []}], "Gen.Witnesses has no example state"),
                ("scalar callee at 2^60", [item("some_total", scalar=dict(bits=[64], result=64, reaches=["total"]))],
                 "does not lie aligned below 2\\^55")):
            with self.subTest(name), self.assertRaisesRegex(ValueError, reason):
                matrix.checked_calls(request, calls, {**code, "total": [2**60, [1]]} if "2^60" in name else code)
        matrix.kept_at_most(["total: Array, keeps x0 to x30", "bump: Exact", "top: Calls, keeps x18 to x30, with b loaded"])
        with self.assertRaisesRegex(ValueError, "top: the claim keeps x19 to x30 only"):
            matrix.kept_at_most(["top: Calls, keeps x19 to x30, with b loaded"])

    def test_the_goal_after_a_timeout(self):
        """A scalar function whose default proof runs out of its budget is asked for its goal once more.
        An array is not, nor are two functions."""
        array = ("layout Demo from image using AAPCS64\ndef total (xs : List (BitVec 64)) : BitVec 64 := 0\n"
                 "certify Demo.bump (xs : roArray U @ x0 length x1) returns x0 frame 0 keeps abi\n"
                 "  loop xs.prefix p => total p\n  models total\n")
        scalar = ("layout Demo from image using AAPCS64\ndef total (x : BitVec 64) : BitVec 64 := x + 1\n"
                  "certify Demo.bump (x : U @ x0) returns x0 frame 0 keeps abi\n  models total\n")
        two = scalar + "certify Demo.next (x : U @ x0) returns x0 frame 0 keeps abi\n  models total\n"
        timeout, still_open = "(deterministic) timeout at `whnf`", "unsolved goals\n⊢ x = y"
        for text, error, want in ((scalar, timeout, True), (scalar, still_open, False), (array, timeout, False),
                                  (two, timeout, False)):
            asked = []

            def checker(out, key, command, result):
                asked.append(key)
                if key.endswith("Author"):
                    (out / "Author.log").write_text(f"error: Author.lean:9:4: {error}\n")
                    raise RuntimeError("Author exited 1")
                if key == "Goals":
                    raise RuntimeError("Goals exited 1")
                return json.dumps({"models": ["total"], "certify": ["certify"], "proofs": [], "theorems": []}) if key == "syntax" else ""
            with self.subTest(text=text, error=error), TemporaryDirectory() as tmp:
                out = Path(tmp)
                elf, source = out / "bump.elf", out / "Input.lean"
                elf.write_bytes(b"")
                source.write_text(text)
                report = {"sources": {}, "commands": {}}
                with (patch.object(certification, "generate", return_value={"Image": "", "Witnesses": ""}),
                      patch.object(certification, "cases", return_value={}), patch.object(certification, "divided", return_value={}),
                      patch.object(matrix, "record_command", side_effect=checker), patch.object(matrix, "misfit"),
                      patch.object(matrix, "local_mirrors", return_value=["lake"]), patch.object(matrix, "other_result", return_value=None),
                      patch.object(matrix, "check_reading"), patch.object(matrix.user_text, "files", return_value="same")):
                    try:
                        run_case(elf, source, 1, out, "Test", out / "tmp", report)
                    except RuntimeError:
                        pass
                self.assertIn("Author", asked, report)
                self.assertEqual("Goals" in asked, want, asked)
                self.assertNotEqual(report.get("status"), "pass")
                self.assertEqual(report.get("exhausted", False), want)

    def test_no_claim_stays_uncompared(self):
        """The request forgets to ask for a claim, of an array or of a scalar function. Then nothing compares it."""
        array = ("layout Demo from image using AAPCS64\ndef total (xs : List (BitVec 64)) : BitVec 64 := 0\n"
                 "certify Demo.bump (xs : roArray U @ x0 length x1) returns x0 frame 0 keeps abi\n"
                 "  loop xs.prefix p => total p\n  models total\n")
        scalar = ("layout Demo from image using AAPCS64\ndef total (x : BitVec 64) : BitVec 64 := x + 1\n"
                  "certify Demo.bump (x : U @ x0) returns x0 frame 0 keeps abi\n  models total\n")
        for text in (array, scalar):
            reading = {"models": ["total"], "certify": ["certify"], "proofs": [], "theorems": []}
            asked = []

            def checker(out, key, command, result):
                if key == "syntax":
                    return json.dumps(reading)
                if key == "model":
                    return json.dumps({**reading, "shown": [], "parameters": [["x"]], "unsure": [], "calls": [], "rebound": []})
                if key != "acceptance":
                    return ""
                asked.extend(json.loads(command[-1]))
                return json.dumps({"code": ["bump"], "claims": [], "unclaimed": ["bump: other form"],
                                   "certificates": [{"theorem": "Demo.bump.certified", "model": "total"}],
                                   "theorems": ["Demo.bump.certified"]})
            with self.subTest(text=text), TemporaryDirectory() as tmp:
                out = Path(tmp)
                elf, source = out / "bump.elf", out / "Input.lean"
                elf.write_bytes(b"")
                source.write_text(text)
                (out / "before.json").write_text('{"elf": "same"}')
                (out / "Author.log").write_text("")
                report = {"sources": {}, "commands": {}}
                with (patch.object(certification, "generate", return_value={"Image": "", "Witnesses": ""}),
                      patch.object(certification, "cases", return_value={}),
                      patch.object(matrix, "claim_request", return_value=(set(), {})),
                      patch.object(matrix, "record_command", side_effect=checker),
                      patch.object(matrix, "local_mirrors", return_value=["lake"]), patch.object(matrix, "other_result", return_value=None),
                      patch.object(matrix, "check_reading"), patch.object(matrix.user_text, "files", return_value="same"),
                      patch.object(matrix, "witnessed", return_value=[]),
                      patch.object(matrix.linked, "load_image", return_value={"bump": SimpleNamespace(rows=(), calls=())}),
                      patch.object(matrix.elfwords, "read", return_value=("same", {"bump": [0x9000, [1]]}))):
                    run_case(elf, source, 1, out, "Test", out / "tmp", report)
                self.assertEqual((report["stage"], report["status"]), ("acceptance", "invalid"), report.get("reason"))
                self.assertIn("a function whose claim was not compared with the library", report["reason"])
                self.assertFalse({"scalar", "widths"} & set(asked[0]))

    def test_a_result_outside_x0(self):
        """A certificate about a scratch register is true, but its reader takes it for the result of the C function."""
        def said(reg):
            return (f"The certify line reads the result from {reg}. A C function returns a number or an address " +
                    ("of up to 8 bytes in x0. Only a result of 16 bytes also uses x1" if reg == "x1" else
                     "in x0, so a C caller does not see this value"))
        two = "certify Demo.a (x : U @ x1) returns x0 frame 0 keeps abi\n  models f\n"
        for clause, reg in (("(a : U32 @ x0) (b : U32 @ x1) returns U32 @ x8", "x8"), ("(x : U @ x0) returns x1", "x1"),
                            ("(x : U @ x0)\n  returns\n  U32 @\n  x10", "x10"),
                            ("(xs : roArray U @ x2 length x3) returns ptr xs @ x2 or null", "x2"),
                            ("(d : woArray U8 @ x4 length x2) (v : U8 @ x1) returns ptr d @ x4", "x4"),
                            ("(d : woArray U8 @ x4 length x2) (s : roArray U8 @ x1 length x2) returns ptr d @ x4 disjoint d s", "x4"),
                            ("(returns : U @ x5) returns x0", None), ("(x : U32 @ x8) returns U32 @ x0", None),
                            ("(xs : roArray U @ x2 length x3) returns ptr xs @ x0 or null", None),
                            ("(x1 : rwArray U32 @ x3 fixed 4) returns void", None),
                            ("(x1 : rwArray U8 @ x3 length x2) (x2 : roArray U8 @ x1 length x2) returns void disjoint x1 x2", None)):
            line = f"certify Demo.ab {clause} frame 0 keeps abi"
            text = f"-- certify Demo.ab (\nlayout Demo from image using AAPCS64\n{two}{line}\n  models f\n"
            with self.subTest(clause):
                self.assertEqual(matrix.other_result(text, "".join(line.split())),
                                 reg and "author file line 5: " + said(reg))
        line = "certify Demo.bump (x : U @ x0) returns x8 frame 0 keeps abi"
        with TemporaryDirectory() as tmp:
            out = Path(tmp)
            (out / "bump.elf").write_bytes(b"")
            (out / "Input.lean").write_text(f"layout Demo from image using AAPCS64\n{line}\n  models plusOne\n")
            (out / "before.json").write_text('{"elf": "same"}')
            report, asked = {"sources": {}, "commands": {}}, []

            def reader(out, key, command, result):
                asked.append(key)
                return json.dumps({"models": ["plusOne"], "certify": [line]}) if key == "syntax" else ""
            with (patch.object(certification, "generate", return_value={"Image": "", "Witnesses": ""}),
                  patch.object(certification, "cases", return_value={}), patch.object(matrix, "check_reading"), patch.object(matrix.user_text, "files", return_value="same"),
                  patch.object(matrix, "record_command", side_effect=reader),
                  patch.object(matrix, "local_mirrors", return_value=["lake"]),
                  patch.object(matrix.linked, "load_image", return_value={"bump": SimpleNamespace(rows=(), calls=())}),
                  patch.object(matrix.elfwords, "read", return_value=("same", {"bump": [0x9000, [1, 2]]}))):
                run_case(out / "bump.elf", out / "Input.lean", 1, out, "Test", out / "tmp", report)
        self.assertEqual(asked[-1], "syntax")
        self.assertEqual(summary(report), f"Check failed at declaration. ValueError: author file line 2: {said('x8')}.")

    def test_preflight_before_toolchain(self):
        declaration = ("layout Demo from image using AAPCS64\n"
                       "certify Demo.bump (x : U @ x0) returns x0 frame 0 keeps abi\n"
                       "  models plusOne\n")
        cases = (
            (declaration.replace("from image", "from wrong"), "declaration", "layout Demo"),
            (declaration.replace("frame 0", "frame 8"), "declaration", "multiples of 16"),
            (declaration.replace("x : U @ x0", "xs : roArray Mystery @ x0 length x1"),
             "declaration", "unknown array element 'Mystery'"),
            # Without a loop clause this is a search. With a wrong one it is a bad reduction.
            (declaration.replace("x : U @ x0", "xs : roArray U @ x0 length x1"),
             "generate", "ELF64"),
            (declaration.replace("x : U @ x0", "xs : roArray U @ x0 length x1").replace(
                "  models", "  loop ys.prefix p => plusOne p\n  models"),
             "declaration", "expected loop xs.prefix"),
            (declaration.replace("x : U @ x0", "x : U @ x0) (y : U8 @ x0"),
             "declaration", "distinct X0"),
            (declaration.replace("x : U @ x0", "x : U @ x2) (y : U8 @ x0"),
             "generate", "ELF64"),
            (declaration, "generate", "ELF64"),
        )
        with TemporaryDirectory() as tmp, patch("subprocess.run") as run:
            out = Path(tmp)
            elf, source = out / "bad.elf", out / "Author.lean"
            elf.write_bytes(b"invalid")
            for text, stage, reason in cases:
                with self.subTest(stage=stage, reason=reason):
                    source.write_text(text)
                    report = {"sources": {}, "commands": {}}
                    run_case(elf, source, 1, out, "Test", out/"tmp", report)
                    self.assertEqual(report["stage"], stage)
                    self.assertIn(reason, report["reason"])
                    self.assertFalse(report["sources"])
            source.write_text(declaration)
            report = {"sources": {}, "commands": {}}
            with patch.object(certification, "generate",
                              side_effect=[{}, ValueError("no room for data")]), \
                    patch.object(certification, "cases", return_value={}), \
                    patch.object(certification, "divided", return_value=set()):
                run_case(elf, source, 1, out, "Test", out/"tmp", report)
            self.assertEqual(report["stage"], "witness generation")
            self.assertEqual(report["status"], "gap")
            self.assertIn("before checking the value proof", report["reason"])
            self.assertFalse(report["sources"])
            run.assert_not_called()

    def test_author_diagnostics(self):
        header = "error: CertiFFI/Programs/Test/Author.lean:8:0: unsolved goals"
        goal = "case step\nx : BitVec 64\n⊢ x + 1 =\n    f x"
        text = (f"warning: unrelated\ntrace: replay\n{header}\n{goal}\n"
                "warning: Author.lean:8:1: unused simp\nmore noise\n"
                "Some required targets logged failures:\n- Test.Author\nerror: build failed\n")
        detail = header + "\n" + goal
        self.assertEqual(author_errors(text), detail)
        self.assertFalse(author_errors(text.replace("Test/Author", "Test/Paths")))
        direct = "/tmp/Test/Author.lean:5:53: error: unsolved goals\n" + goal
        self.assertEqual(author_errors(direct + "\n/tmp/Test/Author.lean:6:1: warning: unused"),
                         direct)
        self.assertFalse(author_errors(direct.replace("Author.lean", "Image.lean")))
        self.assertLess(len(author_errors(header + "\n" + "x"*20000)), 12100)
        report = {"commands": {}, "status": "command_failed", "stage": "Author", "attempt": 1}
        console = StringIO()
        with TemporaryDirectory() as tmp, redirect_stdout(console):
            out = Path(tmp)
            with self.assertRaises(RuntimeError):
                record_command(out, "Author", [sys.executable, "-c",
                               f"print({text!r}, end=''); raise SystemExit(1)"], report)
            self.assertEqual((out / "Author.log").read_text(), text)
            self.assertEqual((out / report["author_errors"]).read_text(), detail + "\n")
            print(summary(report))
            self.assertIn("Value goal for pass 2", console.getvalue())
            self.assertIn("⊢ x + 1 =\n    f x", console.getvalue())
            self.assertNotIn("case step", console.getvalue())
            self.assertNotIn("Author.lean", console.getvalue())
            self.assertNotIn("more noise", console.getvalue())
            self.assertIn("Unsolved author goal", summary({**report, "attempt": 2}))

    def test_a_pass_that_rests_on_a_proof_in_the_file(self):
        """D4157: pass 2 says so, with the lines of the `theorem` declarations and of what follows `by`."""
        def spans(text, *parts):
            raw = text.encode()
            return [[raw.index(p.encode()), raw.index(p.encode()) + len(p.encode())] for p in parts]
        head, line = "-- ü ≤\ndef f (x : U) : U := x\n", "certify Demo.f (x : U @ x0) returns x0 models f "
        lemma = "theorem g : 1 = 1 := by\n  -- a remark\n\n  rfl /- and\n  more -/\n  -- the end"
        offered = "by\n  -- These steps lead to what pass 1 showed.\n  all_goals simp\n  -- ⊢ x = f x\n  exact g"
        only = "This proof has {} after `by`. Lean"
        both = "This proof has {}, counting the `theorem` declarations and what follows `by`. Lean"
        for lemmas, proof, lines, words in (
                ([], "by rfl", 1, only.format("1 line")), ([], offered, 2, only.format("2 lines")),
                # What the tool wrote for pass 2 counts, too: it stands in the author file.
                ([], offered.replace("\n  exact g", ""), 1, only.format("1 line")),
                ([lemma], offered, 4, both.format("4 lines")),
                ([lemma, lemma.replace(" g ", " h ")], "by exact g", 5, both.format("5 lines"))):
            text = head + "\n".join([*lemmas, line + proof]) + "\n"
            size = matrix.proof_size(text, [[text.encode().index((line + proof).encode()) + len(line), len(text.encode()) - 1]],
                                     spans(text, *lemmas, line + proof))
            self.assertEqual(size, dict(lines=lines, theorems=len(lemmas)))
            self.assertIn(words, matrix.rests(dict(attempt=2, proof_size=size)))
        size = dict(lines=12, theorems=2)
        self.assertEqual(matrix.rests(dict(attempt=2, proof_size=size)),
                         "This pass rests on a proof in the author file. This proof has 12 lines, counting the `theorem` declarations and "
                         "what follows `by`. Lean has checked it. It adds no assumption to those that every pass has.\n")
        self.assertEqual(matrix.rests(dict(attempt=2, proof_size=dict(lines=14, theorems=0), proofs=[[1, 2], [3, 4]])),
                         "This pass rests on proofs in the author file. Together they have 14 lines after `by`. Lean has checked "
                         "them. They add no assumption to those that every pass has.\n")
        # In pass 1 the tool makes the proof. Lemmas in the file are not used.
        self.assertEqual(matrix.rests(dict(attempt=1, proof_size=size)), "")
        self.assertEqual(matrix.rests({}), "")

    def test_a_name_with_two_readings_in_the_certify_line(self):
        head, line = "abbrev U := BitVec 64\n", "certify Demo.f (x : U @ x0) returns x0\n  models "
        for text, model, where, full in (
                ("def g : U := 1\ndef Demo.g : U := 2\n", "g", (5, 3), "Demo.g"),
                ("def f : U := 1\ntheorem Demo.f : 1 = 1 := rfl\n", "f", (5, 3), "Demo.f"),
                ("def g : U := 1\nnamespace Demo.f\ndef g : U := 2\nend Demo.f\n", "g", (7, 4), "Demo.f.g"),
                ("def A.g : U := 1\nopen A\ndef Demo.g : U := 2\n", "g", (6, 4), "Demo.g"),
                ("def Demo.U := 1\ndef g : U := 1\n", "g", (4, 2), "Demo.U"),
                ("def g : U := 1\ndef Demo.g' : U := 2\n", "g", None, None),
                ("def g : U := 1\n-- def Demo.g : U := 2\n", "g", None, None),
                ("def g : U := 1\ndef Demo.h : U := 2\ndef Other.g : U := 2\n", "g", None, None),
                ("def Demo.g : U := 2\ndef g : U := 1\n", "Demo.g", None, None),
                # Only one definition can be meant.
                ("namespace Demo\ndef g : U := 1\nend Demo\nopen Demo\n", "g", None, None),
                ("def Demo.g : U := 1\n", "g", None, None),
                ("def A.g : U := 1\nsection\nopen A\nend\ndef Demo.g : U := 2\nopen Demo\n", "g", None, None),
                ("def A.g : U := 1\ndef Demo.g : U := 2\nopen Demo A\n", "g", (6, 3), "Demo.g"),
                ("def x : U := 1\ndef Demo.x : U := 1\ndef g : U := 1\n", "g", None, None)):
            with self.subTest(text):
                why = other_reading(head + text + line + model + "\n")
                name = full and full.split(".")[-1]
                self.assertEqual(why, full and f"author file line {where[0]}: Lean reads the name {name} in this certify line as "
                                 f"your {full} from line {where[1]}, and a reader could take it for another definition. "
                                 f"Decide which one you mean. Then rename your {full}, and in this line write the name of the one you mean")
        # What follows the line is not known to Lean there.
        self.assertIsNone(other_reading(head + "def g : U := 1\n" + line + "g\ndef Demo.g : U := 2\n"))

    def test_a_name_of_the_library_is_not_a_fault_of_the_tool(self):
        head, tail = "abbrev U := BitVec 64\n", "def claim (x : U) : U := x\ncertify Demo.f (x : U @ x0) returns x0\n  models claim\n"
        for text, line in (("def machine.ret : U := 8\n", 2), ("namespace machine\n/- def -/\ndef ret : U := 8\nend machine\n", 4),
                           ("def Mine.ret : U := 8\nnamespace A\nend A\ndef ret : U := 8\n", None),
                           ("-- def machine.ret : U := 8\n", None)):
            report = dict(stage="Gen.Witnesses", status="command_failed", commands={})
            with self.subTest(text), TemporaryDirectory() as tmp, self.assertRaises(RuntimeError):
                (Path(tmp) / "input.lean").write_text(head + text + tail)
                (Path(tmp) / "Gen.Witnesses.lean").write_text("theorem a : f claim = machine.ret.toNat := rfl\n")
                record_command(Path(tmp), "Gen.Witnesses", [sys.executable, "-c",
                               "print(\"error: Test/Gen/Witnesses.lean:1:0: no\"); raise SystemExit(1)"], report)
            self.assertIn(f"author file line {line}: your definition has the name machine.ret, and the checker uses"
                          if line else "Tool limit", summary(report))
        for text, line in (("def Demo.f.scalarValue (x : U) : U := x\n", 2), ("namespace Demo.f\ntheorem body : 1 = 1 := rfl\nend Demo.f\n", None),
                           ("namespace Demo\nnamespace f.path0\ntheorem body : 1 = 1 := rfl\nend f.path0\nend Demo\n", 4),
                           ("def scalarValue (x : U) : U := x\n", None), ("def Demo.g.scalarValue (x : U) : U := x\n", None)):
            report = dict(stage="Author", status="command_failed", commands={}, attempt=1)
            with self.subTest(text), TemporaryDirectory() as tmp, self.assertRaises(RuntimeError):
                (Path(tmp) / "input.lean").write_text(head + text + tail)
                (Path(tmp) / "Gen.Paths.lean").write_text("namespace X.M1.Demo.f\nnamespace path0\ntheorem body {img} : A := b\n"
                                                          "end path0\nend X.M1.Demo.f\n")
                (Path(tmp) / "Gen.Image.lean").write_text("namespace X.M1.Demo.f\ndef scalarValue (x : U) : U := x\nend X.M1.Demo.f\n")
                record_command(Path(tmp), "Author", [sys.executable, "-c",
                               "print(\"error: Test/Author.lean:1:0: no\"); raise SystemExit(1)"], report)
            self.assertIn(f"author file line {line}: your definition has the name Demo.f." if line else
                          "Author check failed. See Author-errors.txt", summary(report))
            for known in (dict(value_goals="x + 2 = x + 1"), dict(value_goals="x + 2 = x + 1", pass2="Author-pass2.lean"),
                          dict(program_value="x + 2"), dict(undecided=True)):
                without = summary({**report, **known, "taken_name": None})
                self.assertNotIn("Also", without)
                self.assertEqual(summary({**report, **known}), without + (
                    "\nAlso: " + report["taken_name"].replace("is probably", "may be") if line else ""))

    def test_unknown_name_in_a_file_of_the_tool(self):
        # The line of a real log: a lemma that the generator used and did not state.
        real = ("CertiFFI/Programs/Matrix4342869b14c1367a5df2/Gen/Image.lean:327:227: error(lean.unknownIdentifier): "
                "Unknown identifier `joinedAnd`")
        author = ("abbrev U32 := BitVec 32\nlayout Demo from image using AAPCS64\ndef model (x : U32) : U32 := x\n"
                  "certify Demo.f (x : U32 @ x0) returns U32 @ x0 frame 0 keeps abi models model\n")
        old = "Build failed in {0}. Check for a toolchain or resource failure. Report {0}.log to the tool owner."
        new = ("Lean does not know a name in a file that the tool wrote. This is not a fault of your function or model, and a "
               "pass-2 proof cannot fix it. Please report it with {0}.log.")
        other = real.replace("327:227", "328:9")
        # The line of a real log of Lake, which builds these files for a user.
        lake = "error: CertiFFI/Programs/Matrix4342869b14c1367a5df2/Gen/Image.lean:327:227: Unknown identifier `joinedAnd`"
        rejected = "Tool limit or tool fault in {0}. Lean rejected"
        for key, log, source, words in (
                ("Gen.Image", real, author, new),
                ("Gen.Image", "✖ [9/9] Building Gen.Image\n" + lake + "\nSome required targets logged failures:\n"
                 "- CertiFFI.Programs.Matrix4342869b14c1367a5df2.Gen.Image\nerror: build failed", author, new),
                ("Gen.Image", lake.replace("joinedAnd", "model"), author, rejected),
                ("Gen.Image", lake.replace("327:227: Unknown identifier `joinedAnd`", "320:1: Type mismatch") + "\n" + lake,
                 author, rejected),
                ("Gen.Cases", real.replace("Image.lean", "Cases.lean"), author, new),
                # Text of the author can stand in a file of the tool.
                ("Gen.Image", real.replace("joinedAnd", "model"), author, old),
                ("Gen.Image", real.replace("joinedAnd", "Demo.helper"), author, old),
                ("Gen.Image", real.replace("joinedAnd", "Exit.model.extra"), author, old),
                ("Gen.Image", real + "\n" + other.replace("joinedAnd", "model"), author, old),
                ("Gen.Image", real, author.replace("model", "joinedAnd"), old),
                ("Gen.Image", real, None, old),
                # After another error a name can be missing for that reason, also if that error has a code in brackets.
                ("Gen.Image", other.replace("unknownIdentifier", "synthInstanceFailed") + "\n" + real, author, old),
                ("Gen.Image", real.replace("Image.lean:327:227: error", "Paths.lean:3:2: error") + "\n" + real, author, old),
                ("Gen.Image", "error: no such file\n" + real, author, old),
                ("Gen.Image", "info: IsaWitness/Old.lean:10:0: hook threw: an error\n" + real + "\n" +
                 other.replace("unknownIdentifier", "synthInstanceFailed"), author, new),
                # An error in another file, and another kind of error.
                ("Gen.Image", real.replace("Gen/Image", "Author"), author, old),
                ("Gen.Image", real.replace("unknownIdentifier", "other"), author, old),
                ("Author", real.replace("Gen/Image", "Author"), author, None)):
            report = dict(stage=key, status="command_failed", commands={}, attempt=1)
            with self.subTest(key=key, log=log, source=source), TemporaryDirectory() as tmp:
                if source:
                    (Path(tmp) / "input.lean").write_text(source)
                with self.assertRaises(RuntimeError):
                    record_command(Path(tmp), key, [sys.executable, "-c", f"print({log!r}); raise SystemExit(1)"], report)
                if words:
                    self.assertTrue(summary(report).startswith(words.format(key)), summary(report))
                else:
                    self.assertNotIn("a file that the tool wrote", summary(report))

    def test_summary_distinguishes_tool_failure_and_certificates(self):
        for error, expected in (("error: Test/Gen/Image.lean:12:0: unsolved goals", "Tool limit"),
                                ("Test/Gen/Image.lean:12:0: error: unknown identifier", "Tool limit"),
                                ("error: build failed", "toolchain or resource")):
            report = dict(stage="Gen.Image", status="command_failed", commands={})
            with TemporaryDirectory() as tmp, self.assertRaises(RuntimeError):
                record_command(Path(tmp), "Gen.Image", [sys.executable, "-c",
                               f"print({error!r}); raise SystemExit(1)"], report)
            self.assertIn(expected, summary(report))
            self.assertIn("cannot fix", summary(report))
            self.assertEqual("may not fit the code" in summary(report), expected == "Tool limit")
        report = dict(stage="Gen.Image", status="command_failed", commands={})
        with TemporaryDirectory() as tmp, self.assertRaises(RuntimeError):
            record_command(Path(tmp), "Gen.Image", [sys.executable, "-c", "print('error: Test/Gen/Image.lean:12:0: "
                           "(deterministic) timeout at `whnf`'); raise SystemExit(1)"], report)
        self.assertIn("ran out of its budget", summary(report))
        # The log also replays old notes of the library. They are not about this module.
        for word in ("Type mismatch", "(deterministic) timeout at `whnf`"):
            log = ("info: IsaWitness/Old.lean:10:0: hook threw: (deterministic) timeout at `whnf`\n"
                   "Old.name\tfail\tmaximum recursion depth has been reached\n"
                   f"error: Test/Gen/Cases.lean:84:30: {word}\n  h\n"
                   "info: IsaWitness/Old.lean:11:0: (deterministic) timeout\n")
            report = dict(stage="Gen.Cases", status="command_failed", commands={})
            with TemporaryDirectory() as tmp, self.assertRaises(RuntimeError):
                record_command(Path(tmp), "Gen.Cases", [sys.executable, "-c", f"print({log!r}); raise SystemExit(1)"], report)
            self.assertEqual("ran out of its budget" in summary(report), "timeout" in word)
            self.assertEqual("Lean rejected" in summary(report), "timeout" not in word)
        # Lean was killed. Under lake the exit code is 1, and only the log names 137.
        for stage in ("Gen.Image", "Author"):
            for log, code, stopped in (("", 137, True), ("error: Lean exited with code 137\n", 1, True), ("", 1, False),
                                       ("info: Lean exited with code 137 before\n", 1, False)):
                report = dict(stage=stage, status="command_failed", commands={})
                with TemporaryDirectory() as tmp, self.assertRaises(RuntimeError):
                    record_command(Path(tmp), stage, [sys.executable, "-c", f"print({log!r}, end=''); raise SystemExit({code})"], report)
                # The time is measured: on a busy machine it is not 0. The text must name the measured one, whatever it is.
                self.assertEqual("stopped_after" in report, stopped)
                self.assertEqual("failed" in summary(report), not stopped)
                if stopped:
                    command, = report["commands"].values()
                    self.assertEqual(report["stopped_after"], round(command["seconds"]))
                    for seconds in (report["stopped_after"], 7):
                        self.assertEqual(summary(report | dict(stopped_after=seconds)),
                                         f"Lean was stopped from outside after {seconds} seconds, for example by a time or memory limit "
                                         "on this machine. This does not say that your model or your file is wrong.")
        # What Lean had reported before stays in front.
        goal = "error: Test/Author.lean:9:4: unsolved goals\nx : BitVec 64\n⊢ x + 1 = x + 2\n"
        texts = []
        for end in ("", "error: Lean exited with code 137\n"):
            report = dict(stage="Author", status="command_failed", commands={}, attempt=1, abi="scalar")
            with TemporaryDirectory() as tmp:
                (Path(tmp) / "Author.lean").write_text("theorem value : f = g := by simp\n")
                with self.assertRaises(RuntimeError):
                    record_command(Path(tmp), "Author", [sys.executable, "-c", f"print({goal + end!r}, end=''); raise SystemExit(1)"], report)
            texts.append(summary(report))
        self.assertIn("⊢ x + 1 = x + 2", texts[0])
        command, = report["commands"].values()
        self.assertEqual(texts[1], texts[0] + f"\nLean was then stopped from outside after {round(command['seconds'])} seconds, "
                                              "so other errors may be missing.")
        for abi in ("array", "scalar"):
            text = summary(dict(stage="complete", status="pass", layout="Unit", symbol="test", abi=abi,
                                accepted={"certificates": [{"theorem": "Unit.test.certified", "model": "f"}], "claims": ["test: compared"]}))
            # message-4: the order of the parts, each once.
            parts = ["PASS  Unit.test.certified\n", matrix.PLACES, matrix.DEPENDS, matrix.TIME,
                     "WHAT IS PROVED, in our model of the processor: every call that meets the conditions and runs without "
                     "interruption returns to the address in X30 with the model result, and with SP, X18 to X30 and the low 128 bits "
                     f"of V0 to V31 preserved. {matrix.NO_OTHER}\n", matrix.UNCHECKED, *(f"- {matrix.OTHERS_WIDE if abi == 'array' and b == matrix.OTHERS else b}" for b in matrix.BULLETS)]
            places = [text.index(part) for part in parts]
            self.assertEqual(places, sorted(places))
            for part in parts:
                self.assertEqual(text.count(part), 1, part)
            self.assertEqual("readable" in text, abi == "array")
            self.assertTrue(text.endswith(matrix.BULLETS[-1]))
            for gone in ("The exact statement (`Spec`)", "Safe requires", "CodeDet", "Lean also checked", "Model: f",
                         "access plan", "setup conditions listed"):
                self.assertNotIn(gone, text)

    def test_the_line_under_pass_in_its_four_cases(self):
        """D3958, R3 6278: right under PASS, what a pass covers as to interrupts."""
        first = ("calls that run from the first instruction to the return without an interrupt, a page fault or a "
                 "signal.")
        nothing = ("On Linux an interrupt can come at any time. For a call that is interrupted this pass proves "
                   "nothing. That is a limit of the proof, not a fault found in your function.")
        self.assertEqual(matrix.uninterrupted({}),
                         f"This pass covers only {first} {nothing}\n")
        self.assertEqual(matrix.uninterrupted({"interrupted": {"symbols": ["f", "g"], "missing": {}}}),
                         f"The certificate covers only {first} For interrupts and page faults there is a "
                         "second theorem with more conditions, see INTERRUPTED RUNS below.\n")
        self.assertEqual(matrix.uninterrupted({"interrupted": {"symbols": ["f"], "missing": {"g": {}}}}),
                         f"The certificate covers only {first} For interrupts and page faults there is a "
                         "second theorem with more conditions, see INTERRUPTED RUNS below. Not every function has one: see NO RESULT FOR INTERRUPTED RUNS.\n")
        self.assertEqual(matrix.uninterrupted({"interrupted": {"symbols": [], "missing": {"f": {}}}}),
                         f"This pass covers only {first} {nothing} The tool could "
                         "prove nothing for such calls, see NO RESULT FOR INTERRUPTED RUNS below.\n")

    def test_pass_names_its_files_and_the_approved_sentences(self):
        """D, E, text 25, text 33 points 1 and 2 (D3875), each where it applies and nowhere else."""
        report = dict(stage="complete", status="pass", abi="scalar", accepted={
            "certificates": [{"theorem": "Demo.f.certified", "model": "f"}], "claims": ["f: Scalar"],
            "interface": ["certifyDemo.f(x:U@x0)returnsx0frame0keepsabi"]})
        text = summary(report)
        for absent in ("Program file", "This pass checks only", "unsigned numbers", "with local changes"):
            self.assertNotIn(absent, text)
        self.assertIn(f"V0 to V31 preserved. {matrix.NO_OTHER}\n", text)
        # On a busy computer other cores write all the time, so the message must say what they may write.
        self.assertIn("but not to the bytes that this call uses: its code, its arrays, structs, tables and stack, and the page table entries for all of these.", matrix.NO_OTHER)
        promise = "it cannot return with another result, get stuck or run forever."
        self.assertIn(promise[1:], matrix.NO_OTHER)
        guide = (Path(__file__).resolve().parents[3] / "docs/MATRIX.md").read_text()
        self.assertIn("for every run of this call without interruption, not only for one: " + promise, guide)
        self.assertIn("they leave alone the bytes that this call reads or writes: its code, also that of the functions that it calls, its arrays, structs, tables and stack, and the page table entries for all of these.", guide)
        self.assertIn("\n- No other thread, other process, signal handler or device changes memory that the function reads or "
                      "writes. If another thread or process writes this memory before or after the call, it must be "
                      "handed over properly, for example with a lock.\n", text)
        self.assertIn("\n- All pages of the code, and of the arrays, tables and stack frame that the certify line "
                      "declares, must already be in memory when the function is entered, and those that it may write "
                      "must already be writable.\n", text)
        files = dict(elf="demo.elf", elf_sha256="a" * 64, author="demo.lean", author_sha256="b" * 64,
                     head="c" * 40, local=False)
        text = summary(report | dict(files=files, unsigned=matrix.unsigned("def f (a b : U) : U := a >>> 1")))
        self.assertTrue(text.startswith("PASS  Demo.f.certified\n" + matrix.uninterrupted({})
                                        + "The tool does not check that your model, `f`, is what was asked for.\n"
                                        + matrix.PLACES + "\n"),
                        text[:400])
        about = ("\nThis pass is about the function `f`{} in demo.elf (sha256 " + "a" * 64 + "). It does not cover "
                 "another build, or copies of `f` that the compiler put into other functions or made into a separate "
                 "function, such as `f.constprop.0`. If the file that you use "
                 "has another hash, run the tool again. Do the same if you now have a newer commit of CertiFFI, because "
                 "a newer commit can refuse a program that an older one passed, or name other conditions.\nAuthor file: "
                 "demo.lean, sha256 " + "b" * 64 + ".\nCertiFFI commit " + "c" * 40 + ".\nThe tool does not check")
        self.assertIn(about.format(""), text)
        self.assertIn(about.format(" at 0x8870"), summary(report | dict(files=files, addresses={"f": 0x8870})))
        three = report | dict(files=files, addresses={"f": 16, "g": 32}, accepted=report["accepted"] | dict(
            certificates=[{"theorem": f"Demo.{n}.certified", "model": n} for n in "fgh"],
            claims=[f"{n}: Scalar" for n in "fgh"]))
        self.assertIn("This pass is about the functions `f` at 0x10, `g` at 0x20 and `h` in demo.elf (sha256 "
                      + "a" * 64 + "). It does not cover another build, or copies of these functions that the compiler "
                      "put into other functions or made into separate functions, such as `f.constprop.0`.", summary(three))
        self.assertIn("\n`>>>` on words means unsigned numbers: the word with all bits set is "
                      "the largest number, not -1. The tool can't know whether signed numbers were asked for. For the "
                      "signed forms, see docs/MATRIX.md, section \"Comparisons\".\n", text)
        self.assertIn("CertiFFI commit " + "c" * 40 + ", with local changes.\n",
                      summary(report | dict(files=files | dict(local=True))))
        narrow = report | dict(accepted=report["accepted"] | dict(
            interface=["certifyDemo.f(x:U32@x0)returnsU32@x0frame0keepsabi"]))
        self.assertIn("\nThis pass checks only W0, the low 32 bits of X0. Bits 32 to 63 of X0 are not checked. "
                      + result_regs.wider("32", "0") + " "
                      "If your function returns a small struct, another field can be there. " + result_regs.BYTES
                      + result_regs.BYTES_USE + "\n", summary(narrow))
        two = dict(stage="complete", status="pass", abi="scalar", accepted={
            "certificates": [{"theorem": f"Demo.{n}.certified", "model": n} for n in "fg"],
            "claims": ["f: Scalar", "g: Scalar"],
            "interface": ["certifyDemo.f(x:U@x0)returnsx0frame0keepsabi",
                          "certifyDemo.g(x:U32@x1)returnsU32@x1frame0keepsabi"]})
        text = summary(two)
        self.assertIn("\nFor g, this pass checks only W1, the low 32 bits of X1. Bits 32 to 63 of X1 are not checked. "
                      + result_regs.wider("32", "1") + " "
                      "If your function returns a small struct, another field can be there. " + result_regs.BYTES
                      + result_regs.BYTES_USE + "\n", text)
        self.assertEqual(text.count("his pass checks only"), 1)

    def test_hint_e_only_for_signs_in_definitions(self):
        head = "certify Demo.f (a : U @ x0) (b : U @ x1) returns x0 frame 0 keeps abi\n"
        none = ""
        unsigned = ("`<` on words means unsigned numbers: the word with all bits set is the "
                    "largest number, not -1. The tool can't know whether signed numbers were asked for. For the signed "
                    "forms, see docs/MATRIX.md, section \"Comparisons\".")
        for body, expected in (("def f (a b : U) : U := if a < b then a else b", unsigned),
                               ("def f (a b : U) : U := a >>> 3", "`>>>` on words means unsigned"),
                               ("def f (a b : U) : U := if a ≥ b && a < 5 then a else b >>> 1",
                                "`<`, `≥` and `>>>` on words mean unsigned numbers: the word "
                                "with all bits set is the largest number, not -1. The tool can't know whether signed "
                                "numbers were asked for. For the signed forms, see docs/MATRIX.md, section \"Comparisons\"."),
                               ("def f (a b : U) : U := if a.slt b then a else b",
                                "`slt` means signed numbers: the word with all bits set is "
                                "-1, not the largest number. The tool can't know whether unsigned numbers were asked "
                                "for. For the unsigned forms, see docs/MATRIX.md, section \"Comparisons\"."),
                               ("def f (a b : U) : U := if a.slt b then a else b\ndef g (a b : U) : U := "
                                "if a < b then a else b",
                                "On words, `<` means unsigned numbers and `slt` signed ones. The "
                                "word with all bits set is the largest number for the first and -1 for the second. "
                                "The tool can't know which was asked for at each place. Both forms are in docs/MATRIX.md, section \"Comparisons\"."),
                               # slt and < on one line: both are named.
                               ("def f (a b : U) : U := if a.slt b then 1 else if a < b then 2 else 0",
                                "On words, `<` means unsigned numbers and `slt` signed ones."),
                               ("def f (a b : U) : U := if a.toInt < b.toInt then a else b",
                                "`toInt` means signed numbers"),
                               # HB-5: the operands in the other order get no form that swaps them.
                               ("def f (a b : U) : U := if b < a then a else b", unsigned),
                               # D4035: a division on words has no sign mark of its own.
                               ("def f (a b : U) : U := a / 10", unsigned.replace("`<`", "`/`")),
                               ("def f (a b : U) : U := a/10", unsigned.replace("`<`", "`/`")),
                               ("def f (a b : U) : U := a % 10", unsigned.replace("`<`", "`%`")),
                               ("def f (a b : U) : U := a.udiv 10", unsigned.replace("`<`", "`udiv`")),
                               ("def f (a b : U) : U := a.umod 10", unsigned.replace("`<`", "`umod`")),
                               ("def f (a b : U) : U := [a, b].foldl (fun s x => s + x / 10) 0", "`/` on words means unsigned"),
                               ("def f (a b : U) : U := if a.slt b then a / 10 else b",
                                "On words, `/` means unsigned numbers and `slt` signed ones."),
                               ("def f (a b : U) : U := a.sdiv 10", "`sdiv` means signed numbers"),
                               ("def f (a b : U) : U := a.smod 10", "`smod` means signed numbers"),
                               ("def f (a b : U) : U := a + b -- a / 10", none),
                               ("def f (a b : U) : U := a + b /- a % 10 -/", none),
                               ("def f (a b : U) : U := if a = 5 \\/ b = 2 then 1 else 0", none),
                               ("def f (a b : U) : U := if a = 5 /\\ b = 2 then 1 else 0", none),
                               ("def f (xs : List U) : U := BitVec.ofNat 64 (xs.length / 2)", none),
                               ("def f (xs : List U) : U := BitVec.ofNat 64 ((xs.length) % 2)", none),
                               # A name or a length on the same line does not hide the division.
                               ("def f (size : U) : U := size / 512", "`/` on words means unsigned"),
                               ("def f (xs : List U) (a : U) : U := if xs.length = 0 then 0 else a / 10",
                                "`/` on words means unsigned"),
                               ("def f (a b : U) : U := BitVec.ofNat 64 (a.toNat / 10)", "`/` on words means unsigned"),
                               ("def f (a b : U) : U := BitVec.ofInt 64 (a.toInt / 10)", "`toInt` means signed numbers"),
                               # R1 9472: `toInt` in another part of the line does not hide an unsigned division.
                               ("def f (a b : U) : U := if a.toInt < 0 then 0 else a / 10",
                                "On words, `/` means unsigned numbers and `toInt` signed ones."),
                               ("def f (a b : U) : U := if a.toInt < 0 ∧ b % 2 = 1 then 0 else a",
                                "On words, `%` means unsigned numbers and `toInt` signed ones."),
                               ("def f (a b : U) : U := BitVec.ofInt 64 ((a.toInt + b.toInt) / 2)",
                                "`toInt` means signed numbers"),
                               # R1 e477: `;` ends a piece as well.
                               ("def f (a : U) : Nat := let d := a / 10; d.toInt.toNat",
                                "On words, `/` means unsigned numbers and `toInt` signed ones."),
                               # What counts is the left operand, not the piece: these divide words beside a `toInt`.
                               ("def f (a b : U) : U := if (a / 10).toInt < 0 then 0 else 1",
                                "On words, `/` means unsigned numbers and `toInt` signed ones."),
                               ("def f (a b : U) : U := BitVec.ofInt 64 (a.toInt / 10) + b / 10",
                                "On words, `/` means unsigned numbers and `toInt` signed ones."),
                               ("def f (a b : U) : U := BitVec.ofInt 64 a.toInt / 10",
                                "On words, `/` means unsigned numbers and `toInt` signed ones."),
                               ("def f (a b : U) : U := BitVec.ofInt 64 ((a.toInt / 10) % 7)", "`toInt` means signed numbers"),
                               ("def f (a b : U) : U := BitVec.ofInt 64 (a.toInt * b.toInt / 10)", "`toInt` means signed numbers"),
                               ("def f (xs : List U) (a : U) : U := let n := xs.length; if a < 5 then 0 else 1", unsigned),
                               ("def f (a b : U) : U := a + b", none),
                               ("def f (a b : U) : U := a + b -- a < b only in a comment", none),
                               ("def f (a b : U) : U := [a, b].foldl (fun s x => s + x) 0 |>.rotateLeft 3", none),
                               ("def f (a b : U) : U := a <<< 2", none)):
            text = matrix.unsigned(head + body)
            self.assertTrue(text.startswith(expected) and bool(text) == bool(expected), (body, text))

    def test_the_result_comes_first(self):
        """Whoever reads only the first line reads PASS or the refusal, never the loop or the line on the table."""
        bytes_ = "The concrete table witness checks 8 bytes on 1 page."
        done = dict(stage="complete", status="pass", layout="Unit", symbol="test", accepted={
            "certificates": [{"theorem": "Demo.f.certified", "model": "f"}], "claims": ["f: compared"]})
        text = summary(done | dict(abi="table", witness_bytes=bytes_))
        self.assertTrue(text.startswith("PASS  Demo.f.certified\n"), text[:200])
        self.assertTrue(text.endswith("\n" + bytes_), text[-200:])
        text = summary(done | dict(abi="values", preview="loop i"))
        self.assertTrue(text.startswith("PASS  Demo.f.certified\n"), text[:200])
        self.assertTrue(text.endswith("\n\nValue loop\nloop i"), text[-200:])
        refused = dict(stage="Author", status="command_failed", attempt=1, abi="table", author_errors="Author-errors.txt")
        self.assertNotIn(bytes_, matrix.summary(refused | dict(witness_bytes=bytes_)))
        self.assertTrue(matrix.summary(refused | dict(preview="loop i")).startswith("Author check failed."))

    def test_table_summary_states_the_alignment_exception(self):
        text = summary(dict(stage="complete", status="pass", layout="Unit", symbol="test",
                            abi="table", accepted={
                                "certificates": [{"theorem": "Demo.f.certified", "model": "f"}], "claims": ["f: Table"]}))
        self.assertIn("readable at its declared extent and end at or below 2^55", text)
        self.assertIn("read at least once and only by unsigned", text)
        self.assertIn("immediate-offset LDR X may start at any address", text)
        self.assertIn("Every other table must be aligned to its element size", text)
        self.assertNotIn("extent, aligned", text)

    def test_summary_names_the_code_of_callees(self):
        report = dict(stage="complete", status="pass", abi="scalar", accepted={
            "certificates": [{"theorem": f"Demo.{n}.certified", "model": n} for n in "fg"], "claims": ["f: compared", "g: compared"]})
        self.assertNotIn("in memory exactly as in this program file", summary(report))
        self.assertIn("the code of every function that is called is in memory exactly as in this program file",
                      summary({**report, "calls": True}))
        # The code of a function that is called counts as used, too.
        self.assertIn("uses: its code and that of the functions that it calls, its arrays,", summary({**report, "calls": True}))
        self.assertNotIn("that of the functions that it calls", summary(report))
        # With the call graph: each caller, the functions it runs, at their addresses.
        named = summary({**report, "calls": True, "reaches": {"f": ["g"]}, "addresses": {"f": 0x1000140, "g": 0x1000110}})
        self.assertIn("f calls these functions, directly or through others: g at 0x1000110. Each of them has its own "
                      "certificate in this run. The certificate of f assumes that the code of all of them is in memory "
                      "exactly as in this program file, at the same addresses. Their results are not assumed: this run proves each of "
                      "them against its own model.\n", named)
        self.assertNotIn("other addresses", named)
        filed = summary({**report, "calls": True, "reaches": {"f": ["g"]}, "addresses": {"f": 0x1000140, "g": 0x1000110},
                         "files": {"elf": "calls.elf", "elf_sha256": "ab", "author": "a.lean", "author_sha256": "cd",
                                   "head": "h", "local": False}})
        self.assertIn("in calls.elf (sha256 ab). It does not cover functions at other addresses in this file, even if "
                      "they call one of these. It does not cover another build", filed)
        self.assertIn("It ends at or below 2^55. What the function may write", named)
        self.assertNotIn("If you build one of them again", named)
        self.assertIn('"Every call" means every call that meets the conditions, from anywhere in the program, not only '
                      "from the functions named here.", named)
        self.assertIn("the return address in X30 lies outside the code of this function and of every function that "
                      "it calls, and below 2^55.", named)
        self.assertNotIn("includes the code of every function it reaches", named)
        self.assertNotIn("can run code of these functions", named)
        self.assertIn("This pass is about runs without interruption. An interruption while a called function runs is "
                      "not covered either.", named)
        self.assertNotIn("number of steps", named)
        # A scalar caller without a frame: no stack sentence, no example state.
        self.assertNotIn("conditions on the stack must hold every time", named)
        self.assertNotIn("example state", named)
        framed = summary({**report, "calls": True, "reaches": {"f": ["g"]}, "frames": {"f": 32}})
        self.assertIn("The conditions on the stack must hold every time f is called, even if it then uses no stack "
                      "and calls no other function.", framed)
        checked = summary({**report, "calls": True, "reaches": {"f": ["g"]}, "frames": {"f": 32}, "accepted": {
            **report["accepted"], "satisfiable": ["X.Concrete.f.scalarCase.satisfiable"]}})
        self.assertIn("Lean checked that at least one start state meets all conditions that the certificate of "
                      "f itself contains (`X.Concrete.f.scalarCase.satisfiable`).", checked)
        both = {**report, "calls": True, "reaches": {"f": ["g"]}, "accepted": {
            **report["accepted"], "satisfiable": ["X.Concrete.f.scalarCase.satisfiable"]}}
        words = "f itself contains, not those of the second theorem (`X.Concrete.f.scalarCase.satisfiable`)."
        self.assertIn(words, summary({**both, "interrupted": dict(symbols=["f"], missing={})}))
        self.assertNotIn(words, summary({**both, "interrupted": dict(symbols=[], missing={})}))
        self.assertNotIn("not covered either", summary({**report, "calls": True, "reaches": {"f": ["g"]},
                                                        "interrupted": dict(symbols=["f"], missing={})}))

    def test_summary_of_an_array_caller(self):
        """R3's words (batch2-words.md part 2): the stack on every path, the bytes used together, the example state."""
        report = dict(stage="complete", status="pass", abi="array", calls=True, reaches={"s": ["t"]},
                      addresses={"s": 0x1000140, "t": 0x1000110}, apart=["s"], frames={"s": 16}, accepted={
            "certificates": [{"theorem": f"Demo.{n}.certified", "model": n} for n in "ts"],
            "claims": ["t: Array", "s: ArrayCalls"],
            "theorems": ["Demo.t.certified", "Demo.s.certified", "X.Concrete.s.emptyCase.witnessed",
                         "X.Concrete.s.oneCase.witnessed"]})
        text = summary(report)
        self.assertIn("The conditions on the stack must hold every time s is called, even if it then uses no stack "
                      "and calls no other function.", text)
        self.assertNotIn("for example for an empty array", text)
        self.assertIn("The tool built one example state, with an array of one element, in which these conditions "
                      "hold together (X.Concrete.s.oneCase.witnessed). It is not a run of your program, and it does "
                      "not show that your callers meet the conditions.", text)
        self.assertNotIn("emptyCase", text)
        self.assertIn("The function restores SP and X18 through X30. s and the functions it calls use these 16 bytes "
                      "together. The call of s itself leaves every byte that the program can read, apart from those 16 stack bytes, "
                      "as it was before. The contents of those 16 bytes on return are not specified.", text)
        self.assertNotIn("Their contents", text)
        self.assertIn("so spilled values, including secrets, can remain there, also those of the called functions.",
                      text)
        # With the satisfiable theorem that accept.lean compared: that one is named, not the witness.
        met = summary({**report, "accepted": {**report["accepted"], "satisfiable": ["X.Concrete.s.oneCase.satisfiable"]}})
        self.assertIn("Lean checked that at least one start state, with at least one element in the array, meets all "
                      "conditions that the certificate of s itself contains (`X.Concrete.s.oneCase.satisfiable`). The tool "
                      "built that state. It is not a run of your program, and it does not show that your callers meet "
                      "the conditions. Conditions below that are not part of the certificate, for example that no "
                      "other thread changes the memory, are not covered by this check.", met)
        self.assertNotIn("The tool built one example state", met)
        self.assertNotIn("witnessed", met)
        # Another function's theorem does not count.
        other = summary({**report, "accepted": {**report["accepted"], "satisfiable": ["X.Concrete.t.oneCase.satisfiable"]}})
        self.assertNotIn("Lean checked that at least one start state", other)
        # Without a checked example state, no sentence about it.
        bare = {**report, "accepted": {**report["accepted"], "theorems": ["Demo.t.certified", "Demo.s.certified"]}}
        self.assertNotIn("example state", summary(bare))
        # A frame without calls keeps the old words.
        alone = summary({**report, "reaches": {}, "calls": False})
        self.assertIn("can remain there.", alone)
        self.assertNotIn("use these 16 bytes together", alone)

    def test_summary_names_interrupted_results(self):
        report = dict(stage="complete", status="pass", abi="scalar", accepted={
            "certificates": [{"theorem": f"Demo.{n}.certified", "model": n} for n in "fgh"],
            "claims": [f"{n}: Scalar" for n in "fgh"]})
        self.assertNotIn("INTERRUPTED", summary(report))
        gap = dict(function="g", word=0, instruction="0xf81f0ffe, strPre", reason="no retry proof for this instruction")
        text = summary({**report, "interrupted": dict(symbols=["f"], missing={"g": gap, "h": gap})})
        self.assertIn("INTERRUPTED RUNS: a second theorem compares interrupted executions with the certified run. It is proved "
                      "only under the assumptions below. Acceptance builds it from the claim of the library that the certificate "
                      "was compared with, and Lean checks it. This theorem asks for more", text)
        self.assertIn("During the call nobody else changes the declared memory, and nobody except Linux itself changes its pages or their permissions. Other threads may "
                      "use, map and unmap other ordinary memory. No thread maps device memory", text)
        self.assertIn("The processor and Linux must behave as our models describe. "
                      "These and the further conditions in the guide are assumed, not proved. One of them: on Linux 7.0.0-1019 the program and "
                      "its libraries must not call madvise(MADV_DONTNEED). The full", text)
        self.assertIn("after every interruption. When the function is entered, no interrupt is waiting. One may arrive "
                      "right after that moment. During the call nobody", text)
        self.assertNotIn("must behave as our models describe", summary(report))
        self.assertLess(text.index("WHAT IS PROVED"), text.index("INTERRUPTED RUNS: a second"))
        self.assertLess(text.index("NO RESULT FOR INTERRUPTED RUNS of h"), text.index(matrix.UNCHECKED))
        self.assertTrue(summary(report).endswith(matrix.BULLETS[-1]))
        for condition in ("GB10", "nobody else changes", "Entry and Physical in", "Others in",
                          "leaves open", "Fetches in", "At its first return", "also if it has not returned yet", "are not covered", "Nothing here promises"):
            self.assertIn(condition, text)
        self.assertNotIn("for more than the certificate: a direct call", text)
        for path in re.findall(r"CertiFFI/\S+\.lean", text):
            self.assertTrue((Path(__file__).parents[3] / path).is_file(), path)
        self.assertIn("NO RESULT FOR INTERRUPTED RUNS of g: word 0 (0xf81f0ffe, strPre): no retry proof for this", text)
        self.assertIn("NO RESULT FOR INTERRUPTED RUNS of h: word 0 (0xf81f0ffe, strPre) in g, which it reaches: no", text)

    def test_no_interrupted_result_without_an_instruction(self):
        """Acceptance found no theorem, but every instruction is in the table: the tool says that this is its own gap."""
        fn = SimpleNamespace(name="f", rows=(), widths=(), words=(), calls=())
        report = dict(stage="complete", status="pass", abi="scalar", accepted={
            "certificates": [{"theorem": "Demo.f.certified", "model": "f"}], "claims": ["f: Scalar"]},
            interrupted=matrix.interrupts.report([dict(symbol="f", why="the kernel does not accept it")], {"f": fn}))
        text = summary(report)
        self.assertIn("NO RESULT FOR INTERRUPTED RUNS of f: the tool did not find this theorem. This is a gap in the tool, not a "
                      "fault found in your function. The certificate above covers runs without interruption only.\n", text)
        self.assertTrue(text.startswith("PASS  Demo.f.certified\n"))

    def test_summary_names_interrupted_callers(self):
        """Interruptions inside a called function: only for a caller, with its own frame, and never beside the opposite."""
        report = dict(stage="complete", status="pass", abi="scalar", calls=True, reaches={"f": ["g"], "h": ["g"]}, frames={"f": 16},
                      addresses={"f": 0x1000100, "g": 0x1000200, "h": 0x1000300}, accepted={
            "certificates": [{"theorem": f"Demo.{n}.certified", "model": n} for n in "fgh"],
            "claims": [f"{n}: Scalar" for n in "fgh"]})
        without = "This pass is about runs without interruption."
        text = summary({**report, "interrupted": dict(symbols=["f", "g", "h"], missing={})})
        self.assertIn('For f, this also covers interruptions while a function that it calls is running. "First return" then means '
                      "the return of f to its own caller. What this theorem asks of the declared memory also holds for the code of "
                      "every function that f calls, directly or through others, and for the 16 bytes below SP that they use "
                      "together. It covers these functions only while they run for f. For h, this also", text)
        self.assertIn("function that h calls, directly or through others. It covers these functions only while they run for h. "
                      "The tool does not check", text)
        self.assertNotIn("For g, this also covers", text)
        self.assertNotIn(without, text)
        gap = dict(function="g", word=0, instruction="0xf81f0ffe, strPre", reason="no retry proof for this instruction")
        text = summary({**report, "interrupted": dict(symbols=["f"], missing={"g": gap, "h": gap})})
        self.assertNotIn("For h, this also covers", text)
        self.assertEqual(text.count(without), 1)
        self.assertNotIn("this also covers interruptions", summary(report))

    def test_summary_names_scalar_and_array_witnesses(self):
        report = dict(stage="complete", status="pass", abi="array", scalar_functions=["f"], accepted={
            "certificates": [{"theorem": f"Demo.{n}.certified", "model": n} for n in "fg"], "claims": ["f: compared", "g: compared"]})
        self.assertIn("\n- The array must be readable, aligned to its element size", summary(report))
        self.assertNotIn("scalar", summary({**report, "scalar_functions": []}))

    def test_summary_names_every_frame(self):
        one = dict(stage="complete", status="pass", abi="scalar", frames={"f": 16}, lookups=["f"], accepted={
            "certificates": [{"theorem": "Demo.f.certified", "model": "f"}], "claims": ["f: Scalar"]})
        text = summary(one)
        self.assertIn("\n- The 16 bytes below SP must be readable and writable", text)
        self.assertIn("so spilled values, including secrets, can remain there.\n- The code of the function", text)
        several = one | dict(abi="array", scalar_functions=["f", "g"], frames={"f": 16, "g": 32}, accepted={
            "certificates": [{"theorem": f"Demo.{n}.certified", "model": n} for n in "fgh"],
            "claims": [f"{n}: compared" for n in "fgh"]})
        text = summary(several)
        # A later function without a frame must not hide the conditions of an earlier one.
        self.assertIn("\n- For f, the 16 bytes below SP must be", text)
        self.assertIn("\n- For g, the 32 bytes below SP must be", text)
        self.assertIn("at least 32 and at most 2^55", text)
        self.assertIn("\n- The array must be readable", text)
        self.assertNotIn("below SP", summary(several | dict(frames={})))

    def test_parameters_in_another_order(self):
        line = "certifyDemo.minus(balance:U@x0)(fee:U@x1)returnsx0frame0keepsabi"
        self.assertEqual(matrix.reordered(line, ["fee", "balance"]), (["balance", "fee"], ["fee", "balance"]))
        for names in (["balance", "fee"], ["a", "b"], ["x", "fee"], ["fee"], []):
            self.assertIsNone(matrix.reordered(line, names))

    def test_names_with_an_underscore_in_another_order(self):
        """D4143: `_a` counts as `a`. Only the bare `_` is no name."""
        line = "certifyDemo.minus(a:U@x0)(b:U@x1)returnsx0frame0keepsabi"
        for names in (["_b", "_a"], ["_b", "a"], ["b", "_a"], ["__b", "a"]):
            self.assertEqual(matrix.reordered(line, names), (["a", "b"], names))
        for names in (["_a", "_b"], ["a", "_b"], ["_", "_"], ["_", "a"], ["_b", "_"], ["_a", "a"]):
            self.assertIsNone(matrix.reordered(line, names), names)
        under = line.replace("(a:", "(_a:")
        self.assertEqual(matrix.reordered(under, ["b", "a"]), (["_a", "b"], ["b", "a"]))
        self.assertIsNone(matrix.reordered(under, ["a", "b"]))
        # Side by side, `a` and `_a` are two names.
        both = line.replace("(b:", "(_a:")
        self.assertEqual(matrix.reordered(both, ["_a", "a"]), (["a", "_a"], ["_a", "a"]))
        self.assertIsNone(matrix.reordered(both, ["a", "_a"]))

    def test_count_read_as_32_bits(self):
        line = "layout Demo from image using AAPCS64\ncertify Demo.f (xs : roArray U @ x0 length x1) returns x0 frame 0"
        says = "The count in x1 seems to be read as 32 bits, but length x1 means all 64 bits. Use size_t for the count."
        narrow = {"cbz w1": 0x340000E1, "mov w9, w1": 0x2A0103E9, "cmp w1, #1": 0x7100043F,
                  "add x3, x2, w1, uxtw #3": 0x8B214C43}
        wide = {"cbz x1": 0xB40000E1, "mov x9, x1": 0xAA0103E9, "cmp x1, #1": 0xF100043F, "add x3, x2, x1, lsl #3": 0x8B010C43}
        other = [0xAA0003E2, 0xD2800000, 0x52800028]  # mov x2, x0. mov x0, #0. mov w8, #1
        for name, word in narrow.items():
            with self.subTest(name):
                self.assertIn(says, matrix.narrow_count(line, [*other, word]))
        for name, word in wide.items():
            with self.subTest(name):
                self.assertEqual(matrix.narrow_count(line, [*other, word, 0x340000E1]), "")
        self.assertEqual(matrix.narrow_count(line.replace("length", "endAt"), [0x340000E1]), "")
        for reason, whole in (("not supported", "not supported. Use it."), ("Not in all.", "Not in all. Use it."),
                              ("a fault (back path [1 → 2])", "a fault (back path [1 → 2]). Use it."),
                              ("Is it?\n", "Is it? Use it.")):
            self.assertEqual(matrix.and_then(reason, "Use it."), whole)
            self.assertEqual(matrix.and_then(reason, ""), reason)

    def test_what_a_pass_speaks_about(self):
        line = "certify Demo.f (x : U @ x0) (y : U @ x1) returns x0 frame 0 keeps abi\n  models f"
        part = dict(layout="", certify=line, unused=[], letters=[], definitions=[
            dict(name="U", written="U", type=True, text="abbrev U := BitVec 64", printed=None),
            dict(name="f", written="f", type=False, text="def f (x y : U) : U := x + y <<< 3", printed="fun (x y : U) => (x + (y <<< 3))")])
        text = matrix.shown([part, part], matrix.UNJUDGED)
        self.assertEqual(text.count("def f (x y"), 1)
        self.assertIn("\n      models f\nHow Lean reads your definitions, with all brackets:\n    f := fun (x y : U) => (x + (y <<< 3))\n"
                      + matrix.UNJUDGED, text)
        self.assertNotIn("WARNING", text)
        fields = "layout Demo from image using AAPCS64\n  record Row stride 16 [key : U32 @ 0, weight : U32 @ 4]"
        self.assertIn("comment stays):\n    layout Demo from image using AAPCS64\n      record Row stride 16 [key",
                      matrix.shown([{**part, "layout": fields}], ""))
        self.assertIn("WARNING: `f` never uses its arguments `x`, `y`.", matrix.shown_warnings([{**part, "unused": ["x", "y"]}]))
        self.assertNotIn("never uses", matrix.shown([{**part, "unused": ["x", "y"]}], ""))
        long = {**part, "definitions": [dict(name="g", written="g", type=False, text="def g :=\n" * 60, printed=None)]}
        self.assertIn("  g\nSPEC\nWARNING: The text is longer than 60 lines, so it is not shown here. Read it in result.json", matrix.shown([long], "SPEC\n"))
        inner = {**part, "letters": ["`ο` has the letter ο (U+03BF)"], "definitions": [
            dict(name="A.k", written="k", type=False, text="def k : U → U\n  | _ => 0", printed=None)]}
        text = matrix.shown([inner], "SPEC\n")
        self.assertLess(text.index("SPEC\n"), text.index("WARNING"))
        self.assertIn("\n    A.k:\n    def k : U → U\n", text)
        self.assertIn("WARNING: for `A.k` you see only your own text, not how Lean reads it, because Lean rewrites a match "
                      "or a recursion. This is a limit of the tool, not a fault found in `A.k`. Check the brackets in "
                      "your text yourself.\n", text)
        two = {**inner, "definitions": [{**inner["definitions"][0], "name": n} for n in ("A.k", "A.m")]}
        self.assertIn("WARNING: for `A.k` and `A.m` you see only", matrix.shown([two], ""))
        self.assertIn("WARNING: The name `ο` has the letter ο (U+03BF). It may look like", matrix.shown_warnings([inner]))
        self.assertNotIn("WARNING: The name", text)
        accepted = {"certificates": [{"theorem": "Demo.f.certified", "model": "f"}], "claims": ["f: Scalar"]}
        report = dict(stage="complete", status="pass", layout="Demo", symbol="f", abi="scalar", accepted=accepted, shown=[part])
        self.assertIn(matrix.PLACES + "\nYOUR CLAIM AND YOUR MODEL", summary(report))
        self.assertNotIn("The exact statement (`Spec`)", summary(report))
        for abi in ("scalar", "array", "values", "table", "search", "fixed", "map", "overlap", "record"):
            for claims, compared in (([], False), (["g: Array"], False), (["f: Array, keeps x18 to x30"], True)):
                with self.subTest(abi, claims=claims):
                    case = {**report, "abi": abi, "accepted": {**accepted, "claims": claims}}
                    if not compared:  # Then there is no text of a pass at all.
                        with self.assertRaisesRegex(ValueError, "every claim compared"):
                            summary(case)
                        continue
                    self.assertIn(matrix.UNCHECKED, summary(case))
                    self.assertNotIn("This does not cover the second theorem", summary(case))

    def test_no_name_is_defined_twice(self):
        """A second constant with the name of a build target replaced it, and only a real run noticed."""
        tree = ast.parse(Path(matrix.__file__).read_text())
        names = [n for s in tree.body for n in ([s.name] if hasattr(s, "name") else
                                                [t.id for t in getattr(s, "targets", ()) if isinstance(t, ast.Name)])]
        self.assertEqual(sorted(n for n in set(names) if names.count(n) > 1), [])

    def test_which_claims_were_compared(self):
        def told(claims, lifted=(), missing=()):
            accepted = {"certificates": [{"theorem": f"Demo.{n}.certified", "model": n} for n in ("bump", "thrice")],
                        "claims": claims}
            return matrix.comparison(dict(abi="scalar", accepted=accepted, interrupted=dict(symbols=lifted, missing=missing)))

        both, one = ["bump: Scalar", "thrice: Scalar"], ["bump: Scalar"]
        self.assertIsNone(told(both))  # message-4: only the check, no sentence of its own.
        for claims, lifted in (([], ()), (one, ()), (one, ["thrice"]), ([], ["bump", "thrice"])):
            with self.assertRaisesRegex(ValueError, "every claim compared"):
                told(claims, lifted)
        # The second theorem is named in its own head now (R3 17a8), not after the claim.
        self.assertIsNone(told(both, ["thrice"]))
        # Without a second theorem there is nothing to add.
        self.assertIsNone(told(both, missing=["bump", "thrice"]))

    def test_names_that_read_like_expressions(self):
        for name in ("«x + 2»", "«x+2»", "«a b»", "«256»"):
            with self.assertRaisesRegex(ValueError, "line 2: the name .* reads like an expression"):
                matrix.visible(f"def f := 1\ncertify Demo.f ({name} : U @ x0)")
        matrix.visible("certify Demo.«_ZN3foo17h.1$» (x : U @ x0)")

    def test_value_loop_summary(self):
        text = summary(dict(stage="complete", status="pass", layout="Unit", symbol="test",
                            abi="values", accepted={"certificates": [{"theorem": "Demo.f.certified", "model": "f"}],
                                                    "claims": ["f: Values"]}))
        self.assertNotIn("Run and Recorded share a step count", text)
        self.assertIn(matrix.TIME, text)

    def test_checker_answers(self):
        self.assertEqual(decision('info: noise\n{"model":"f"}\n'), {"model": "f"})
        for log in ("", "killed", '{"model":"f"}\nlate noise', "[1]"):
            with self.assertRaises(RuntimeError):
                decision(log)
        with self.assertRaisesRegex(ValueError, "line 4: 'axiom' is not allowed\n    axiom a"):
            decision('{"refused":"\'axiom\' is not allowed","line":4,"text":"  axiom a"}')
        with self.assertRaisesRegex(ValueError, "depends on axiom"):
            decision('{"failed":"x depends on axiom y"}')
        text = ("layout Demo from image using AAPCS64\n"
                "certify Demo.a (x : U @ x0) returns x0 frame 0 keeps abi\n  models f\n")
        reading = {"layout": "layoutDemofromimageusingAAPCS64",
                   "certify": ["certifyDemo.a(x:U@x0)returnsx0frame0keepsabi"], "models": ["f"]}
        check_reading(text, reading)
        for key, other in (("layout", "other"), ("certify", ["other"])):
            with self.assertRaisesRegex(ValueError, f"different {key} line"):
                check_reading(text, {**reading, key: other})
        with self.assertRaisesRegex(ValueError, "2 certify lines instead of 1"):
            check_reading(text, {**reading, "certify": reading["certify"] * 2})

    TWO = ("layout Demo from image using AAPCS64\ndef f (x : U) := x\n"
           "certify Demo.a (x : U @ x0) returns x0 frame 0 keeps abi\n  models f{0}\n"
           "def g (x : U) := f x\n"
           "certify Demo.b (y : U32 @ x1) returns x0 frame 0 keeps abi\n  models g{0}\n")

    def test_several_declarations(self):
        text = self.TWO.format("")
        source, layout, names, arr = author(text, "Test", 1)
        self.assertEqual((layout, names, arr), ("Demo", ("a", "b"), False))
        # Each declaration gets its own tactic, and no line of the author moves.
        start = source.index("layout Demo")
        self.assertEqual(matrix.user_text.begin(text.encode(), source.encode(), "Test", 1), len(source[:start].encode()))
        shown = source[start:].splitlines()
        for ours, line in zip(text.splitlines(), shown):
            self.assertTrue(line.startswith(ours), line)
        self.assertIn("unfold Demo.a.scalarValue", shown[3])
        self.assertNotIn("Demo.b.", shown[3])
        self.assertNotIn("Demo.a.", "".join(shown[7:]))
        self.assertIn("generalize BitVec.setWidth 32 y = y", source)
        proved = self.TWO.format(" by\n    rfl")
        self.assertTrue(author(proved, "Test", 2)[0].endswith(proved))
        # The message names each function without a proof, wherever it stands.
        first = proved.replace(" by\n    rfl", "", 1)
        last = "".join(proved.rsplit(" by\n    rfl", 1))
        for bad, missing in ((text, "a, b"), (first, "a"), (last, "b")):
            with self.subTest(missing), self.assertRaisesRegex(ValueError, rf"Without one: {missing}\. Write"):
                author(bad, "Test", 2)
        for attempt, bad in ((2, text), (1, proved), (2, proved.replace("models g by", "models g"))):
            with self.subTest(attempt), self.assertRaises(ValueError):
                author(bad, "Test", attempt)
        with self.assertRaisesRegex(ValueError, "pass 1 ends at models NAME"):
            author(text + "def later := 0\n", "Test", 1)
        author(text + "-- a closing comment\n", "Test", 1)
        with self.assertRaisesRegex(ValueError, "duplicate certification of a"):
            author(text.replace("Demo.b", "Demo.a"), "Test", 1)
        search = "certify Demo.b (xs : roArray U @ x0 length x1) returns x0 frame 0 keeps abi\n  models g\n"
        with self.assertRaisesRegex(ValueError, "several certify lines are supported for"):
            author(text[:text.index("certify Demo.b")] + search, "Test", 1)

    def test_every_declaration_is_compared(self):
        text = self.TWO.format("")
        lines = ["certifyDemo.a(x:U@x0)returnsx0frame0keepsabi", "certifyDemo.b(y:U32@x1)returnsx0frame0keepsabi"]
        reading = {"layout": "layoutDemofromimageusingAAPCS64", "certify": lines, "models": ["f", "g"]}
        check_reading(text, reading)
        for bad in (lines[:1], lines[::-1], [lines[0], lines[1].replace("x1", "x2")]):
            with self.subTest(bad), self.assertRaises(ValueError):
                check_reading(text, {**reading, "certify": bad, "models": ["f", "g"][:len(bad)]})

    def test_overlap_proof_leaves_its_goal(self):
        """A bare `rfl` at the end fails with an error of its own, and the message had no goal to show."""
        text = ("abbrev U32 := BitVec 32\nlayout Demo from image using AAPCS64\n"
                "certify Demo.a (d : rwArray U32 @ x0 length x2) (s : roArray U32 @ x1 length x2) returns void "
                "overlap d s frame 0 keeps abi\n  models f\n")
        rendered = author(text, "Test", 1)[0]
        self.assertIn("rcases pair with ⟨v | j, i⟩ <;> (first | rfl | simp only [", rendered)
        self.assertTrue(rendered.rstrip().endswith("| skip)"), rendered[-200:])

    def test_active_run_is_untouched(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            co = root / "checkout"
            co.mkdir()
            old = os.getcwd()
            os.chdir(co)
            try:
                argv = ["matrix", "--head", "h", "--elf", "in.elf", "--author", "in.lean",
                        "--out", str(root / "evidence"), "--interrupted"]
                with Path("lakefile.toml").open("w") as owner, patch.object(sys, "argv", argv), \
                        patch.object(matrix, "inventory") as inventory, redirect_stdout(StringIO()) as said:
                    matrix.fcntl.flock(owner, matrix.fcntl.LOCK_EX)
                    self.assertEqual(main(), 1)
                    # The line on the old option comes behind the result, too.
                    first, *_, last = said.getvalue().rstrip("\n").split("\n")
                    self.assertNotIn("--interrupted", first)
                    self.assertTrue(last.startswith("--interrupted is no longer needed"), last)
                    inventory.assert_not_called()
                    self.assertIn("another matrix run", (root / "evidence/result.json").read_text())
            finally:
                os.chdir(old)

    def test_interrupted_run(self):
        with TemporaryDirectory() as tmp:
            base = Path(tmp).resolve()
            folder, out = base / "MatrixTest", base / "out"
            out.mkdir()
            (folder / "Gen").mkdir(parents=True)
            source = folder / "Gen/Image.lean"
            source.write_text("old")
            with patch.object(matrix.subprocess, "check_output", return_value=b"tracked"):
                with self.assertRaisesRegex(ValueError, "tracked"):
                    matrix.prepare_folder(folder, out)
            with patch.object(matrix.subprocess, "check_output", return_value=b""):
                other = folder / "notes"
                other.write_text("keep")
                with self.assertRaisesRegex(ValueError, "unexpected"):
                    matrix.prepare_folder(folder, out)
                other.unlink()
                link = folder / "Author.lean"
                link.symlink_to(source)
                with self.assertRaisesRegex(ValueError, "unexpected"):
                    matrix.prepare_folder(folder, out)
                link.unlink()
                matrix.prepare_folder(folder, out)
                self.assertEqual(list(folder.iterdir()), [])
                self.assertEqual((out / "interrupted/Gen/Image.lean").read_text(), "old")

    def test_declared_shapes(self):
        bound = ["Bound.length", 2]
        for header, shape in (
                ("(d : woArray U8 @ x0 length x2) (s : roArray U8 @ x1 length x2) returns ptr d @ x0 "
                 "disjoint d s", [[["Arg.wo", 8, 0, bound], ["Arg.ro", 8, 1, bound]],
                                  ["Result.ptr", 0, 0], ["Alias.disjoint", 0, 1]]),
                ("(d : woArray U8 @ x0 length x2) (v : U8 @ x1) returns ptr d @ x0",
                 [[["Arg.wo", 8, 0, bound], ["Arg.scalar", 8, 1]], ["Result.ptr", 0, 0]]),
                ("(d : rwArray U32 @ x0 length x2) (s : roArray U32 @ x1 length x2) returns void "
                 "overlap d s", [[["Arg.rw", 32, 0, bound], ["Arg.ro", 32, 1, bound]],
                                 ["Result.void"], ["Relation.overlap", 0, 1]]),
                ("(d : rwArray U32 @ x3 fixed 4) returns void",
                 [[["Arg.rw", 32, 3, ["Bound.fixed", 4]]], ["Result.void"], ["Relation.single"]])):
            text = ("layout Demo from image using AAPCS64\n"
                    f"certify Demo.a {header} frame 0 keeps abi\n  models f\n")
            with self.subTest(header):
                kind = write_spec.form(text)
                abi = write_spec.interfaces(text, kind)[1]["a"]
                args, result, *relation = shape
                if kind == "map":
                    name, relation = "MapShape.mk", [["list", "Alias", *relation]]
                else:
                    name = "WriteShape.mk"
                self.assertEqual(declared_shape(abi), [name, ["list", "Arg", *args], result, *relation, 0])
                line = "".join(f"certify Demo.a {header} frame 0 keeps abi".split())
                check_reading(text, {"layout": "layoutDemofromimageusingAAPCS64", "certify": [line], "models": ["f"]})
                with self.assertRaises(ValueError):
                    check_reading(text, {"layout": "layoutDemofromimageusingAAPCS64",
                                         "certify": [line.replace("x2", "x4").replace("x3", "x4")],
                                         "models": ["f"]})
        scalar = "layout Demo from image using AAPCS64\ncertify Demo.a (x : U @ x2) {}returns x1 frame 0 keeps abi\n  models f\n"
        for more, shape in (("", ["BoundShape.mk", False, 2, ["none"], 1, 0]),
                            ("(y : U @ x0) ", ["MultiShape.mk", ["list", "Nat", 2, 0], 1, 0])):
            abi = typed_spec.interfaces(scalar.format(more), strict=True)[1]["a"]
            self.assertEqual(declared_shape(abi), shape)

    def test_late_failure_keeps_no_certificate(self):
        def passed(elf, user, attempt, out, ns, folder, result, by_hand):
            self.assertIs(by_hand, False)  # Only on request.
            (out / "acceptance.log").write_text('{"theorem":"Demo.a.certified"}')
            result.update(status="pass", stage="complete", accepted={"theorem": "Demo.a.certified"}, proofs=[], author="same")
        for changed in (False, True):
            with self.subTest(changed=changed), TemporaryDirectory() as tmp:
                root = Path(tmp)
                (root / "in.lean").write_text("text")
                (root / "in.elf").write_bytes(b"")
                (root / "co/CertiFFI/Programs").mkdir(parents=True)
                (root / "co/lakefile.toml").write_text("")
                states = [dict(head="h", tracked_status="", author="a", elf="e", n=n) for n in (0, int(changed))]
                argv = ["matrix", "--head", "h", "--elf", str(root/"in.elf"),
                        "--author", str(root/"in.lean"), "--out", str(root/"out")]
                before = os.getcwd()
                os.chdir(root / "co")
                try:
                    with patch.object(matrix, "inventory", side_effect=states), \
                            patch.object(matrix, "run_case", passed), \
                            patch.object(matrix, "summary", return_value=""), \
                            patch.object(matrix.user_text, "files", return_value="same") as compared, \
                            patch.object(sys, "argv", argv), redirect_stdout(StringIO()):
                        self.assertEqual(main(), int(changed))
                    # The path is the one of the command line.
                    self.assertEqual(str(compared.call_args[0][0]), argv[argv.index("--author") + 1])
                finally:
                    os.chdir(before)
                self.assertEqual("certified" in (root/"out/result.json").read_text(), not changed)
                self.assertEqual((root/"out/acceptance.log").exists(), not changed)


class PointerTests(unittest.TestCase):
    """M1: a plain 64-bit argument may be a pointer in the source."""

    def text(self, *lines):
        return matrix.pointers({"accepted": {"interface": list(lines), "certificates": [{}] * len(lines)}})

    def test_one_several_and_none(self):
        end = " is a pointer in your function, this pass is about the address, not about what is stored there.\n"
        self.assertEqual(self.text("certifyDemo.inc(x:U@x0)returnsx0frame0keepsabi"), "If `x`" + end)
        self.assertEqual(self.text("certifyDemo.f(a:W@x0)(b:BitVec64@x1)returnsx0"), "If one of `a` and `b`" + end)
        self.assertEqual(self.text("certifyDemo.f(a:U@x0)(b:U@x1)(c:(BitVec64)@x2)returnsx0"),
                         "If one of `a`, `b` and `c`" + end)
        self.assertEqual(self.text("certifyDemo.f(a:U32@x0)(b:BitVec8@x1)returnsx0"), "")
        self.assertEqual(self.text("certifyDemo.f(a:roArrayU@x0lengthx1)returnsx0"), "")
        self.assertEqual(self.text("certifyDemo.f(a:roArrayU@x0lengthx1)(k:U@x2)returnsx0"), "If `k`" + end)

    def test_several_functions(self):
        self.assertEqual(self.text("certifyDemo.f(x:U@x0)returnsx0", "certifyDemo.g(y:U32@x0)returnsx0"),
                         "For `f`: If `x` is a pointer in your function, this pass is about the address, not about "
                         "what is stored there.\n")


class HelperTests(unittest.TestCase):
    """Row 67: Lean's print of a `where` helper is not shown, and the message says so."""

    def test_named_once(self):
        f = dict(name="f", written="f", text="def f (x : U) : U := step x\nwhere step (x : U) : U := x + 3",
                 printed="fun (x : U) => (f.step x)", type=False, helpers=["f.step"])
        part = dict(layout="", certify="certify Demo.f (x : U @ x0) returns x0 frame 0 keeps abi\n  models f",
                    definitions=[f], letters=[], unused=[])
        line = "The helper `f.step` is shown only as you wrote it, not with the brackets as Lean reads them.\n"
        text = matrix.shown([part, part], "ASKED\n")
        self.assertEqual(text.count(line), 1)
        self.assertLess(text.index("    f := fun"), text.index(line))
        self.assertLess(text.index(line), text.index("ASKED"))
        self.assertNotIn("The helper", matrix.shown([part | dict(definitions=[f | dict(helpers=[])])], ""))


class ShiftTests(unittest.TestCase):
    """M8: a shift by a number that the code gets at run time."""

    def test_which_words(self):
        for word in (0x9AC22020, 0x1AC22020, 0x9AC22420, 0x1AC22820):  # lslv x, lslv w, lsrv x, asrv w
            self.assertTrue(matrix.shifts_at_run_time([0xD503201F, word]), hex(word))
        for word in (0x9AC22C20, 0x9AC20820, 0xD37DF000, 0xD65F03C0):  # rorv, udiv, lsl #3 (ubfm), ret
            self.assertFalse(matrix.shifts_at_run_time([word]), hex(word))

    def test_in_the_message(self):
        report = dict(stage="complete", status="pass", abi="scalar", accepted={
            "certificates": [{"theorem": "Demo.f.certified", "model": "f"}], "claims": ["f: Scalar"]})
        self.assertNotIn(matrix.SHIFTS, matrix.summary(report))
        text = matrix.summary(report | dict(shifts=True))
        self.assertEqual(text.count(matrix.SHIFTS), 1)
        self.assertLess(text.index(matrix.DEPENDS), text.index(matrix.SHIFTS))
        self.assertLess(text.index(matrix.SHIFTS), text.index(matrix.TIME))


class SameLengthTests(unittest.TestCase):
    """M3 and R1 0c8c: every search with two arrays names their equal length, also with `sameLength`."""

    def text(self, line):
        return matrix.same_length({"accepted": {"interface": [line], "certificates": [{}]}})

    def test_every_form_of_two_arrays(self):
        named = (" `a` and `b` must both have the number of elements in X2. If your function gets a length of its own "
                 "for each, this pass does not compare them.")
        for line, want in [
                ("certifyDemo.f(a:roArrayU32@x0lengthx2)(b:roArrayU32@x1lengthx2)returnsx0", named),
                ("certifyDemo.f(a:roArrayU32@x0lengthx2)(b:roArrayU32@x1sameLengtha)returnsx0", named),
                ("certifyDemo.equal(a:roArrayU32@x0endAtx1)(b:roArrayU32@x2sameLengtha)returnsx0", matrix.SAME),
                ("certifyDemo.f(a:roArrayU32@x0lengthx2)(b:roArrayU32@x1lengthx3)returnsx0", matrix.SAME),
                ("certifyDemo.f(a:roArrayU32@x0lengthx1)(k:U32@x2)returnsx0", "")]:
            with self.subTest(line=line):
                self.assertEqual(self.text(line), want)


class LowAddressTests(unittest.TestCase):
    """Row 25: code below 0x8000 can't run under Linux on the GB10, so no pass speaks of it."""

    def test_words(self):
        self.assertEqual(matrix.low_address("f", 0x1000), "`f` lies at address 0x1000 in the program file. Linux on our "
                         "GB10 doesn't let an ordinary program use addresses below 0x8000, so the function can't run "
                         "there. Link the program at the normal address of your linker")
        self.assertEqual(matrix.LOWEST, 32768)


class PieceTests(unittest.TestCase):
    """D4010/D4016 (R3 bb4e): the hint on `<` looks at the comparison itself, not at the whole line."""

    def test_pieces(self):
        hinted = "`<` on words means unsigned numbers"
        for body in (
                # R3's binary search (srt): fuel stands behind the comparison.
                "def steps (xs : List U32) (k : U32) (lo hi : Nat) : Nat → Nat\n  | 0 => lo\n"
                "  | fuel + 1 => if xs[lo]?.getD 0 < k then steps xs k (lo + 1) hi fuel else lo",
                "def f (i n : U) (xs : List U) : U := if i < n ∧ xs.length > 0 then 1 else 0",
                "def blocks (len blocksize : U) : U := if len.toNat > 9 then 0 else if len < blocksize then 1 else 2",
                "def pay (balance price : U) : Bool := balance.toNat ≥ 1 && price < balance",
                "def fee (size rate floor : U) : U := if size * rate < floor then floor else size * rate"):
            with self.subTest(body):
                self.assertIn(hinted, matrix.unsigned(body))
        for body in (
                "def f (lo hi : Nat) (x : U) : U := if lo < hi then x else 0",
                "def g (xs : List U) (i : Nat) : U := if i < xs.length then 1 else 0",
                "def h (x : U) : U := if x.toNat < 5 then 1 else 0",
                "def k (x : U) : Nat → U\n  | 0 => x\n  | fuel + 1 => if fuel < 3 then x else k x fuel"):
            with self.subTest(body):
                self.assertNotIn(hinted, matrix.unsigned(body))
        # A number with the type Nat is no name: the comparison is still on words.
        self.assertIn("`<` on words", matrix.unsigned("def claim (x : U8) : U := if x < ((256 : Nat) : U8) then 0 else 1"))


class HighRegisterTests(unittest.TestCase):
    """Row 68: C passes nothing in X8 to X17."""

    def text(self, *lines):
        return matrix.high_registers({"accepted": {"interface": list(lines), "certificates": [{}] * len(lines)}})

    def test_words(self):
        end = " there: it uses X0 to X7. So if C calls this function, this pass does not say which result it gets for its arguments.\n"
        self.assertEqual(self.text("certifyDemo.f(x:U@x9)returnsx0frame0keepsabi"),
                         "WARNING: The certify line reads `x` from X9. A call from C passes no argument" + end)
        self.assertEqual(self.text("certifyDemo.f(x:U@x9)(y:(BitVec64)@x10)returnsx0"),
                         "WARNING: The certify line reads `x` from X9 and `y` from X10. A call from C passes no arguments" + end)
        self.assertEqual(self.text("certifyDemo.f(a:roArrayU@x0lengthx8)returnsx0"),
                         "WARNING: The certify line reads the length of `a` from X8. A call from C passes no argument" + end)
        self.assertEqual(self.text("certifyDemo.f(a:roArrayU@x0endAtx1)(k:U32@x7)returnsx0", "certifyDemo.g(x:U@x18)returnsx0"), "")
        self.assertEqual(self.text("certifyDemo.f(x:U@x0)returnsx0", "certifyDemo.g(x:U@x17)returnsx0"),
                         "WARNING: For `g`: the certify line reads `x` from X17. A call from C passes no argument" + end)

    def test_above_the_claim(self):
        report = dict(stage="complete", status="pass", abi="scalar", accepted={
            "certificates": [{"theorem": "Demo.f.certified", "model": "f"}], "claims": ["f: Scalar"],
            "interface": ["certifyDemo.f(x:U@x9)returnsx0frame0keepsabi"]})
        text = matrix.summary(report)
        self.assertIn("WARNING: The certify line reads `x` from X9.", text)
        self.assertLess(text.index("WARNING: The certify line"), text.index("The tool does not check that this model"))


class SignTests(unittest.TestCase):
    """Row 52: the sign of a wrapped difference (R3 7a54)."""

    def test_words(self):
        text = ("abbrev U32 := BitVec 32\n-- a comment with (x - y).toInt < 0\n"
                "def f (x y : U32) : U32 := if (x - y).toInt < 0 then 1 else 0\n"
                "def g (x y : BitVec 8) : Bool := 0 ≤ (x - y).toInt\n"
                "def h (t : U) (u : U) : Bool := (t.amount - u).toInt < 0\n"
                "theorem k (x y : U) : (x - y).toInt < 0 := sorry\n")
        self.assertEqual(matrix.sign_notes(text), [
            "NOTE  `(x - y).toInt < 0` in f, line 3 of the author file, looks at the sign of the wrapped difference. If the difference does "
            "not fit, this is not the same as \"x is less than y\": for x = -2147483648 and y = 1 it is false. This pass is "
            "about the model with that meaning. If you meant the comparison of two signed numbers, write `x.toInt < "
            "y.toInt` and run the tool again.",
            "NOTE  `0 ≤ (x - y).toInt` in g, line 4 of the author file, looks at the sign of the wrapped difference. If the difference does "
            "not fit, this is not the same as \"x is not less than y\": for x = -128 and y = 1 it is true. This pass is "
            "about the model with that meaning. If you meant the comparison of two signed numbers, write `y.toInt ≤ "
            "x.toInt` and run the tool again.",
            "NOTE  `(t.amount - u).toInt < 0` in h, line 5 of the author file, looks at the sign of the wrapped difference. If the difference "
            "does not fit, this is not the same as \"t.amount is less than u\". This pass is about the model with that "
            "meaning. If you meant the comparison of two signed numbers, compare them directly with `toInt` on both "
            "sides and run the tool again."])
        # R3 1bf7: a written number without .toInt, if it fits the type; else the general form.
        def advice(body):
            return re.search(r"two signed numbers, (.*) and run", matrix.sign_notes(body)[0])[1]
        self.assertEqual(advice("def f (x : U32) : Bool := (x - 100).toInt < 0"), "write `x.toInt < 100`")
        self.assertEqual(advice("def f (x : U32) : Bool := 0 ≤ (x - 0x10).toInt"), "write `0x10 ≤ x.toInt`")
        self.assertNotIn("for x =", matrix.sign_notes("def f (x : U32) : Bool := (x - 100).toInt < 0")[0])
        self.assertEqual(advice("def f (x : U32) : Bool := (5 - x).toInt < 0"), "write `5 < x.toInt`")
        for body in ("def f (x : U8) : Bool := (x - 200).toInt < 0", "def f (x : Nat) : Bool := (x - 100).toInt < 0",
                     "def f (x : U32) : Bool := (x - 100#32).toInt < 0"):
            self.assertEqual(advice(body), "compare them directly with `toInt` on both sides", body)
        for other in ("(x - y).slt 0", "0 > (x - y).toInt", "(x - y).toInt >= 0"):
            self.assertEqual(len(matrix.sign_notes(f"def f (x y : U) : Bool := {other}")), 1, other)
        # The other direction: `(x - y).toInt > 0` for "x is above y", which is wrong for x = 1 and the smallest y.
        for body, meant, example, advised in (
                ("(x - y).toInt > 0", "y is less than x", "false", "y.toInt < x.toInt"),
                ("0 < (x - y).toInt", "y is less than x", "false", "y.toInt < x.toInt"),
                ("(x - y).toInt ≤ 0", "y is not less than x", "true", "x.toInt ≤ y.toInt"),
                ("0 >= (x - y).toInt", "y is not less than x", "true", "x.toInt ≤ y.toInt"),
                ("(x - y).sle 0", "y is not less than x", "true", "x.toInt ≤ y.toInt")):
            note, = matrix.sign_notes(f"def f (x y : U32) : Bool := {body}")
            self.assertIn(f"NOTE  `{body}` in f", note)
            self.assertIn(f'not the same as "{meant}": for y = -2147483648 and x = 1 it is {example}.', note)
            self.assertIn(f"write `{advised}` and run", note)
        # "+/-1" in a line comment opens no block comment.
        text = "--| tolerates +/-1\ndef f (x y : U32) : Bool := (x - y).toInt < 0\n/- end -/\n"
        self.assertEqual(len(matrix.sign_notes(text)), 1)
        self.assertIn("`<` on words means", matrix.unsigned(text.replace("(x - y).toInt < 0", "x < y")))
        for none in ("x.toInt < y.toInt", "(x - y).toInt < 5", "(x - y).toInt > 5", "(x - y).toNat < 0", "(x + y).toInt < 0"):
            self.assertEqual(matrix.sign_notes(f"def f (x y : U) : Bool := {none}"), [], none)

    def test_division_of_integers(self):
        """D4066: `/` and `%` on `toInt` round otherwise than in C. A name that `let` binds to `toInt` counts, too."""
        head = "def f (a b : U32) : U32 := "
        for body in ("BitVec.ofInt 32 (a.toInt / 10)", "BitVec.ofInt 32 ((a.toInt + 5) % 10)", "BitVec.ofInt 32 ((a + 1).toInt % 7)",
                     "let s := (a + 4).toInt; BitVec.ofInt 32 (s / 8)", "\n  let s := a.toInt -- x\n  BitVec.ofInt 32 (s / 8)"):
            self.assertTrue(matrix.divides_integers(head + body), body)
            self.assertNotIn("`/` on", matrix.unsigned(head + body))
            self.assertNotIn("`/` means", matrix.unsigned(head + body))
        for body in ("a / 10", "a.sdiv 10", "BitVec.ofInt 32 (a.toInt.tdiv 10)", "BitVec.ofNat 32 (a.toNat / 10)",
                     "BitVec.ofNat 32 (a.toInt.toNat / 10)", "let s := a.toInt; let s := a; s / 8", "if a.toInt < 5 then b / 10 else b"):
            self.assertFalse(matrix.divides_integers(head + body), body)
        self.assertIn("`/` on words means unsigned", matrix.unsigned(head + "a / 10"))

    def test_under_notes(self):
        report = dict(stage="complete", status="pass", abi="scalar", signs=["NOTE  `(x - y).toInt < 0` in f, line 3 of the author file, looks"],
                      accepted={"certificates": [{"theorem": "Demo.f.certified", "model": "f"}], "claims": ["f: Scalar"]})
        self.assertIn("\nNOTES. `(x - y).toInt < 0` in f, line 3 of the author file, looks\n" + matrix.TIME, matrix.summary(report))
        found = {"ran": True, "inputs": 4000, "places": [], "quiet": [], "skipped": []}
        text = matrix.summary(report | {"wraps": found})
        self.assertLess(text.index("NOTES. No wrapping found"), text.index("NOTE  `(x - y).toInt < 0`"))


class RenamedTests(unittest.TestCase):
    """Row 23: names that differ at the same place, among arguments of one type."""

    def test_arguments_without_a_name(self):
        """N2, in the final words. `_` stands for every name that the author did not write."""
        two = "certifyDemo.f(a:roStructRect@x0)(b:roStructRect@x1)returnsU32@x0frame0keepsabi"
        note = matrix.unnamed("overhangModel", two, ["_", "_"])
        self.assertEqual(note, "NOTE  The tool cannot compare the names of the arguments with the certify line, because "
                         "`overhangModel` takes them by cases or gives them no names. Its first argument gets `a` (X0) of the certify line, its second gets "
                         "`b` (X1). Check that the model means them in this order.\n")
        three = "certify Demo.f (a : U @ x0) (b : U @ x1) (c : U @ x2) returns x0"
        self.assertIn(" its second gets `b` (X1), its third gets `c` (X2). ", matrix.unnamed("m", three, ["_"] * 3))
        self.assertIn(" Its first argument gets `a` (X0) of the certify line, its third gets `c` (X2). ", matrix.unnamed("m", three, ["_", "b", "_"]))
        for line, names in ((three, ["a", "_", "c"]), (three, ["a", "b", "c"]),
                            ("certify Demo.f (x : U @ x0) (k : U32 @ x1) returns x0", ["_", "_"])):
            self.assertEqual(matrix.unnamed("m", line, names), "", names)
        # Lean's names were `x` and gave a false warning on the order.
        line = "certify Demo.f (x : U @ x0) (n : U @ x1) returns x0"
        self.assertIsNone(matrix.reordered(line, ["_", "x"]))
        self.assertEqual(matrix.renamed("m", line, ["_", "_"]), "")
        for unused, said in ((["#2"], "WARNING: `f` never uses its second argument. Check that this is what you mean.\n"),
                             (["#2", "#3"], "WARNING: `f` never uses its second and third arguments. Check that this is what you mean.\n"),
                             (["#1", "#2", "#3"], "WARNING: `f` never uses its first, second and third arguments. Check that this is "
                              "what you mean.\n"),
                             (["a", "#2"], "WARNING: `f` never uses its argument `a`. Check that this is what you mean.\n"
                              "WARNING: `f` never uses its second argument. Check that this is what you mean.\n")):
            self.assertEqual(matrix.shown_warnings([dict(certify="certify f models f", letters=[], unused=unused)]), said)

    def test_calls_with_exchanged_names(self):
        call = {"in": "overhangModel", "line": 7, "text": "beyond a b", "callee": "beyond", "parameters": ["b", "a"],
                "arguments": ["a", "b"]}
        self.assertEqual(matrix.exchanged(call), "WARNING: in overhangModel, line 7 of the author file, you call `beyond a b`, but "
                         "`beyond` names its arguments b, a, in this order. So inside `beyond`, `b` is your `a` and `a` is your `b`. "
                         "Check that you mean this. The warning does not change the result of the check.\n")
        for names, given, found in ((["a", "b", "c"], ["b", "c", "a"], "`a` is your `b`, `b` is your `c` and `c` is your `a`"),
                                    (["_b", "_a"], ["a", "b"], "`_b` is your `a` and `_a` is your `b`"),
                                    (["a", "b"], ["b", ""], ""), (["a", "b"], ["b", "b"], ""), (["b", "a"], ["a", "c"], ""),
                                    # Fewer arguments than parameters.
                                    (["a", "b", "k"], ["b"], ""),
                                    (["a", "b"], ["a", "b"], ""), (["_", "b"], ["b", "_"], ""), (["a", "b", "k"], ["b", "a"], "`b` is your `a`")):
            said = matrix.exchanged({**call, "parameters": names, "arguments": given})
            self.assertTrue(found in said if found else not said, (names, given, said))

    def test_a_proof_by_hand_is_named_in_the_pass(self):
        """The words of D4255 and D4379. Without --by-hand none of them stands in the message."""
        report = dict(stage="complete", status="pass", abi="scalar", wraps={"ran": False}, accepted={
            "certificates": [{"theorem": "Demo.f.certified", "model": "f"}], "claims": ["f: compared"]})
        texts = [matrix.BY_HAND, matrix.NO_WRAPS, matrix.REPEATS]
        without, by_hand = matrix.passed(report), matrix.passed({**report, "by_hand": True})
        self.assertFalse([text for text in texts if text in without])
        places = [by_hand.index(text) for text in ("PASS  ", *texts, matrix.PLACES)]
        self.assertEqual(places, sorted(places))
        self.assertLess(by_hand.index("The tool does not check that"), by_hand.index(matrix.REPEATS))
        for text in texts:
            by_hand = by_hand.replace(text, "", 1)
        self.assertEqual(by_hand, without)

    def test_a_failure_of_a_hint_on_names_is_said(self):
        two = "certify Demo.f (a : U @ x0) (b : U @ x1) returns x0"
        call = {"in": "f", "line": 7, "text": "g a b", "callee": "g", "parameters": ["b", "a"], "arguments": ["a", "b"]}
        names = ["renamed", "unnamed", "exchanged", "rebound"]
        second = {"in": "f", "line": 7, "names": ["a", "b"]}
        ask = lambda calls=(call,), again=(second,): matrix.name_hints(
            ["f", "h"], [two, two], [["x", "y"], ["_", "_"]], calls, again)
        report = dict(stage="complete", status="pass", abi="scalar", accepted={
            "certificates": [{"theorem": "Demo.f.certified", "model": "f"}], "claims": ["f: compared"]})
        good = ask()
        self.assertEqual(([len(good[n]) for n in names], good["names_failed"]), ([1, 1, 1, 1], False))
        for broken in names:
            with self.subTest(broken), patch.object(matrix, broken, side_effect=KeyError("text")):
                self.assertEqual(ask(), {**good, broken: [], "names_failed": True})
        with patch.object(matrix, "renamed", side_effect=KeyError("text")), patch.object(matrix, "unnamed", side_effect=KeyError("text")):
            self.assertEqual(matrix.passed({**report, **ask()}).count("could not compare the names"), 1)
        # The checker gave no calls at all. An empty list is an answer.
        self.assertEqual(ask(None), {**good, "exchanged": [], "names_failed": True})
        self.assertEqual(ask(again=None), {**good, "rebound": [], "names_failed": True})
        self.assertFalse(ask([], [])["names_failed"])
        self.assertIn(good["rebound"][0], matrix.passed({**report, **good}))
        self.assertIn("WARNING: The tool could not compare the names of the arguments. Compare the order of the arguments in the "
                      "certify line, in the model and in every call yourself. This is a fault of the tool. Report it to the tool "
                      "owner. The warning does not change the result of the check.\n", matrix.passed({**report, "names_failed": True}))
        self.assertNotIn("could not compare the names", matrix.passed(report))

    def test_words_for_a_new_meaning(self):
        end = " The warning does not change the result of the check.\n"
        for found, said in (
                ({"in": "overhangModel", "line": 7, "names": ["a"]}, "WARNING: in overhangModel, line 7 of the author file, a `let` or a `fun` "
                 "gives the name `a` a new meaning. From there on `a` is not the argument `a` of `overhangModel`. Read the rest of the "
                 "model with the new meaning."),
                ({"in": "overhangModel", "names": ["a", "b"]}, "WARNING: in overhangModel, a `let` or a `fun` gives the names `a` and `b` new "
                 "meanings. From there on they are not the arguments `a` and `b` of `overhangModel`. Read the rest of the model with the "
                 "new meanings.")):
            with self.subTest(found):
                self.assertEqual(matrix.rebound(found), said + end)

    def test_words(self):
        line = "certify Demo.copy (src : U @ x0) (n : U @ x1) returns x0 frame 0 keeps abi"
        self.assertEqual(matrix.renamed("copyModel", line, ["count", "base"]),
                         "The certify line and `copyModel` use different names: `src` (X0) is `count`, `n` (X1) is `base`. "
                         "The tool goes by their order, not by their names. Check that each pair means the same.\n")
        self.assertEqual(matrix.renamed("m", line, ["src", "len"]),
                         "The certify line and `m` use different names: `n` (X1) is `len`. The tool goes by their order, "
                         "not by their names. Check that they mean the same.\n")
        arrays = "certify Demo.f (a : roArray U32 @ x0 length x2) (b : roArray U32 @ x1 length x2) returns x0"
        self.assertEqual(matrix.renamed("m", arrays, ["xs", "b"]),
                         "The certify line and `m` use different names: `a` is `xs`. The tool goes by their order, not by "
                         "their names. Check that they mean the same.\n")
        # One argument of each type, the same names, also with an underscore, or the bare `_`: nothing.
        self.assertEqual(matrix.renamed("m", "certify Demo.f (x : U @ x0) (k : U32 @ x1) returns x0", ["a", "b"]), "")
        self.assertEqual(matrix.renamed("m", line, ["src", "n"]), "")
        for names in (["_src", "n"], ["_src", "_n"], ["_", "n"], ["_", "_"]):
            self.assertEqual(matrix.renamed("m", line, names), "", names)
        self.assertEqual(matrix.renamed("m", line.replace("(n ", "(_n "), ["src", "n"]), "")
        # D4143: `_x` is a name.
        self.assertIn("different names: `src` (X0) is `_x`. ", matrix.renamed("m", line, ["_x", "n"]))
        self.assertIn("different names: `src` (X0) is `_a`, `n` (X1) is `_b`. ", matrix.renamed("m", line, ["_a", "_b"]))
        self.assertIn("different names: `src` (X0) is `_n`. ", matrix.renamed("m", line, ["_n", "n"]))

    def test_in_the_message(self):
        report = dict(stage="complete", status="pass", abi="scalar", renamed=["The certify line and `m` use x.\n"],
                      accepted={"certificates": [{"theorem": "Demo.f.certified", "model": "f"}], "claims": ["f: Scalar"]})
        text = matrix.summary(report)
        self.assertIn("\nWARNING: The certify line and `m` use x.\n", text)
        self.assertLess(text.index("WARNING: The certify line and"), text.index("The tool does not check that this model"))


class WarningPlaceTests(unittest.TestCase):
    """R3 1bf7: every warning about the names and arguments stands above the recorded request and the claim."""

    def test_order(self):
        part = dict(layout="", certify="certify Demo.f (x : U @ x9) returns x0 frame 0 keeps abi\n  models f",
                    unused=["x"], letters=["`ο` has the letter ο (U+03BF)"], definitions=[
                        dict(name="f", written="f", type=False, text="def f (x : U) : U := 0", printed=None)])
        report = dict(stage="complete", status="pass", abi="scalar", shown=[part],
                      reordered=[("f", ["a", "b"], ["b", "a"])], unsure=["unsure"], renamed=["The certify line and x.\n"],
                      request={"status": "found", "checked": False, "text": "Return 0."},
                      files=dict(elf="f.elf", elf_sha256="a" * 64, author="f.lean", author_sha256="b" * 64, head="c" * 40,
                                 local=False), addresses={"f": 0x8000},
                      accepted={"certificates": [{"theorem": "Demo.f.certified", "model": "f"}], "claims": ["f: Scalar"],
                                "interface": ["certifyDemo.f(x:U@x9)returnsx0frame0keepsabi"]})
        text = matrix.summary(report)
        places = [text.index(s) for s in ("CertiFFI commit", "WARNING: The certify line reads", "WARNING: the header passes",
                                          "WARNING: unsure", "WARNING: The certify line and x", "WARNING: The name",
                                          "never uses its argument", "REQUEST, as it stands", "YOUR CLAIM AND YOUR MODEL",
                                          "WARNING: for `f` you see only your own text", matrix.DEPENDS)]
        self.assertEqual(places, sorted(places))


class NarrowerTests(unittest.TestCase):
    """R1 a747: the line on short return types (row 61) stands in the pass message."""

    def test_in_the_message(self):
        report = dict(stage="complete", status="pass", abi="scalar", accepted={
            "certificates": [{"theorem": "Demo.f.certified", "model": "f"}], "claims": ["f: Scalar"],
            "interface": ["certifyDemo.f(x:U@x0)returnsx0frame0keepsabi"]})
        line = result_regs.narrower(report)
        self.assertIn("for `uint8_t`, a certified 300 is 44", line)
        text = matrix.summary(report)
        self.assertEqual(text.count(line), 1)
        self.assertLess(text.index(result_regs.lines(report)), text.index(line))


class LongTextTests(unittest.TestCase):
    """R3 c08a: over 60 lines the message still says which definition is the model."""

    def test_model_named(self):
        part = dict(layout="", certify="certify Demo.f (x : U @ x0) returns x0 frame 0 keeps abi\n  models f", unused=[],
                    letters=[], definitions=[dict(name="g", written="g", type=False, text="def g :=\n" * 60, printed=None)])
        self.assertIn("YOUR CLAIM AND YOUR MODEL, as they stand in the author file, without the comments before and after "
                      "each definition (a `/-- -/` comment stays):\nModel: f, as defined in the author "
                      "file.\n    g\n", matrix.shown([part], ""))
        other = dict(part, certify=part["certify"].replace("models f", "models h"))
        self.assertIn("Models in the same order: f, h, as defined in the author file.", matrix.shown([part, other], ""))
        self.assertNotIn("Model: f", matrix.shown([dict(part, definitions=[])], ""))


class NotAskedTests(unittest.TestCase):
    """D4041: the line stands directly after the line on interruptions and before the virtual machine, in every form."""

    def test_every_form(self):
        def report(names):
            return dict(stage="complete", status="pass", abi="scalar", accepted={
                "certificates": [{"theorem": f"Demo.{n}.certified", "model": n} for n in names],
                "claims": [f"{n}: Scalar" for n in names]})
        gap = dict(function="g", word=0, instruction="0xf81f0ffe, strPre", reason="no retry proof for this instruction")
        one, two = report("f"), report("fg")
        forms = [one, {**one, "calls": True}, {**one, "interrupted": dict(symbols=["f"], missing={})},
                 {**one, "interrupted": dict(symbols=[], missing={"f": gap})}, two,
                 {**two, "interrupted": dict(symbols=["f"], missing={"g": gap})}]
        for form in forms:
            lines = summary(form).split("\n")
            at = lines.index(matrix.not_asked(form))
            self.assertTrue(lines[at - 1].endswith(("found in your function.", "below.", "RESULT FOR INTERRUPTED RUNS.")), lines[at - 1])
            self.assertTrue(lines[at + 1].startswith("This pass does not cover a program in a virtual machine"))
            self.assertEqual(1, summary(form).count(matrix.not_asked(form)))
        self.assertEqual("The tool does not check that your models, `f` and `g`, are what was asked for.", matrix.not_asked(two))
        self.assertEqual("The tool does not check that your models, `f`, `g` and `h`, are what was asked for.",
                         matrix.not_asked(report("fgh")))
        same = report("fg")
        same["accepted"]["certificates"][1]["model"] = "f"  # Two functions, one model: it is named once.
        self.assertEqual("The tool does not check that your model, `f`, is what was asked for.", matrix.not_asked(same))


class SameTypeTests(unittest.TestCase):
    def test_types_written_differently(self):
        """LL-4: two arguments can be swapped, too, if their types are only written differently."""
        for line, names in (("(dst : U @ x0) (src : BitVec 64 @ x1)", ("s", "d")),
                            ("(a : U32 @ x0) (b : BitVec 32 @ x1)", ("x", "y")), ("(a : U @ x0) (b : W @ x1)", ("x", "y")),
                            ("(a : I32 @ x0) (b : U32 @ x1)", ("x", "y")), ("(a : U @ x0) (b : (BitVec 64) @ x1)", ("x", "y")),
                            ("(buf : rwArray U8 @ x0 length x1) (key : roArray U8 @ x2 length x3)", ("k", "b"))):
            self.assertIn("use different names", matrix.renamed("f", f"certify Demo.f {line}", names), line)
            # As Lean gives it.
            bare = re.sub(r"\s+", "", f"certify Demo.f {line}")
            self.assertIn("use different names", matrix.renamed("f", bare, names), bare)
        for line, names in (("(a : U @ x0) (b : U32 @ x1)", ("x", "y")), ("(a : U @ x0) (b : BitVec 64 @ x1)", ("a", "b"))):
            for text in (f"certify Demo.f {line}", re.sub(r"\s+", "", f"certify Demo.f {line}")):
                self.assertEqual(matrix.renamed("f", text, names), "", text)


class OwnLineTests(unittest.TestCase):
    """Row 65 (R3 row65.txt, D4044): the author's own line for a cut number and for an argument minus a number."""

    HEAD = "abbrev U := BitVec 64\nabbrev U32 := BitVec 32\nlayout Demo from image using AAPCS64\n\n"

    def notes(self, body, places=()):
        return matrix.own_notes(matrix.own_lines(self.HEAD + body), places)

    def test_file_blocks(self):
        self.assertEqual(self.notes("def fileBlocks (bytes : U) : U32 := ((bytes + 511) / 512).setWidth 32\n"), [
            "NOTE  `((bytes + 511) / 512).setWidth 32` in fileBlocks, line 5 of the author file, keeps only the low 32 bits. A larger "
            "number is cut: 4294967296 becomes 0. The check on wrapping does not look at this. Check that it can't "
            "happen, or that it is meant."])

    def test_signs_inside_a_function(self):
        """W2-1: `length` beside a function does not hide the comparison of words inside it."""
        for body in ("(xs.filter (fun x => x < k)).length", "(xs.filter (· < k)).length = 0",
                     "if xs.findIdx (· < k) < xs.length then 1 else 0", "(xs.takeWhile (fun x => (x + 1) < k)).length"):
            self.assertIn("`<` on words means", matrix.unsigned(f"def f (xs : List U32) (k : U32) : Nat := {body}"), body)
        for body in ("(xs.filter (· == k)).length < 5", "(xs.filter (fun x => x.toNat < 5)).length", "(k.toNat) < 5"):
            self.assertNotIn("`<` on words", matrix.unsigned(f"def f (xs : List U32) (k : U32) : Nat := {body}"), body)

    def test_widening_is_quiet(self):
        self.assertEqual(self.notes("def f (x : U32) : U := x.setWidth 64\n"), [])
        self.assertEqual(self.notes("def f (x : U32) : U := BitVec.zeroExtend 64 x\n"), [])
        self.assertIn("keeps only the low 8 bits", self.notes("def f (x : U) : U := (x.truncate 8).setWidth 64\n")[0])
        # tester-e967, fan-attack, R3: these widen, too. Main said that a number is cut.
        for body in ("(a + b)", "(a * 3 + b)", "(~~~a &&& 0xff#32)", "(f a)", "(if a < b then a else b)", "d.amount",
                     "(xs.foldl f 0)", "(a.setWidth 64 * b.setWidth 64)"):
            self.assertEqual(self.notes(f"def mix (a b : U32) (d : T) : U := {body}.setWidth 64\n"), [], body)
        self.assertEqual(self.notes("def f (a b : U32) : U :=\n  let c := a + b\n  c.setWidth 64\n"), [])
        self.assertEqual(self.notes("def f (a b : U32) (k : BitVec 128) : U := (a + b).setWidth 64\n"), [])

    def test_longer(self):
        """Row 73: a signed number that setWidth makes longer. R3's words, 419b."""
        record = "layout Demo from image using AAPCS64\n  record T stride 8 [account : U32 @ 0, amount : I32 @ 4]\n"
        self.assertEqual(self.notes(record + "def f (xs : List T) : U := xs.foldl (fun s d => s + d.amount.setWidth 64) 0\n"), [
            "NOTE  `d.amount.setWidth 64` in f, line 7 of the author file, makes a longer word and fills it with 0 bits. If the number is signed "
            "and negative, its value changes: -1 becomes 4294967295. `signExtend` keeps the value. Check which one you mean."])
        self.assertIn("-1 becomes 255", self.notes("def f (x : U8) : U := if x.toInt < 0 then 0 else x.setWidth 64\n")[0])
        for body in ("(x : I32) : U := x.setWidth 64", "(x y : U32) : U := if x.slt y then 0 else y.setWidth 64"):
            self.assertIn("-1 becomes 4294967295", "".join(self.notes(f"def f {body}\n")), body)
        for body in ("(x y : U32) : U := if y.toInt < 0 then 0 else x.setWidth 64", "(x : U32) : U := x.setWidth 64",
                     "(x : I32) : U := x.signExtend 64"):
            self.assertEqual(self.notes(f"def f {body}\n"), [], body)
        self.assertEqual(self.notes(record + "def f (d : T) : U := d.account.setWidth 64\n"), [])

    def test_width_not_known(self):
        self.assertEqual(self.notes("def f (d : V) (k : U) : U32 := d.part.setWidth 32\n"), [
            "NOTE  `d.part.setWidth 32` in f, line 5 of the author file, gives a word of 32 bits. If the word before it has more bits, the upper "
            "ones are cut: 4294967296 becomes 0. If it has fewer, the new bits are 0, so a negative signed number does not keep "
            "its value; `signExtend` keeps it. The check on wrapping does not look at this. Check that it is what you mean."])

    def test_array_literal_and_arrow(self):
        """R1 5e41."""
        for body in ("(a b : U32) (i : U) : U := (#[a, b][i.toNat]!).setWidth 64", "(i : U) : U := (# [1, 2][i.toNat]!).setWidth 64"):
            self.assertEqual(self.notes(f"def f {body}\n"), [], body)
        self.assertIn("`x - 100` in f", "".join(self.notes("def f (x : U) : U := Id.run do let r ← pure (x - 100)\n")))

    def test_cut_is_kept(self):
        """R3 1429: these are cuts, or may be."""
        for body in ("(a b : U) : U := ((a.setWidth 128 * b.setWidth 128) >>> 64).setWidth 64",
                     "(a b : U) : U :=\n  let p := a.setWidth 128 * b.setWidth 128\n  (p >>> 64).setWidth 64",
                     "(a b : U) : U32 := (a + b).setWidth 32", "(a b : U32) : U32 := (a ++ b).setWidth 32",
                     "(a b : U32) : U32 := (a +++ b).setWidth 32", "(a b : U32) : U8 := (a + b).setWidth 8",
                     "(a b : U32) : U8 := (a * b).setWidth 8", "(a : U32) (b : U) : U32 := (f a b).setWidth 32",
                     "(a : U32) : U32 :=\n  let a := g a\n  (a + 1).setWidth 32", "(a : BitVec n) : U := (a + 1).setWidth 64",
                     "(a : U32) : U32 := (5#64 >>> a).setWidth 32", "(a b : U) : U := (a ++ b).setWidth 64",
                     # R1 7df1: a name bound again in another writing, and a width that is no plain number.
                     "(a : U32) (k : U) : U32 := (fun a ↦ (a + 1).setWidth 32) k",
                     "(a : U32) (k : U) : U32 :=\n  let (a, b) := (k, k)\n  (a + 1).setWidth 32",
                     "(d : T) : U := (d.x.setWidth 0x80).setWidth 64", "(d : T) : U := (d.x + 0#(128)).setWidth 64"):
            self.assertRegex("".join(self.notes(f"def f {body}\n")), "keeps only the low|gives a word of", body)

    def test_minus(self):
        self.assertEqual(self.notes("def f (x : U) : U := x - 100\n"), [
            "NOTE  `x - 100` in f, line 5 of the author file, wraps for every `x` below 100 if the numbers are unsigned: for x = 99 the "
            "result is 18446744073709551615. The check on wrapping does not report this. Check that it can't happen, "
            "or that it is meant."])
        self.assertIn("`x - 0x64#64` in f, line 5 of the author file, wraps for every `x` below 0x64#64 if the numbers are unsigned: for "
                      "x = 99 the result is 18446744073709551615.", self.notes("def f (x : U) : U := x - 0x64#64\n")[0])
        # Width not known: no example.
        self.assertIn("below 3 if the numbers are unsigned. The check",
                      self.notes("def f (x : Word) : Word := x - 3\n")[0])

    def test_where_the_wrap_check_speaks_only_its_note(self):
        body = "def f (x : U) : Bool := x - 100 < 50\n"
        self.assertEqual(len(self.notes(body)), 1)
        self.assertEqual(self.notes(body, [dict(model="f", line=5, text="x - 100 < 50")]), [])
        # R3 ff7f: another place on the same line silences neither a cut nor another difference.
        cut = "def f (a b : U) : U32 := (a * b).setWidth 32\n"
        self.assertEqual(len(self.notes(cut, [dict(model="f", line=5, text="a * b")])), 1)
        both = "def f (a b x : U) : U := a * b + (x - 100)\n"
        self.assertIn("`x - 100` in f, line 5", self.notes(both, [dict(model="f", line=5, text="a * b")])[0])

    def test_sign_of_a_difference_only_row_52(self):
        self.assertEqual(self.notes("def f (x : U) : U := if (x - 100).toInt < 0 then 1 else 0\n"), [])

    def test_marked(self):
        self.assertEqual(self.notes("def f (x : U) : U := x - 100 -- wraps on purpose\n"), [])
        self.assertEqual(self.notes("def f (x : U) : U := -- wraps on purpose\n  x.setWidth 8 + x - 1\n"), [])

    def test_not_an_argument_minus_a_number(self):
        for body in ("def f (x : U) : U := x - 0\n", "def f (n : Nat) : Nat := n - 1\n",
                     "def f (x : U) : Nat := x.toNat - 1\n", "def f (a x : U) : U := a + x - 1\n",
                     "def f (x : U) : U := x - 1 * 2\n", "def inc (x : U) : U := x + 1\n",
                     "def f (x y : U) : U := x - y\n"):
            self.assertEqual(self.notes(body), [], body)

    def test_r1_and_r3_at_4d7e6190(self):
        u8 = "abbrev U8 := BitVec 8\n"
        # R1 5537 no. 1: 300 and 256 do not fit in 8 bits.
        self.assertEqual(self.notes(u8 + "def f (x : U8) : U8 := x - 300\n"), [])
        self.assertEqual(self.notes(u8 + "def f (x : U8) : U8 := x - 256\n"), [])
        self.assertIn("for x = 254 the result is 255.", self.notes(u8 + "def f (x : U8) : U8 := x - 255\n")[0])
        # No. 2: the line before ends with an operator.
        self.assertEqual(self.notes("def f (x y : U) : U :=\n  y +\n  x - 1\n"), [])
        self.assertEqual(len(self.notes("def f (x y : U) : U :=\n  x - 1\n")), 1)
        # No. 3: bound again.
        self.assertEqual(self.notes("def f (x : U) : Nat :=\n  let x := x.toNat\n  (x - 1)\n"), [])
        self.assertEqual(self.notes("def f (x : U) : List Nat := [1, 2].map (fun x => x - 1)\n"), [])
        # R3 fdf0: `x - 10` is not named by a place `x - 100 < 50`.
        line = "def f (x : U) : Bool := (x - 10) + 1 < 2 && x - 100 < 50\n"
        self.assertEqual([n.split(",")[0] for n in self.notes(line, [dict(model="f", line=5, text="x - 100 < 50")])],
                         ["NOTE  `x - 10` in f"])

    def test_sign_note_with_a_leading_zero(self):
        # R1 5537: int(v, 0) raised on 010; it is ten, as in Lean.
        self.assertEqual(len(matrix.sign_notes(self.HEAD + "def f (x : U) : Bool := (x - 010).toInt < 0\n")), 1)

    def test_two_definitions_with_the_same_place(self):
        notes = self.notes("def f (x : U) : U := x - 1\ndef g (x : U) : U := x - 1\n")
        self.assertEqual([n.split(",")[0] for n in notes], ["NOTE  `x - 1` in f", "NOTE  `x - 1` in g"])

    def test_repeat_of_the_old_ways(self):
        """fan-attack ways3/A.md, 25 December."""
        for body in ("1 <<< a - 1", "1#32 <<< a - 1", "b &&& (1 <<< a - 1)", "b >>> a - 1"):
            self.assertEqual(self.notes(f"def f (a b : U32) : U32 := {body}\n"), [], body)
        # The author file says what U is.
        head = "abbrev U := BitVec 32\nabbrev W := BitVec 32\nlayout Demo from image using AAPCS64\n"
        own = lambda body: matrix.own_notes(matrix.own_lines(head + body))
        self.assertIn("for x = 99 the result is 4294967295.", own("def f (x : U) : U := x - 100\n")[0])
        self.assertEqual(own("def f (x : U) : U := x.setWidth 32\n"), [])
        self.assertIn("for x = -2147483648 and y = 1", matrix.sign_notes(head + "def f (x y : W) : Bool := (x - y).toInt < 0\n")[0])
        self.assertIn("`xs[0]!.setWidth 8`", self.notes("def f (xs : List U32) : U8 := xs[0]!.setWidth 8\n")[0])
        # Notes of one kind do not hide those of another.
        text = "\n".join(self.notes("def f (a b : U32) (n : U) : U32 :=\n  if a.slt 0 then 0 else\n  let p := a.setWidth 64 * "
                                    "a.setWidth 64\n  let q := p + a.setWidth 64 + a.setWidth 64\n  q.setWidth 32 + (b - 100)\n"))
        self.assertEqual(text.count("makes a longer word and fills"), 3)
        self.assertIn("`q.setWidth 32`", text)
        self.assertIn("`b - 100`", text)
        self.assertIn("There is 1 more place in f that makes a longer word.", text)
        # `record` as the name of an argument.
        code = self.HEAD + "def f (record : T) (fee : U32) : U32 :=\n  let paid :=\n    record.amount - fee\n  if paid.toInt < 0 then 0 else fee - 5\n"
        self.assertEqual(len(matrix.sign_notes(code)), 1)
        self.assertIn("toInt", matrix.unsigned(code))
        self.assertIn("`fee - 5`", matrix.own_notes(matrix.own_lines(code))[0])
        for body in ("(xs.filter (fun x => x.toInt < 0)).length / 2", "(xs.countP (fun x => x.toInt < 0)) / 2",
                     "(xs.countP (·.toInt < 0)) % 2", "(Int.natAbs a.toInt) / 2", "(Int.toNat (a.toInt - 1)) / 2"):
            self.assertFalse(matrix.divides_integers(self.HEAD + f"def f (xs : List U32) (a : U32) : Nat := {body}\n"), body)
        for body in ("a.toInt / 2", "(a.toInt + a.toInt) / 2", "(max a.toInt 0) / 2", "(xs.foldl (fun s x => s + x.toInt) 0 + a.toInt) / 2"):
            self.assertTrue(matrix.divides_integers(self.HEAD + f"def f (xs : List U32) (a : U32) : Int := {body}\n"), body)

    def test_at_most_three(self):
        notes = self.notes("def f (a b c d e : U) : U := (a - 1) + (b - 2) + (c - 3) + (d - 4) + (e - 5)\n")
        self.assertEqual(len(notes), 4)
        self.assertEqual(notes[-1], "There are 2 more differences of this kind in f.")
        self.assertEqual(self.notes("def f (a b c d : U) : U := (a - 1) + (b - 2) + (c - 3) + (d - 4)\n")[-1],
                         "There is 1 more difference of this kind in f.")

    def test_in_the_notes_after_the_wrapping_check(self):
        report = dict(own=matrix.own_lines(self.HEAD + "def f (x : U) : U := x - 100\n"),
                      wraps=dict(ran=True, places=[], inputs=40))
        text = matrix.notes(report)
        self.assertLess(text.index("No wrapping found"), text.index("NOTE  `x - 100` in f, line 5"))
        self.assertIn("It does not report every case: for example, not `x + 1` at the largest value", text)

    def test_never_a_verdict(self):
        # D4045: a leading zero is ten, as in Lean, and a broken place prints nothing instead of failing the pass.
        self.assertIn("below 010 if the numbers are unsigned: for x = 9 the", self.notes("def f (x : U) : U := x - 010\n")[0])
        self.assertEqual(matrix.notes(dict(own=[dict(kind="minus", model="f", line=1)])), "")


class CompiledTests(unittest.TestCase):
    """What accept.lean reads in the compiled definitions (`Meaning`) changes the notes, never the verdict."""
    HEAD = "abbrev U32 := BitVec 32\nlayout Demo from image using AAPCS64\n"

    def facts(self, **more):
        return dict(words=[], divides=False, rounds=False, tests=[], longer=[]) | more

    def test_words_for_searches_and_records(self):
        def said(*lines):
            return matrix.found_nothing(dict(accepted=dict(interface=lines)))
        search = "certifyDemo.f(a:roArrayU32@x0endAtx1)(k:U32@x2)returnsptra@x0{}frame0keepsabi"
        self.assertEqual(said(search.format("")),
                         "If nothing is found, the result is the address directly behind the array, not 0.\n")
        self.assertEqual(said(search.format("ornull")), "")
        self.assertEqual(said("certifyDemo.f(x:U@x0)returnsx0frame0keepsabi"), "")
        self.assertTrue(said("certifyDemo.g(x:U@x0)returnsx0frame0keepsabi", search.format("")).startswith("For `f`: if nothing"))
        self.assertEqual(matrix._more("longer", "f", 2), "There are 2 more places in f that make a longer word.")

    def test_a_goal_with_a_hole_shows_the_first_error(self):
        detail = ("error: M/Author.lean:8:36: failed to synthesize instance of type class\n  HShiftLeft Nat U32 ?m.3\n\n"
                  "Hint: more\nerror: M/Author.lean:9:0: unsolved goals\n⊢ a = sorry a n\n"
                  "error: M/Author.lean:12:4: declaration uses `sorry`")
        first = matrix.first_error(detail)
        self.assertEqual(first, "failed to synthesize instance of type class\n  HShiftLeft Nat U32 ?m.3")
        # Without a goal, but the comparison came to no end (measured with a real file).
        other = ("error: M/Author.lean:13:11: failed to synthesize instance of type class\n  HShiftRight U Nat Nat\n"
                 "error: M/Author.lean:28:4476: Tactic `simp` failed with a nested error:\n(deterministic) timeout\n"
                 "error: M/Author.lean:28:4482: declaration uses `sorry`")
        self.assertEqual(matrix.first_error(other), "failed to synthesize instance of type class\n  HShiftRight U Nat Nat")
        # An open comparison of a model that Lean could read.
        self.assertIsNone(matrix.first_error("error: M/Author.lean:9:0: unsolved goals\n⊢ a = not_sorry a n\n"))
        text = matrix.summary(dict(status="command_failed", stage="Author", attempt=1, author_errors="Author-errors.txt",
                                   first_error=first, undecided=True, value_goals="⊢ a = sorry a n"))
        self.assertEqual(text, "Author check failed. See Author-errors.txt\n" + first)

    def test_what_the_wrapping_check_has_reported(self):
        own = matrix.own_lines(self.HEAD + "def f (x y : U32) : U32 :=\n  let d := x - 5\n  if d < y then 1 else 0\n")
        place = dict(kind="decide", model="f", line=5, last=5, text="d < y")
        self.assertEqual(len(matrix.own_notes(own)), 1)
        self.assertEqual(matrix.own_notes(own, [place]), [])
        # Not of this kind, not below the `let`, or not about this name (R1 bf66).
        for other in (dict(text="d + y < y"), dict(text="e < y"), dict(model="g"), dict(kind="zero", text="y / d"),
                      dict(kind="cut", text="d.setWidth 8"), dict(kind="value", text="d"), dict(line=3, last=3)):
            self.assertEqual(len(matrix.own_notes(own, [place | other])), 1, other)
        for body in ("  let d := x - 5\n  let y := a + b\n  if d < y then 1 else 0\n",
                     "  let d := x - 5\n  (xs.filter fun d => d < y).length\n",
                     "  let d := x - 5\n  let d := a\n  if d < y then 1 else 0\n",
                     "  let d := x - 5\n  match xs with\n  | d :: _ => if d < y then 1 else 0\n  | _ => 0\n",
                     "  let d := x - 5\n  let (d, z) := (a, b)\n  if d < y then 1 else 0\n"):
            own = matrix.own_lines(self.HEAD + "def f (x y a b : U32) (xs : List U32) : U32 :=\n" + body)
            for line in (5, 6, 7):
                self.assertEqual(len([n for n in matrix.own_notes(own, [place | dict(line=line, last=line)]) if "x - 5" in n]), 1, body)
        # A hint that contains the difference does not say that it wraps.
        own = matrix.own_lines(self.HEAD + "def f (x y : U32) : U32 := y / (x - 5)\n")
        self.assertEqual(len(matrix.own_notes(own, [dict(kind="zero", model="f", line=3, last=3, text="y / (x - 5)")])), 1)
        own = matrix.own_lines(self.HEAD + "def f (x y : U32) : Bool :=\n  (x + y <\n  x - 5)\n")
        self.assertEqual(matrix.own_notes(own, [place | dict(line=4, last=5, text="x + y < x - 5")]), [])

    def test_a_letter_in_quotes(self):
        part = dict(certify="models f", letters=["`\x27а\x27` has the letter а (U+0430)"], unused=[])
        self.assertEqual(matrix.shown_warnings([part]), "WARNING: The text `\x27а\x27` has the letter а (U+0430). "
                         "It may look like another letter. Check that you mean this text.\n")

    def test_the_compiled_words_replace_the_search(self):
        text = self.HEAD + "def f (xs : List U32) (k : U32) : Nat := (xs.filter fun x => x < k).length\n"
        self.assertEqual(matrix.unsigned(text), "")
        self.assertIn("`<` on words means", matrix.from_compiled(text, [self.facts(words=["<"])], {})["unsigned"])
        ascii_ = text.replace("x < k", "x <= k")
        self.assertIn("`<=` on words", matrix.from_compiled(ascii_, [self.facts(words=["≤"])], {})["unsigned"])
        out = matrix.from_compiled(text, [self.facts(divides=True), self.facts(rounds=True)], {})
        self.assertEqual((out["divides"], out["rounds"], out["unsigned"]), (True, True, ""))

    def test_without_facts_the_search_in_the_text_stays(self):
        for facts in (None, [], [None], [self.facts(), None]):
            self.assertEqual(matrix.from_compiled(self.HEAD, facts, {}), {})

    def test_signs(self):
        test = dict(model="f", less=True, a="x", b="y", text="BitVec.toInt (x - y) < 0", width=32, compares=True, exact=False)
        text = self.HEAD + "def f (x y : U32) : Bool := (x - y).toInt < 0\n"
        # One place, found twice: one note, with its line.
        note, = matrix.from_compiled(text, [self.facts(tests=[test])], {})["signs"]
        self.assertEqual([note], matrix.sign_notes(text))
        # Only the compiled form has it: no line, the same words.
        note, = matrix.from_compiled(self.HEAD, [self.facts(tests=[test])], {})["signs"]
        self.assertIn("` in f, as Lean reads it, looks at the sign of the wrapped difference", note)
        self.assertIn("for x = -2147483648 and y = 1 it is false", note)
        # The difference always fits: no note.
        text = self.HEAD + "def f (x y : U32) : Bool := (x.signExtend 64 - y.signExtend 64).toInt < 0\n"
        self.assertEqual(len(matrix.sign_notes(text)), 1)
        exact = dict(test, a="BitVec.signExtend 64 x", b="BitVec.signExtend 64 y", width=None, exact=True)
        self.assertEqual(matrix.from_compiled(text, [self.facts(tests=[exact])], {})["signs"], [])
        # An exact test takes no note from another test, also if the compiled form does not show that one.
        both = text.replace(":= (", ":= (x - y).toInt < 0 ∧ (")
        note, = matrix.from_compiled(both, [self.facts(tests=[exact])], {})["signs"]
        self.assertIn("`(x - y).toInt < 0` in f, line 3", note)

    def test_a_longer_word(self):
        text = self.HEAD + "def f (a b : U32) : U := if b.slt a then (b + 1).setWidth 64 else 0\n"
        longer = dict(model="f", text="b + 1", bits=64, known=32)
        out = matrix.from_compiled(text, [self.facts(longer=[longer])], dict(own=[]))
        self.assertIn("NOTE  `(b + 1).setWidth 64` in f, as Lean reads it, makes a longer word", matrix.own_notes(out["own"])[0])
        again = matrix.from_compiled(text, [self.facts(longer=[longer])], out)
        self.assertEqual(len(again["own"]), 1)



class PackedTests(unittest.TestCase):
    """The step for packed bit fields (D3841). Whether Lean accepts it, only a real run shows."""
    TEXT = """abbrev U := BitVec 64
layout Demo from image using AAPCS64
def field (x : U) : U := %s
def put (c x : U) : U := (c &&& ~~~0xF00#64) ||| field x
certify Demo.put (c : U @ x0) (x : U @ x1) returns x0 frame 0 keeps abi
  models put"""
    STEP = "rcases i with _ | i"

    def proof(self, body, **more):
        return matrix.author(self.TEXT % body, "Test", 1, **more)[0].split("models put\n")[1]

    def test_only_for_shifts_with_masks(self):
        self.assertIn(self.STEP, self.proof("(x &&& 15) <<< 8"))
        for body in ("x &&& 15", "x + 15 -- <<< 8"):
            self.assertNotIn(self.STEP, self.proof(body), body)

    def test_the_step_comes_first(self):
        """The other attempts could use up the budget before it (pixman). They follow unchanged."""
        text = self.proof("(x &&& 15) <<< 8")
        plain = matrix._scalar_start("Demo.put", "put", {})
        # The two attempts by cases. The next one has the rules for broad simp, which this call does not give.
        others = plain.removeprefix("first | ").split("; simp []")[0]
        self.assertEqual(others.count(matrix.CASES), 2)
        self.assertTrue(text.strip().startswith("by all_goals first | (unfold Demo.put.scalarValue; "))
        self.assertLess(text.index(self.STEP), text.index(others))
        self.assertEqual(text.count(self.STEP), 1)
        self.assertTrue(text.rstrip().endswith("| skip)"))
        self.assertIn("only [put, field, ", text)

    def test_narrow_arguments_keep_their_register(self):
        """The code of pixman reads bits of the whole register. With a new name for the low half they had no value."""
        text = matrix._scalar_start("Demo.put", "put", {"x": 16}, packed=["put"])
        step, others = text.split(self.STEP)
        self.assertNotIn("generalize", step)
        self.assertIn("generalize BitVec.setWidth 16 x = x", others)

    def test_joined_bytes_are_read_as_shifts(self):
        """ntohs on a number: rev16 joins bytes, and no rule for their bits fitted the width 8 + 8 + 8 + 8."""
        text = self.proof("(x &&& 15) <<< 8")
        self.assertLess(text.index("(have joinedBits : "), text.index("only [put, field, joinedBits, "))
        self.assertEqual(matrix.JOINED.count("("), matrix.JOINED.count(")"))
        self.assertNotIn("joinedBits", self.proof("x &&& 15"))

    def test_models_that_only_join(self):
        """ntohs written with `++` has no shift. What passes without the step still passes: the step comes after it."""
        joined = "(x.extractLsb' 0 32 ++ x.extractLsb' 32 32 :)"
        plain, text = self.proof("x &&& 15").strip(), self.proof(joined).strip()
        regular = plain.removeprefix("by all_goals ")
        self.assertTrue(text.startswith(f"by all_goals first | (({regular}); done) | (unfold Demo.put.scalarValue; "))
        self.assertTrue(text.endswith(f") | ({regular})"))
        self.assertEqual(text.count(self.STEP), 1)
        self.assertNotIn(self.STEP, self.proof(joined, short=True))
        # A program that divides by a constant: also after the steps for divisions, and its products are read first.
        divided = dict(divided={"put": divide_value.CLOSE})
        plain, text = self.proof("x &&& 15", **divided).strip(), self.proof(joined, **divided).strip()
        regular = plain.removeprefix("by all_goals ")
        step = matrix._scalar_bits("Demo.put", {}, ["put", "field"], products=True)
        self.assertEqual(text, f"by all_goals first | (({regular}); done) | {step} | ({regular})")

    def test_tables(self):
        """sqlite3Get4byte: four bytes of a table, joined. The last step leaves the same goal as without this one."""
        text = """abbrev U8 := BitVec 8
abbrev U32 := BitVec 32
layout Demo from image using AAPCS64
def byteAt (p : List U8) (i : Nat) : U32 := (p[i]?.getD 0).setWidth 32
def join (p : List U8) : U32 := (byteAt p 0 <<< 8) %s byteAt p 1
certify Demo.get (p : roTable U8 @ x0 fixed 2) returns U32 @ x0 frame 0 keeps abi
  models join"""
        plain, packed = (matrix.author(text % op, "Test", 1)[0].split("models join\n")[1].strip() for op in ("+", "|||"))
        self.assertNotIn(self.STEP, plain)
        self.assertIn(self.STEP, packed)
        self.assertTrue(packed.endswith(f" | ({plain.removeprefix('by ')})"))
        # Only joined: ac_rfl also comes before the step, so a table that passes with it still passes.
        joined = matrix.author((text % "+").replace("def join", "def two (a b : U8) : BitVec 16 := a ++ b\ndef join"), "Test", 1)[0]
        joined, regular = joined.split("models join\n")[1].strip(), plain.removeprefix("by ")
        self.assertTrue(joined.startswith(f"by first | (({regular}); done) | ("))
        self.assertTrue(joined.endswith(f" | ({regular})"))
        self.assertEqual(joined.count(self.STEP), 1)
        # Without such an operation ac_rfl cannot help, and it can use up the budget before the step (sqlite3Get4byte).
        only = matrix.author((text % "++").replace("<<< 8", "").replace("+++", "++"), "Test", 1)[0].split("models join\n")[1].strip()
        self.assertTrue(only.endswith(f" | ({regular})"))
        self.assertLess(only.index(self.STEP), only.index("ac_rfl"))
        short = matrix.author(text % "|||", "Test", 1, short=True)[0]
        self.assertNotIn(self.STEP, short)
        self.assertNotIn("ac_rfl", short)  # After a timeout, this one is asked for the goal.

    def test_products_are_read_first(self):
        """Without the division rules their library is not imported."""
        text = self.proof("(x &&& 15) <<< 8")
        self.assertNotIn("madd32", text)
        text = matrix._scalar_start("Demo.put", "put", {}, packed=["put"], products=True)
        self.assertLess(text.index("madd32"), text.index(self.STEP))
        self.assertIn("unfold Demo.put.scalarValue; (try simp (disch := decide +kernel) only [", text)

    def test_shifted_operations_are_proved_for_any_registers(self):
        """With the state in the equation, Lean unfolded all steps before it (sqlite3Get4byte, D4063)."""
        for tag in ("andShift", "orr", "eorShift", "bic", "bicsShift", "orn", "andsShift"):
            for shift, amount in ((0, 0), (0, 8), (1, 8), (2, 8), (3, 8)):
                with self.subTest(tag=tag, shift=shift, amount=amount):
                    row = SimpleNamespace(tag=tag, fields=(0, shift, 2, amount, 1, 0))
                    proof = scalar_value.logical_shift(row, "STATE", {1: "a", 2: "b"})[1]
                    self.assertEqual(proof.count("STATE"), 1)
                    self.assertTrue(proof.endswith(") STATE)"))


class FalseGoalTests(unittest.TestCase):
    def test_what_to_do_with_it(self):
        plain, facts = matrix.FALSE + ".", matrix.FALSE + " from the facts listed with the goal."
        for goals, said in (("⊢ False", plain), ("case none\n⊢ False", plain), ("x : BitVec 64\nh : x = 0#64\n⊢ False", facts),
                            # The facts of another goal do not count.
                            ("h : x = 0#64\n⊢ x = 1#64\n⊢ False", plain), ("h : x = 0#64\n⊢ False\n⊢ False", plain),
                            ("⊢ x = 1#64", ""), ("⊢ False = p", ""), ("h : False\n⊢ x = 1#64", "")):
            with self.subTest(goals=goals):
                self.assertEqual(matrix.false_goals(goals), said)

    def test_in_the_message(self):
        report = dict(status="command_failed", stage="Author", attempt=1, abi="scalar", value_goals="⊢ False", pass2="Author-pass2.lean")
        self.assertIn(f"\n⊢ False\n{matrix.FALSE}.\nAuthor-pass2.lean", summary(report))
        self.assertNotIn(matrix.FALSE, summary({**report, "value_goals": "⊢ 1 = 2"}))


class ExclusiveOrTests(unittest.TestCase):
    def test_not_of_exclusive_or(self):
        """EON: `~(a ^ b)` has its own attempt, after the two that close most goals. Only a real run shows that Lean takes it."""
        for cases in (matrix.CASES, matrix.BLOCK_CASES):
            self.assertTrue(cases.startswith(f"first | with_reducible rfl | grind only | {matrix.NOT_XOR} | "))


class DivisionTests(unittest.TestCase):
    """D4298: the line on UDIV and SDIV comes from the program, not from the model."""

    def test_which_words(self):
        both = matrix.DIVISION + matrix.SMALLEST
        for words, text in (((0x9AC20820,), matrix.DIVISION), ((0x1AC20820,), matrix.DIVISION),  # udiv x, udiv w
                            ((0x9AC20C20,), both), ((0x1ADF0C20,), both),  # sdiv x, sdiv w0, w1, wzr
                            ((0x9AC20820, 0x9AC20C20), both), ((0x9AC22020, 0x9BC27C20, 0x9B427C20, 0xD65F03C0), "")):
            self.assertEqual(matrix.division((0xD503201F, *words)), text, list(map(hex, words)))

    def test_in_the_message(self):
        report = dict(stage="complete", status="pass", abi="scalar", shifts=True, accepted={
            "certificates": [{"theorem": "Demo.f.certified", "model": "f"}], "claims": ["f: Scalar"]})
        self.assertNotIn(matrix.DIVISION, summary({**report, "division": ""}))
        self.assertIn(matrix.DIVISION, summary({**report, "by_hand": True, "division": matrix.division([0x9AC20820])}))
        lines = summary({**report, "division": matrix.division([0x9AC20C20])}).split("\n")
        self.assertEqual(lines[lines.index(matrix.SHIFTS) - 1], matrix.DIVISION + matrix.SMALLEST)


class ByZeroTests(unittest.TestCase):
    """D3946 (R3 0acc): the line on dividing by 0, unless every divisor is a written number other than 0."""

    HEAD = "abbrev U := BitVec 64\nlayout Demo from image using AAPCS64\n\n"

    def seen(self, body):
        return matrix.divides(self.HEAD + body)

    def test_shown(self):
        for body in ("x / y", "x % y", "x / 0", "x / 0#64", "x / (0 : U)", "x % (y + 1)", "x / 10 / y", "x / 2 ^ n",
                     "x / (2 ^ 3)", "x.sdiv y", "BitVec.sdiv x y", "BitVec.srem (x + 1) y", "x.smod 0", "x.umod y",
                     "BitVec.ofNat 64 (x.toNat / y.toNat)", "Nat.div n k", "n.mod k", "x / 0x0", "x / (10#64).toNat",
                     "x /\n    y", "x / BitVec.ofNat 64 0", "x / 10 >>> 4", "x / 1 <<< y",
                     "x / (10) >>> 4", "xs.foldl (· / ·) x"):
            with self.subTest(body):
                self.assertTrue(self.seen(f"def f (x y : U) : U := {body}\n"))

    def test_quiet(self):
        for body in ("x / 10", "x % 10", "x / 10#64", "x / (10 : U)", "x / ((10))", "x / 0x0a", "x.sdiv 10",
                     "BitVec.sdiv x 10", "BitVec.srem (x + 1) (10#64)", "x / BitVec.ofNat 64 10", "x /\n    10", "x + y",
                     "x / 10 + y", "(x / 10) ^ 2", "x / 10 ^^^ y", "(x / 10) >>> 4", "x >>> 4 / 10",
                     "if x = 0 ∧ y = 0 then 1 else 0", "x - y -- x / y",
                     "if x = 0 /\\ y = 0 \\/ x = 1 then 1 else 0", "xs[(lo + hi) / 2]", "mod x y"):
            with self.subTest(body):
                self.assertFalse(self.seen(f"def f (x y : U) : U := {body}\n"))

    def test_place(self):
        """Once, after the hint on signs and before the line on shifts."""
        report = dict(stage="complete", status="pass", abi="scalar", unsigned="HINT", divides=True, shifts=True, accepted={
            "certificates": [{"theorem": "Demo.f.certified", "model": "f"}], "claims": ["f: Scalar"]})
        lines = summary(report).split("\n")
        at = lines.index("In your model, `x / 0` is 0 and `x % 0` is x. In C, dividing by 0 is undefined. If 0 can occur, "
                         "check that this is what was asked for.")
        self.assertEqual(["HINT", matrix.SHIFTS], [lines[at - 1], lines[at + 1]])
        self.assertNotIn(matrix.BY_ZERO, summary({**report, "divides": False}))

    def test_only_definitions(self):
        self.assertFalse(self.seen("theorem t (x y : U) : x / y = x / y := rfl\n"))
        self.assertFalse(self.seen("/- x / y -/\ndef f (x : U) : U := x\ntermination_by n / k\n"))
        self.assertTrue(self.seen("def h (x y : U) : U := x / y\ndef f (x y : U) : U := h x y\n"))
        # R3 ddf0: `/-` in a line comment opens no block comment.
        self.assertTrue(self.seen("-- at most +/-1\ndef f (x y : U) : U := x / y\n/- the end -/\n"))
        self.assertFalse(self.seen("/- a /- x -/ def g (x y : U) : U := x / y -/\ndef f (x : U) : U := x\n"))


class InterruptedTogetherTests(unittest.TestCase):
    """Row 69 (R3 row69.txt, D4044): directly before the pointer to the guide, for one and for several functions."""

    def test_both_forms(self):
        report = dict(stage="complete", status="pass", abi="scalar", accepted={
            "certificates": [{"theorem": f"Demo.{n}.certified", "model": n} for n in "fg"],
            "claims": [f"{n}: Scalar" for n in "fg"]})
        one = summary({**report, "interrupted": dict(symbols=["f"], missing={})})
        two = summary({**report, "interrupted": dict(symbols=["f", "g"], missing={})})
        self.assertIn("Nothing here promises that the execution returns. The tool does not check that all these "
                      "conditions can hold at the same time for your function. If they can't, the second theorem says "
                      'nothing. Read "Interrupted runs" in docs/MATRIX.md before you rely on it.\n', one)
        self.assertIn("for your functions. If they can't, the second theorems say nothing. Read \"Interrupted runs\"",
                      two)
