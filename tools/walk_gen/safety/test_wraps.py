# SPDX-License-Identifier: Apache-2.0
"""Test the note about wrapping numbers: what it says, and what it stays silent about."""
import os
import re
import resource
import shutil
import time
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from . import matrix, wraps

WORDS = "".join(f"abbrev U{w} := BitVec {w}\n" for w in (8, 16, 32, 64)).replace("U64", "U")


def file(body, model, header):
    return f"{WORDS}{body}\nlayout Demo from image using AAPCS64\ncertify Demo.f {header}\n  models {model}\n"


SCALAR = "(a : U @ x0) (b : U @ x1) (limit : U @ x2) returns x0 frame 0 keeps abi"
LIST = "(xs : roArray U @ x0 length x1) returns x0 frame 0 keeps abi"


QUARTER = """def f (xs : List U32) :={start}
  let a := {a} + {b}
  let d := ({d} ^^^ a).rotateLeft 16
  let c := {c} + d
  let b := ({b} ^^^ c).rotateLeft 12
  let a := a + b
  let d := (d ^^^ a).rotateLeft 8
  let c := c + d
  let b := (b ^^^ c).rotateLeft 7
  [a, b, c, d]"""
READ = {name: f"xs[{i}]?.getD 0" for i, name in enumerate("abcd")}
WANTED = "\n\n".join((
    "def f (xs : List (BitVec 32)) : U := xs.foldl (fun h w => h * 31 + w.setWidth 64) 0",
    "def f (xs : List U32) : U :=\n  xs.foldl (fun h w => h * 31 + w.setWidth 64) 0",
    "def f (xs : List U32) : U := xs.foldl (fun h x => h * 1000003 + x.setWidth 64) 0",
    QUARTER.format(start="", **READ),
    QUARTER.format(start="".join(f"\n  let {n} := {t}" for n, t in READ.items()), a="a", b="b", c="c", d="d"),
    "def f (a b : U) : U := if (a - b).toInt = a.toInt - b.toInt then 0 else 1",
    "def f (a b : List U32) : List U32 := List.zipWith (fun x y => x.rotateLeft 7 + y) a b",
    "def f (x y : U) := (x ^^^ y) + (y <<< 3)"))


def mixing(steps):
    """A long chain of additions and exclusive ors, as mixing functions have."""
    text = "x"
    for i in range(steps - 1):
        text = f"({text} {'^^^' if i % 2 else '+'} (y {'>>>' if i % 2 else '<<<'} {(7 * i) % 63 + 1}))"
    return "def f (x y : U) : U :=\n  " + text


class TextTests(unittest.TestCase):
    def test_places_keep_their_position(self):
        """The line of a note is the author's, also behind letters of several bytes."""
        text = file("-- Größe ≤ ∞\ntheorem t : 1 = 1 := by\n  rfl\ndef f (a b : U) : U :=\n  a + b", "f", SCALAR)
        source, start = wraps.program(text, ["f"])
        raw, mine = source.encode(), text.encode()
        at = mine.index(b"a + b")
        self.assertEqual(raw[start+at:start+at+5], b"a + b")
        self.assertNotIn("theorem t", source)
        self.assertNotIn("certify Demo", source)
        place, = wraps.places(f"FOUND\tf\tvalue\t{start+at}\t{start+at+5}\ta = 1\t9\t1\t3\nDONE\tf\t1", text, start)
        self.assertEqual((place["model"], place["line"], place["text"]), ("f", 9, "a + b"))

    def test_the_request_does_not_move_a_mark(self):
        """Characters that Python reads as the end of a line and Lean does not. `a + 7` is marked and `a + 1` is not."""
        for c in ("", "\u2028", "\u2028\u2028", "\x85", "\x0c", "\x0b", "\x1c"):
            text = f"--| x{c}y -- wraps on purpose{c}\n" + file(
                "def g (a : U) : U := a + 7 -- wraps on purpose\ndef h (a : U) : U := a\ndef f (a : U) : U := a + 1",
                "f", "(a : U @ x0) returns x0")
            found = {}
            for value in (b"a + 7", b"a + 1"):
                at = text.encode().index(value)
                place, = wraps.places(f"FOUND\tf\tvalue\t{at}\t{at+5}\ta = 1\t9\t1\t3\nDONE\tf\t1", text, 0)
                found[value] = place["marked"]
            self.assertEqual(found, {b"a + 7": True, b"a + 1": False}, repr(c))

    def test_table_sizes_and_numbers(self):
        text = file("def f (s : List U) (t : List U8) (x : U) : U := x + 0x10 * 7", "f",
                    "(s : roTable U @ x0 fixed 1) (t : roTable (BitVec 8) @ x1 fixed 256) (x : U @ x2) returns x0")
        self.assertTrue(wraps.program(text, ["f"])[0].endswith("wraps_report f [7, 16] [1, 256] 4000\n"))
        text = file("def f (n : Nat) (xs : List U) := xs", "f",
                    "(d : woArray U @ x0 length x2) (s : roArray U @ x1 length x2) returns void")
        self.assertTrue(wraps.program(text, ["f"])[0].endswith("wraps_report f [] [0] 4000\n"))

    def test_message(self):
        place = dict(kind="decide", model="f", line=4, input="a = 3, b = 9", marked=False, text="a + b ≤ c",
                     facts=["true", "false", "12", "2"])
        found = dict(ran=True, inputs=4000, places=[place])
        text = wraps.message(found)
        self.assertIn("Input for which the sum wraps: a = 3, b = 9. "
                      "In the model and in the program the test is true", text)
        self.assertIn("would compare 12 with 2 and be false", text)
        self.assertIn("-- wraps on purpose", text)
        self.assertIn("3 more places in `f`", wraps.message(found | dict(places=[place] * 6)))
        silent = wraps.message(found | dict(places=[]))
        self.assertIn("No wrapping found in + - * ^, `sum` or `BitVec.ofNat`, of the kinds that this check "
                      "looks for, on 4000 sample inputs", silent)
        self.assertIn("This is not a proof.", silent)
        marked = wraps.message(found | dict(places=[place | dict(marked=True)]))
        self.assertIn("NOTE  Marked by the author as `wraps on purpose`: f line 4 (a test changes its answer).", marked)
        self.assertIn("This is not a proof.", marked)
        self.assertNotIn("Input for which", marked)
        for text in (silent, marked, wraps.message(found)):
            self.assertNotIn("rror", text)

    def test_failure_is_said_and_costs_nothing(self):
        with TemporaryDirectory() as tmp, patch.object(wraps.subprocess, "Popen", side_effect=OSError("no lean")):
            found = wraps.look(Path(tmp), file("def f (a : U) : U := a", "f", SCALAR), ["f"], [])
        self.assertEqual(found, dict(ran=False, reason="OSError"))
        self.assertIn("did not run", wraps.message(found))
        self.assertNotIn("No wrapping found", wraps.message(found))

    def test_a_message_is_never_an_exception(self):
        """The summary prints it outside every handler, so a bad entry must not cost the PASS text."""
        for places in ([dict(kind="value")], [None], 7):
            self.assertIn("did not run", wraps.message(dict(ran=True, inputs=1, places=places)))

    def test_a_slow_run_leaves_no_process(self):
        with TemporaryDirectory() as tmp, patch.object(wraps, "SECONDS", 1):
            lake, pid = Path(tmp) / "lake", Path(tmp) / "pid"
            lake.write_text(f"#!/bin/sh\nsleep 60 &\necho $! > {pid}\nwait\n")
            lake.chmod(0o755)
            found = wraps.look(Path(tmp), file("def f (a : U) : U := a", "f", SCALAR), ["f"], [str(lake)])
            self.assertEqual(found, dict(ran=False, reason="TimeoutExpired"))
            child = int(pid.read_text())
            for _ in range(50):
                try:
                    os.kill(child, 0)
                except ProcessLookupError:
                    break
                time.sleep(0.1)
            else:
                self.fail("the child of lake is still there")

    def test_summary_has_the_note_only_after_a_pass(self):
        report = dict(stage="complete", status="pass", layout="Unit", symbol="f", abi="scalar",
                      accepted=dict(certificates=[dict(theorem="Unit.f.certified", model="f")], claims=["f: Scalar"]),
                      wraps=dict(ran=True, inputs=4000, places=[]))
        self.assertIn("No wrapping found", matrix.summary(report))
        self.assertTrue(matrix.summary(report).startswith("PASS"))
        self.assertNotIn("No wrapping found", matrix.summary(report | dict(status="gap")))


@unittest.skipUnless(shutil.which("lean"), "needs Lean")
class LeanTests(unittest.TestCase):
    def look(self, body, models=("f",), header=SCALAR, certs=None):
        text = f"{WORDS}{body}\n{certs}" if certs else file(body, *models, header)
        with TemporaryDirectory() as tmp:
            found = wraps.look(Path(tmp), text, models, [])
            self.assertTrue(found["ran"], (Path(tmp) / "wraps.log").read_text()[:2000] if not found["ran"] else "")
        return found["places"]

    def test_changed_decision(self):
        place, = self.look("def f (a b limit : U) : U := if a + b ≤ limit then 1 else 0")
        self.assertEqual((place["kind"], place["text"]), ("decide", "a + b ≤ limit"))
        a, b, limit = (int(x.split(" = ")[1]) for x in place["input"].split(", "))
        self.assertEqual(place["facts"], [str((a + b) % 2**64 <= limit).lower(), str(a + b <= limit).lower(),
                                          str(a + b), str(limit)])

    def test_the_input_belongs_to_the_numbers(self):
        """The sum of the printed elements is the printed exact number of the last step."""
        place, = self.look("def f (xs : List U) : U := xs.foldl (fun s x => s + x) 0", header=LIST)
        listed = place["input"].removeprefix("xs = [").removesuffix("]")
        if "repeated" in listed:
            one, times = listed.removesuffix(" times").split(", repeated ")
            xs = [int(one)] * int(times)
        else:
            xs = [int(x) for x in listed.split(", ")]
        sums, s = [], 0
        for x in xs:
            sums.append(s + x)
            s = (s + x) % 2**64
        self.assertIn(int(place["facts"][0]), sums)
        self.assertEqual(int(place["facts"][0]) % 2**64, int(place["facts"][1]))

    def test_types_that_lean_finds_late(self):
        header = "(xs : roArray U32 @ x0 length x1) returns x0 frame 0 keeps abi"
        for body in ("(xs.foldl (· + ·) 0).setWidth 64", "(List.foldl (fun s x => s + x) 0 xs).setWidth 64",
                     "let s := xs.foldl (· + ·) 0; s.setWidth 64"):
            place, = self.look("def f (xs : List U32) : U := " + body, header=header)
            self.assertEqual((place["kind"], place["facts"][1:]), ("value", ["0", "32"]), body)

    def test_silent_idioms(self):
        for body in ("if a + b < a then 1 else 0", "if b ≤ a then a - b else 0",
                     "if a = limit then -1 else a", "a + 1", "if a &&& (a - 1) = 0 then 1 else 0"):
            self.assertEqual(self.look(f"def f (a b limit : U) : U := {body}"), [], body)

    def test_each_skipped_range_test_is_named(self):
        """NW-1: `x - c` against a written number is not checked, but each such place is named, on both sides
        and for every sign; with a name instead of a number the check compares as before."""
        for test in ("balance - 100 >= 50", "balance - 100 > 50", "balance - 100 < 50", "balance - 100 <= 50",
                     "50 <= balance - 100", "50 > balance - 100", "balance - 48 ≤ 9"):
            c = test.split(" - ")[1].split()[0]
            found = self.look(f"def f (balance b limit : U) : U := if {test} then 1 else 0",
                              header="(balance : U @ x0) (b : U @ x1) (limit : U @ x2) returns x0 frame 0 keeps abi")
            self.assertEqual([p["kind"] for p in found], ["skip"], test)
            text = wraps.message(dict(ran=True, inputs=1, places=found))
            self.assertIn(f"Not checked: `{test}` in f, line 5. This form is often a range test that wraps on "
                          f"purpose. For `balance` below {c} the difference wraps. Check that you mean this.\n"
                          "No other wrapping found in + - * ^", text)
        # A name that is not plain stays as written, between backticks; x - 0 gets no note; a mark keeps the note.
        place, = self.look("def g (x : U) : U := x\ndef f (a b limit : U) : U := if g a - 100 >= 50 then 1 else 0")
        self.assertIn("For `g a` below 100 the difference wraps.", wraps.message(dict(ran=True, inputs=1, places=[place])))
        self.assertEqual(self.look("def f (a b limit : U) : U := if a - 0 >= 5 then 1 else 0"), [])
        place, = self.look("def f (a b limit : U) : U := if a - 48 <= 9 then 1 else 0 -- wraps on purpose")
        self.assertEqual((place["kind"], place["marked"]), ("skip", False))
        # Through brackets and a `let` name (R1 1395): the let at the comparison, with the parts as Lean shows them.
        for body, shown, line in (("if (a - 100) >= 50 then 1 else 0", "(a - 100) >= 50", 6),
                                  ("let d := a - 100\n  if d >= 50 then 1 else 0", "d >= 50", 7)):
            place, = self.look(f"def f (a b limit : U) : U :=\n  {body}")
            text = wraps.message(dict(ran=True, inputs=1, places=[place]))
            self.assertIn(f"Not checked: `{shown}` in f, line {line}. This form is often a range test that wraps on "
                          "purpose. For `a` below 100 the difference wraps.", text)
        # The parts as the author wrote them, not the watches of the check; a chain of names (R1 1e1b).
        for body, x in (("let d := (a + b) / 2 - 100\n  if d >= 50 then 1 else 0", "(a + b) / 2"),
                        ("let d := (if a < b + 1 then a else b) - 100\n  if d >= 50 then 1 else 0",
                         "if a < b + 1 then a else b"),
                        ("let d := a - 100\n  let e := d\n  if e >= 50 then 1 else 0", "a")):
            found = self.look(f"def f (a b limit : U) : U :=\n  {body}")
            text = wraps.message(dict(ran=True, inputs=1, places=found))
            self.assertNotIn("Wraps.", text)
            self.assertIn(f"For `{x}` below 100 the difference wraps.", text)
        # At most three for each definition, then how many more.
        body = "def f (a b limit : U) : U :=\n" + "".join(
            f"  if a - {c} >= 9 then {c} else\n" for c in (10, 20, 30, 40, 50)) + "  0"
        found = self.look(body)
        self.assertEqual([p["kind"] for p in found], ["skip"] * 5)
        text = wraps.message(dict(ran=True, inputs=1, places=found))
        self.assertEqual(text.count("Not checked:"), 3)
        self.assertIn("\n2 more like this in result.json.\n", text)
        # With a name instead of a number the check compares as before; a plain test is silent.
        self.assertEqual([p["kind"] for p in self.look("def f (a b limit : U) : U := if a - b > 0 then 1 else 0")],
                         ["decide"])
        self.assertEqual(self.look("def f (a b limit : U) : U := if a > 100 then 1 else 0"), [])

    def test_wraps_below_a_division_a_carry_test_and_a_let(self):
        """Cases R1 found: the wrap of a + b below / 2, of a product inside a carry test, and of b - 1 named by a let."""
        for body in ("(a + b) / 2 + 1", "if (a + b) / 2 ≤ limit then 1 else 0", "if a + b * limit < a then 0 else 1",
                     "let last := b - 1\n  if a < last then 1 else 0"):
            self.assertTrue(self.look(f"def f (a b limit : U) : U :=\n  {body}"), body)
        # x + -1 means x - 1: no wrap for a in both readings at once.
        for body in ("a + -1", "-1 + a"):
            self.assertEqual(self.look(f"def f (a b limit : U) : U := {body}"), [], body)

    def test_comparison_reads_every_number_as_unsigned(self):
        """The guide says so: x + 1 at the largest value is silent as a value, but not in a comparison."""
        place, = self.look("def f (a b limit : U) : U := if a + 1 ≤ b then 1 else 0")
        self.assertEqual((place["kind"], place["facts"][2]), ("decide", str(2**64)))

    def test_the_author_cannot_print_a_note(self):
        """dbgTrace writes to the error output, which is not read."""
        self.assertEqual(self.look('def f (a b limit : U) : U := dbgTrace "FOUND\\tf\\tvalue\\t1\\t2\\tx = 1" '
                                   "(fun _ => a)"), [])

    def test_a_model_cannot_take_all_memory(self):
        """The library makes this list in compiled code, where Lean does not check its own limit."""
        text = file("def f (a b limit : U) : U := .ofNat 64 ((List.range a.toNat).foldl (· + ·) 0)", "f", SCALAR)
        with TemporaryDirectory() as tmp:
            self.assertFalse(wraps.look(Path(tmp), text, ["f"], [])["ran"])
        # The largest child so far, in KiB. Without the limit it grows until the time is over.
        self.assertLess(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss, 5 << 20)

    def test_operations_by_name(self):
        for body in ("BitVec.add a b", "a.add b * 1", "HAdd.hAdd a b", "[a, b].sum", "[a, b].foldl HAdd.hAdd 0",
                     "a ^ 3", ".ofNat 64 (a.toNat + b.toNat)", "List.sum [a, b]", "([a, b].foldl BitVec.add 0)"):
            self.assertEqual(len(self.look(f"def f (a b limit : U) : U := {body}")), 1, body)
        self.assertEqual(self.look("def Mine.add (a b : U) : U := a ||| b\n"
                                   "def f (a b limit : U) : U := let sum := Mine.add a b; sum ^^^ limit"), [])

    def test_cut_number(self):
        place, = self.look("def f (a b limit : U) : U := BitVec.ofNat 64 ((a.toNat + 15) / 16 * 16)")
        self.assertEqual((place["kind"], place["facts"]), ("cut", [str(2**64), "0", "64"]))

    def test_mark_on_the_line_and_on_the_def(self):
        body = "def f (a b limit : U) : U :={}\n  let c := a * b{}\n  c + limit"
        self.assertEqual([p["marked"] for p in self.look(body.format("", ""))], [False, False])
        self.assertEqual([p["marked"] for p in self.look(body.format("", " -- wraps on purpose"))], [True, False])
        self.assertEqual([p["marked"] for p in self.look(body.format(" -- wraps on purpose", ""))], [True, True])

    def test_one_mark_silences_models_that_wrap_on_purpose(self):
        """Hashes, mixing steps and an overflow test. The marked definition stays visible in the message."""
        models = [*WANTED.split("\n\n"), *(mixing(n) for n in (10, 25, 40))]
        self.assertEqual(len(models), 11)
        for mark in ("", "  -- wraps on purpose"):
            text, certs = "", ""
            for n, model in enumerate(models):
                first, *rest = model.replace("def f ", f"def f{n} ").split("\n")
                text += "\n".join([first + mark, *rest]) + "\n"
                array = "(a : rwArray U32 @ x0 fixed 4)" if "let c" in model else "(a : roArray U32 @ x0 length x1)"
                head = "(a : U @ x0) (b : U @ x1)" if "(x y : U)" in model or "(a b : U)" in model else array
                certs += f"certify Demo.g{n} {head} returns x0\n  models f{n}\n"
            places = self.look(text, [f"f{n}" for n in range(11)], certs=certs)
            self.assertEqual({p["model"] for p in places}, {f"f{n}" for n in range(11)})
            self.assertEqual({p["marked"] for p in places}, {bool(mark)})
            note = wraps.message(dict(ran=True, inputs=1, places=places))
            self.assertEqual("Input for which" in note, not mark)
            for n in range(11):
                self.assertEqual(f"f{n} line " in note, bool(mark))

    def test_patterns_tables_and_records(self):
        self.assertEqual(len(self.look("def f (n : Nat) (xs : List U) : List U := match n, xs with\n"
                                       "  | k + 1, x :: r => (3 * x) :: f k r\n  | _, _ => []", header=LIST)), 1)
        table = "(t : roTable U8 @ x1 fixed 16) (x : U @ x0) returns x0 frame 0 keeps abi"
        self.assertEqual(self.look("def f (t : List U8) (x : U) : U := if t.length = 16 then x else x * 3",
                                   header=table), [])


if __name__ == "__main__":
    unittest.main()
