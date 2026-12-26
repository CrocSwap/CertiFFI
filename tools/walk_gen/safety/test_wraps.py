# SPDX-License-Identifier: Apache-2.0
"""Test the note about wrapping numbers: what it says, and what it stays silent about."""
import json
import os
import re
import resource
import shutil
import subprocess
import sys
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

    def test_a_theorem_goes_with_its_comment(self):
        """A comment in front of a theorem stayed alone in the text, and Lean could not read what came after it."""
        text = file("/-- First. -/\ntheorem a : 1 = 1 := rfl\n/-- The model. -/\ndef f (a : U) : U := a -- mark\n"
                    "/-- Last. -/\nprivate theorem b : 1 = 1 := rfl", "f", SCALAR)
        source, start = wraps.program(text, ["f"])
        body = source.encode()[start:].decode()
        self.assertNotIn("First", body)
        self.assertNotIn("Last", body)
        self.assertNotIn("theorem", body)
        self.assertIn("\ndef f (a : U) : U := a", body)
        self.assertEqual(body.index("def f"), text.index("def f"))

    def test_large_inputs_that_break_the_run(self):
        """No error in the text, but no result: once more with small inputs, and the message says so."""
        text = file("def f (a : U) : U := a", "f", SCALAR)
        for bad in ((134, ""), wraps.subprocess.TimeoutExpired("lean", 1)):
            with TemporaryDirectory() as tmp, patch.object(wraps, "_run", side_effect=[bad, (0, "DONE\tf\t4000\n")]):
                found = wraps.look(Path(tmp), text, ["f"], [])
                self.assertIn("def small : Bool := true", (Path(tmp) / "Wraps.lean").read_text())
            self.assertIs(found["small"], True)
            self.assertIn("only input numbers below 1024", wraps.message(found))
        with TemporaryDirectory() as tmp, patch.object(wraps, "_run", side_effect=[(1, "error: x"), (0, "DONE\tf\t4000\n")]):
            found = wraps.look(Path(tmp), text, ["f"], [])
        self.assertNotIn("small", found)
        self.assertIs(found["hint_b"], False)

    def test_message(self):
        place = dict(kind="decide", model="f", line=4, input="a = 3, b = 9", marked=False, text="a + b ≤ c",
                     facts=["true", "false", "12", "2"])
        found = dict(ran=True, inputs=4000, places=[place])
        text = wraps.message(found)
        self.assertIn("Input for which the sum wraps: a = 3, b = 9. "
                      "In the model and in the program the test is true", text)
        self.assertIn("would compare 12 with 2 and be false. This reads the numbers as unsigned. If they are signed in "
                      "your program, such as a C `int`, the exact number can be another one.", text)
        self.assertIn("-- wraps on purpose", text)
        self.assertIn("3 more places in `f`", wraps.message(found | dict(places=[place] * 6)))
        # HB-1: hints are counted apart, so they are not hidden behind wraps.
        hint = place | dict(kind="zero", facts=["false", "<", "a", "1"], text="a < 0")
        text = wraps.message(found | dict(places=[place] * 4 + [hint] * 5))
        self.assertEqual(text.count("is never true"), 3)
        self.assertIn("1 more place in `f`", text)
        self.assertIn("2 more hints in `f`", text)
        silent = wraps.message(found | dict(places=[]))
        self.assertIn("No wrapping found in + - * ^, `sum` or `BitVec.ofNat`, of the kinds that this check "
                      "looks for, on 4000 sample inputs", silent)
        self.assertIn("This note is not a proof. It does not report every case: for example, not `x + 1` at the "
                      "largest value or `x + 9` close to it, not `x - 100` for an unsigned `x` below 100, not a "
                      "number that `setWidth` cuts, and not bits lost by a shift. The proof does "
                      "not rest on samples: it covers every call that meets the conditions, also those for which the model wraps.",
                      silent)
        self.assertIn("This search for wrapping tried only 4000 sample inputs for each model. The check on wrapping does not report every case: for example, not `x + 9` close to the largest value. "
                      "The proof does not rest on samples: it covers every call that meets the conditions.",
                      wraps.message(found))
        marked = wraps.message(found | dict(places=[place | dict(marked=True)]))
        self.assertIn("NOTE  Marked by the author as `wraps on purpose`, with the line of the author file: f line 4 (a test changes its answer).", marked)
        self.assertIn("This note is not a proof.", marked)
        self.assertNotIn("Input for which", marked)
        for text in (silent, marked, wraps.message(found)):
            self.assertNotIn("rror", text)

    def test_an_input_of_another_model_is_named(self):
        """`mix` is unfolded in `mid`, too. A shorter input of `mid` must not stand there as if it were one of `mix`."""
        text = "def mix (a b : U) : U := a * 3 + b\ndef mid (x : U) : U := mix x 7\n"
        first = text.index("a * 3")
        row = "FOUND\t{}\tvalue\t%d\t%d\t{}\t9\t1\t3" % (first, first + 9)
        own, other = row.format("mix", "a = 3, b = 9"), row.format("mid", "x = 3")
        for log in (f"{own}\n{other}", f"{other}\n{own}"):
            place, = wraps.places(log, text, 0)
            self.assertIn("wraps: a = 3, b = 9. ", wraps._note(place))
        place, = wraps.places(other, text, 0)
        self.assertIn("in mix, line 1 of the author file. ", wraps._note(place))
        self.assertIn("wraps: x = 3 (input of mid, which uses mix). ", wraps._note(place))

    def test_arguments_without_a_name_are_counted(self):
        text = "def both : Option T → Option T → U\n  | some a, some b => a.len + b.len\n  | _, _ => 0\n"
        first = len(text[:text.index("a.len")].encode())
        def shown(given):
            place, = wraps.places(f"FOUND\tboth\tvalue\t{first}\t{first + 13}\t{given}\t9\t1\t32\n", text, 0)
            return place["input"]
        self.assertEqual(shown("input = some (kind 3, len 4), input = some (kind 3, len 5)"),
                         "first argument = some (kind 3, len 4), second argument = some (kind 3, len 5)")
        self.assertEqual(shown("input = [1, 2], n = 7, input = none"), "first argument = [1, 2], n = 7, third argument = none")
        for same in ("input = some (kind 3, len 4)", "a = 3, input = [1, 2]", "first array = [1], second array = [2], no overlap"):
            self.assertEqual(shown(same), same)

    def test_the_exact_number_is_read_as_unsigned(self):
        """M6a (D3968, R3 78e0): for a C `int` the exact number of the note can be another one."""
        place = dict(kind="value", model="f", line=3, input="a = [1], b = [2147483649]", marked=False, text="a - b",
                     facts=["-2147483648", "2147483648", "32"])
        self.assertIn("The exact number is -2147483648, in 32 bits it becomes 2147483648. This reads the numbers as "
                      "unsigned. If they are signed in your program, such as a C `int`, the exact number can be "
                      "another one.", wraps.message(dict(ran=True, inputs=4000, places=[place])))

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
        with TemporaryDirectory() as tmp:
            lake, pid = Path(tmp) / "lake", Path(tmp) / "pid"
            # The child holds no output, else the tool would wait for its end and find it gone. `end` says that nobody stopped lake.
            end = Path(tmp) / "end"
            lake.write_text(f"#!/bin/sh\nsleep 60 > /dev/null 2>&1 &\necho $! > {pid}.new\nmv {pid}.new {pid}\nwait\n"
                            f"echo > {end}\n")
            lake.chmod(0o755)
            # On a busy machine one second may end before the child is there. Only then a longer limit is tried.
            for seconds in (1, 4, 16):
                with patch.object(wraps, "SECONDS", seconds):
                    found = wraps.look(Path(tmp), file("def f (a : U) : U := a", "f", SCALAR), ["f"], [str(lake)])
                self.assertEqual(found, dict(ran=False, reason="TimeoutExpired"))
                if pid.exists():
                    break
            self.assertFalse(end.exists())
            child = int(pid.read_text())
            for _ in range(200):
                try:
                    os.kill(child, 0)
                except ProcessLookupError:
                    break
                time.sleep(0.1)
            else:
                self.fail("the child of lake is still there")

    def test_the_rules_stay_out_of_every_certificate(self):
        """The noting functions are implemented_by, which is fine only where nothing is proved. So the rules
        are run on their own after a pass, and no certified module may import them."""
        root = Path(wraps.__file__).resolve().parents[3]
        self.assertEqual(wraps.RULES.resolve().relative_to(root).parts[0], "tools")
        lakefile = (root / "lakefile.toml").read_text()
        self.assertTrue(re.findall(r"(?m)^globs = \[\"([^\"]+)\"", lakefile))
        self.assertTrue(all(g.startswith("CertiFFI.") for g in re.findall(r"(?m)^globs = \[\"([^\"]+)\"", lakefile)))
        imports = re.compile(r"(?m)^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?[\w.]*\bWraps\b")
        self.assertEqual([p for p in (root / "CertiFFI").rglob("*.lean") if imports.search(p.read_text())], [])

    def test_summary_has_the_note_only_after_a_pass(self):
        report = dict(stage="complete", status="pass", layout="Unit", symbol="f", abi="scalar",
                      accepted=dict(certificates=[dict(theorem="Unit.f.certified", model="f")], claims=["f: Scalar"]),
                      wraps=dict(ran=True, inputs=4000, places=[]))
        self.assertIn("No wrapping found", matrix.summary(report))
        self.assertTrue(matrix.summary(report).startswith("PASS"))
        self.assertNotIn("No wrapping found", matrix.summary(report | dict(status="gap")))
        # In a proof by hand nobody else looked at the model, so a missing check stands at the top.
        lost = report | dict(wraps=dict(ran=False, reason="x"))
        self.assertIn(matrix.BY_HAND + matrix.NO_WRAPS, matrix.summary(lost | dict(by_hand=True)))
        self.assertNotIn(matrix.NO_WRAPS, matrix.summary(lost))
        self.assertNotIn(matrix.NO_WRAPS, matrix.summary(report | dict(by_hand=True)))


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

    def test_a_partial_sum_is_not_called_the_exact_number(self):
        """D4156: in a loop, and after an earlier wrap, the number belongs to one step."""
        for body, header, step in (
                ("def f (xs : List U) : U := xs.foldl (· + ·) 0", LIST, True),
                ("def f (xs : List U) : U := xs.foldl (fun s x => s + 2 * x) 0", LIST, None),
                ("def go : List U → U\n  | [] => 0\n  | x :: xs => x + go xs\ndef f (xs : List U) : U := go xs", LIST, True),
                ("def f (a b : U) : U :=\n  let s := a * b\n  s * a", SCALAR.replace(" (limit : U @ x2)", ""), None),
                # The first product is always cut, so the second one never starts from an exact number.
                ("def cut (a : U) : U := (a ||| 2) * 18446744073709551615\ndef f (a b : U) : U := cut a * b",
                 SCALAR.replace(" (limit : U @ x2)", ""), True),
                # Here `BitVec.ofNat` always cuts (R1).
                ("def f (a b : U) : U := BitVec.ofNat 64 (a.toNat + 2 ^ 64) * b",
                 SCALAR.replace(" (limit : U @ x2)", ""), True),
                ("def f (xs : List U) : U := xs.sum", LIST, False),
                ("def f (a b : U) : U := a * b", SCALAR.replace(" (limit : U @ x2)", ""), False),
                ("def f (a b : U) : U := a ^ 3 + b", SCALAR.replace(" (limit : U @ x2)", ""), False)):
            with self.subTest(body):
                found = self.look(body, "f", header)
                notes = [wraps._note(p) for p in found if p["kind"] == "value"]
                self.assertTrue(notes, found)
                for note in notes[-1:] if step is not None else ():
                    self.assertEqual("At one step the number is" in note, step, note)
                    self.assertEqual("The exact number is" in note, not step, note)
                print(body.splitlines()[-1], *notes, sep="\n  ") if os.environ.get("SHOW") else None

    def test_types_that_lean_finds_late(self):
        header = "(xs : roArray U32 @ x0 length x1) returns x0 frame 0 keeps abi"
        for body in ("(xs.foldl (· + ·) 0).setWidth 64", "(List.foldl (fun s x => s + x) 0 xs).setWidth 64",
                     "let s := xs.foldl (· + ·) 0; s.setWidth 64"):
            place, = self.look("def f (xs : List U32) : U := " + body, header=header)
            self.assertEqual((place["kind"], place["facts"][1:]), ("value", ["0", "32", "step"]), body)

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
            self.assertIn(f"Not checked: `{test}` in f, line 5 of the author file. This form is often a range test that wraps on "
                          f"purpose. For `balance` below {c} the difference wraps. Check that you mean this.\n"
                          "No other wrapping found in + - * ^", text)
        # A name that is not plain stays as written, between backticks; x - 0 gets no note.
        place, = self.look("def g (x : U) : U := x\ndef f (a b limit : U) : U := if g a - 100 >= 50 then 1 else 0")
        self.assertIn("For `g a` below 100 the difference wraps.", wraps.message(dict(ran=True, inputs=1, places=[place])))
        self.assertEqual(self.look("def f (a b limit : U) : U := if a - 0 >= 5 then 1 else 0"), [])
        # Through brackets and a `let` name (R1 1395): the let at the comparison, with the parts as Lean shows them.
        for body, shown, line in (("if (a - 100) >= 50 then 1 else 0", "(a - 100) >= 50", 6),
                                  ("let d := a - 100\n  if d >= 50 then 1 else 0", "d >= 50", 7)):
            place, = self.look(f"def f (a b limit : U) : U :=\n  {body}")
            text = wraps.message(dict(ran=True, inputs=1, places=[place]))
            self.assertIn(f"Not checked: `{shown}` in f, line {line} of the author file. This form is often a range test that wraps on "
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
        place, = self.look("def f (a b limit : U) : U := if a - 48 <= 9 then 1 else 0 -- wraps on purpose")
        self.assertEqual((place["kind"], place["marked"]), ("skip", False))
        # At most three for each definition, then how many more.
        body = "def f (a b limit : U) : U :=\n" + "".join(
            f"  if a - {c} >= 9 then {c} else\n" for c in (10, 20, 30, 40, 50)) + "  0"
        found = self.look(body)
        self.assertEqual([p["kind"] for p in found], ["skip"] * 5)
        text = wraps.message(dict(ran=True, inputs=1, places=found))
        self.assertEqual(text.count("Not checked:"), 3)
        self.assertIn("\n2 more like this in result.json.\n", text)
        self.assertEqual([p["kind"] for p in self.look("def f (a b limit : U) : U := if a - b > 0 then 1 else 0")],
                         ["decide"])
        self.assertEqual(self.look("def f (a b limit : U) : U := if a > 100 then 1 else 0"), [])

    def test_wraps_below_a_division_a_carry_test_and_a_let(self):
        """Cases R1 found: the wrap of a + b below / 2, of a product inside a carry test, and of b - 1 named by a let."""
        for body in ("(a + b) / 2 + 1", "if (a + b) / 2 ≤ limit then 1 else 0", "if a + b * limit < a then 0 else 1",
                     "let last := b - 1\n  if a < last then 1 else 0"):
            self.assertTrue(self.look(f"def f (a b limit : U) : U :=\n  {body}"), body)
        # A chain of let names, and in a carry or range test the place of the operand that wraps.
        self.assertTrue(self.look("def f (a b limit : U) : U :=\n  let x := b - 1\n  let y := x\n  if a < y then 1 else 0"))
        for body, operand in (("if a + b * limit < a then 0 else 1", "b * limit"),
                              ("if a * b - 48 ≤ 9 then 1 else 0", "a * b")):
            found = self.look(f"def f (a b limit : U) : U := {body}")
            place, = [p for p in found if p["kind"] != "skip"]
            self.assertEqual((place["kind"], place["text"]), ("value", operand), body)
            # A range test with written numbers is also named as not checked (NW-1).
            self.assertEqual([p["kind"] for p in found if p["kind"] == "skip"], ["skip"] * ("48" in body), body)
        # x + -1 means x - 1: no wrap for a in both readings at once.
        for body in ("a + -1", "-1 + a"):
            self.assertEqual(self.look(f"def f (a b limit : U) : U := {body}"), [], body)

    def test_hints_in_the_approved_words(self):
        """Hints A, B and C (Doug D3846). They are no wrapping numbers: the last line still says none was found."""
        def note(place):
            return wraps.message(dict(ran=True, inputs=1, places=[place]))
        for body, words in (
                ("if a < 0 then 1 else 0", "NOTE  `a < 0` in f, line 5 of the author file, is never true, because `<` reads words as "
                 "unsigned numbers. This pass is about the model with that meaning. If `a` itself is the "
                 "signed number that you mean, write `a.toInt < 0` and run the tool again."),
                ("if a >= 0 then 1 else 0", "is always true, because `>=` reads words as unsigned numbers"),
                ("if 0 > a + b then 1 else 0", "write `0 > (a + b).toInt` and run the tool again. That test looks "
                 "at the sign of the wrapped sum, and that can be wrong when the exact sum does not fit."),
                # D3914: a difference of two simple parts gets the order itself, both mirrored forms.
                ("if a - b < 0 then 1 else 0", "is never true, because `<` reads words as unsigned numbers. This "
                 "pass is about the model with that meaning. If you meant \"a is smaller than b\", write `a < b` "
                 "for unsigned numbers or `a.slt b` for signed ones, and run the tool again. Choose by what was "
                 "asked for, not by what passes. `(a - b).toInt < 0` is a different test: it looks at the sign of "
                 "the wrapped difference, and that can be wrong when the exact difference does not fit."),
                ("if 0 > a - b then 1 else 0", "If you meant \"a is smaller than b\", write `a < b`"),
                ("if 0 ≤ a - b then 1 else 0", "is always true, because `≤` reads words as unsigned numbers. This "
                 "pass is about the model with that meaning. If you meant \"a is at least b\", write `b ≤ a` for "
                 "unsigned numbers or `b.sle a` for signed ones, and run the tool again. Choose by what was asked "
                 "for, not by what passes. `0 ≤ (a - b).toInt` is a different test"),
                ("if a - b >= 0 then 1 else 0", "write `b ≤ a` for unsigned numbers or `b.sle a` for signed ones"),
                ("if a * b < 0 then 1 else 0", "write `(a * b).toInt < 0` and run the tool again. That test looks at "
                 "the sign of the wrapped product, and that can be wrong when the exact product does not fit."),
                ("if 0 ≤ b then 1 else 0", "is always true, because `≤` reads"),
                # R1: sign and word come from Lean's reading, not from the first sign in the text.
                ("if a <<< 1 < 0 then 1 else 0", "write `(a <<< 1).toInt < 0`"),
                ("if a >>> 63 >= 0 then 1 else 0", "because `>=` reads words as unsigned numbers. This pass is about "
                 "the model with that meaning. If `a >>> 63` itself is the signed number that you mean, write "
                 "`(a >>> 63).toInt >= 0` and run the tool again.\nNo wrapping"),
                ("if (if a < b then a else b) < 0 then 1 else 0", "write `(if a < b then a else b).toInt < 0`"),
                ("if a < 0#64 then 1 else 0", "write `a.toInt < 0` and run"),
                # HB-3: a name of its own gets the condition and no limit; a sign in brackets is not the top sign.
                ("let d := a - b\n  if d < 0 then 1 else 0", "If `d` itself is the signed number that you mean, write "
                 "`d.toInt < 0` and run the tool again.\nNo wrapping"),
                ("if (a + b) / 2 < 0 then 1 else 0", "write `((a + b) / 2).toInt < 0` and run the tool again.\nNo")):
            # A wrap in the test is named beside the hint (RV-15); the hint alone says that none was found.
            place, = [p for p in self.look(f"def f (a b limit : U) : U := {body}") if p["kind"] == "zero"]
            self.assertIn(words, note(place))
            self.assertIn("No wrapping found", note(place))
            top = body.replace("(a + b) / 2", "")
            self.assertEqual("That test looks at" in note(place), any(s in top for s in (" + ", " * ", "<<<")), body)
        # R1: each written `-` has its own place, so the note quotes the subtraction and not the whole sum.
        for body in ("a.toNat - b.toNat + limit.toNat", "(a.toNat - b.toNat) * 2"):
            found = self.look(f"def f (a b limit : U) : U := BitVec.ofNat 64 ({body})")
            self.assertEqual([p["text"] for p in found if p["kind"] == "floor"], ["a.toNat - b.toNat"], body)
        texts = [p["text"] for p in self.look("def f (a b limit : U) : U := BitVec.ofNat 64 "
                                                "(a.toNat - b.toNat - limit.toNat)")]
        self.assertIn("a.toNat - b.toNat - limit.toNat", texts)
        self.assertTrue(set(texts) <= {"a.toNat - b.toNat", "a.toNat - b.toNat - limit.toNat"}, texts)
        place, = self.look("def f (a b limit : U) : U := BitVec.ofNat 64 (a.toNat - b.toNat)")
        a, b = (int(x.split(" = ")[1]) for x in place["input"].split(", ")[:2])
        self.assertEqual((place["kind"], place["facts"]), ("floor", [str(a - b)]))
        self.assertIn(f"NOTE  `a.toNat - b.toNat` in f, line 5 of the author file. For some inputs the second number is larger, for "
                      f"example {place['input']}. On natural numbers the result is then 0, not {a - b}, and this pass "
                      "is about the model with that 0. Is that what you want?", note(place))
        for body, d in (("xs[40]!", "0"), ("(xs[40]?).getD 7", "7"), ("xs.getD 40 9", "9")):
            place, = self.look(f"def f (xs : List U) : U := {body}", header=LIST)
            self.assertEqual((place["kind"], place["facts"]), ("default", [d]), body)
            self.assertIn(f". For some inputs there is no such element, for example {place['input']}. The model then "
                          f"uses {d}, and this pass is about the model with that {d}. Is that what you want?", note(place))
        # No hint where nothing is missing or nothing stops at 0, and none for an option of the model's own.
        for body in ("if a > 0 then 1 else 0", "BitVec.ofNat 64 (a.toNat + b.toNat - b.toNat)",
                     "(if a = b then some a else none).getD limit"):
            self.assertEqual([p["kind"] for p in self.look(f"def f (a b limit : U) : U := {body}")], [], body)

    def test_proofs_of_termination_see_plain_numbers(self):
        """A measure with a subtraction, and a recursive call on n - 1: the rules leave their proofs working."""
        body = ("def up (i n : Nat) (a : U) : U := if i < n then up (i + 1) n (a ^^^ 1) else a\n"
                "termination_by n - i\n"
                "def down (n : Nat) (a : U) : U := if h : n = 0 then a else down (n - 1) (a ^^^ 3)\n"
                "def f (a b limit : U) : U := up 0 (limit.toNat % 8) (down (b.toNat % 8) a)")
        self.assertEqual(self.look(body), [])

    def test_hint_a_keeps_the_wrap_and_the_mark_keeps_the_hints(self):
        """D3911. RV-15: hint A stands beside the comparison with exact numbers, so a wrap in the test is still
        named. RV-6: a mark `wraps on purpose` silences wraps, not the hints."""
        for body, kinds in (("if a - b < 0 then 1 else 0", ["decide", "zero"]),
                            ("if 0 > a + b then 1 else 0", ["value", "zero"])):
            found = self.look(f"def f (a b limit : U) : U := {body}")
            self.assertEqual(sorted(p["kind"] for p in found), kinds, body)
            text = wraps.message(dict(ran=True, inputs=1, places=found))
            self.assertIn("is never true", text)
            self.assertNotIn("No wrapping found", text)
            self.assertIn("If the wrapping is meant, write `-- wraps on purpose` on the line, or on the line of the def "
                          "for all of it. This does not answer the other notes. This search", text)
        body = ("def f (a b limit : U) : U := -- wraps on purpose\n"
                "  if a < 0 then 1\n"
                "  else a + b")
        found = self.look(body)
        text = wraps.message(dict(ran=True, inputs=1, places=found))
        self.assertIn("`a < 0` in f, line 6 of the author file, is never true", text)
        self.assertIn("Marked by the author as `wraps on purpose`, with the line of the author file: f line 7.", text)

    def test_quotes_in_a_definition_with_a_proof_and_without_hint_b(self):
        """R1 1395: in a definition with a proof, and in the run without hint B, each note quotes its own text on
        its own line, and a range test is still named."""
        proof = "(if h : a.toNat < 5 then 1 else 2)"
        force = "\ndef g (a : U) : U := let k : Fin (5 - 1) := 3; a ^^^ BitVec.ofNat 64 k.val"
        for extra, b in (("", True), (force, False)):
            for test, sign in (("a + b < 0", "<"), ("0 > a - b", ">"), ("a + b <= limit", None),
                               ("a - 100 >= 50", None)):
                line = f"  if {test} then {proof} else 0"
                with TemporaryDirectory() as tmp:
                    found = wraps.look(Path(tmp), file(f"def f (a b limit : U) : U :=\n{line}{extra}", "f", SCALAR),
                                       ("f",), [])
                self.assertEqual((found["ran"], found["hint_b"]), (True, b), test)
                self.assertTrue(found["places"], test)
                for p in found["places"]:
                    self.assertEqual((p["model"], p["line"]), ("f", 6), (test, p))
                    self.assertIn(p["text"], line, (test, p))
                    if p["kind"] == "zero":
                        self.assertEqual(p["facts"][1], sign, test)
                text = wraps.message(dict(ran=True, inputs=1, places=found["places"]))
                if "100" in test:
                    self.assertIn("Not checked: `a - 100 >= 50` in f, line 6 of the author file.", text)

    def test_hint_b_stays_out_of_a_definition_with_a_proof(self):
        """A search whose decreasing_by reads the body's own `hi - lo` (from a stored author file): hint B would
        hide the subtraction from omega. Outside such a definition hint B still speaks."""
        body = ("def seek (xs : List U) (k : U) (lo hi : Nat) : Nat :=\n"
                "  if lo < hi then\n"
                "    let m := lo + (hi - lo) / 2\n"
                "    if (xs[m]?.getD 0).toNat < k.toNat then seek xs k (m+1) hi else seek xs k lo m\n"
                "  else lo\n"
                "termination_by hi - lo\n"
                "decreasing_by all_goals omega\n"
                "def f (a b limit : U) : U := BitVec.ofNat 64 (seek [a, b] limit 0 2)")
        self.assertTrue({p["kind"] for p in self.look(body)} <= {"default"})
        self.assertEqual([p["kind"] for p in self.look("def f (a b limit : U) : U := BitVec.ofNat 64 (a.toNat - b.toNat)")],
                         ["floor"])

    def test_safe_indexes_still_run(self):
        """R1's ordinary ways to write a safe index ran before hint B; they still run, with or without a proof."""
        for body in ("if h : a.toNat < xs.length - 1 then xs[a.toNat + 1] else 0",
                     "if h : 0 < xs.length then xs[xs.length - 1] else 0",
                     "if h : 0 < xs.length then xs[xs.length - 1]'(by omega) else 0",
                     "if h : a.toNat < xs.length then xs[xs.length - 1 - a.toNat]'(by omega) else 0",
                     "(List.finRange (xs.length - 1)).foldl (fun s i => s ^^^ xs[i.val]'(by omega)) 0"):
            found = self.look(f"def f (xs : List U) (a : U) : U := {body}",
                              header="(xs : roArray U @ x0 length x1) (a : U @ x2) returns x0 frame 0 keeps abi")
            self.assertEqual([p["kind"] for p in found if p["kind"] == "floor"], [], body)

    def test_a_program_that_fails_with_hint_b_runs_without_it(self):
        """Lean must reduce `5 - 1` to find `NeZero` for the literal; with hint B it cannot, so the rules run once more."""
        with TemporaryDirectory() as tmp:
            text = file("def f (a b limit : U) : U := let k : Fin (5 - 1) := 3; a ^^^ BitVec.ofNat 64 k.val",
                        "f", SCALAR)
            found = wraps.look(Path(tmp), text, ("f",), [])
        self.assertEqual((found["ran"], found["hint_b"]), (True, False))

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
        # A Python process of its own, so that its largest child is this Lean run and no earlier test's (linecert
        # ef3a: RUSAGE_CHILDREN of the test process counts every Lean before it).
        probe = ("import json, resource, sys\nfrom pathlib import Path\nfrom tempfile import TemporaryDirectory\n"
                 "from walk_gen.safety import wraps\nwith TemporaryDirectory() as tmp:\n"
                 "    ran = wraps.look(Path(tmp), sys.stdin.read(), ['f'], [])['ran']\n"
                 "print(json.dumps([ran, resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss]))\n")
        done = subprocess.run([sys.executable, "-c", probe], input=text, capture_output=True, text=True, check=True,
                              cwd=Path(__file__).resolve().parents[2])
        ran, largest = json.loads(done.stdout.splitlines()[-1])
        # Small inputs do not need much memory.
        self.assertTrue(ran)
        # The largest child, in KiB. Without the limit it grows until the time is over.
        self.assertLess(largest, 5 << 20)

    def test_a_model_that_takes_as_many_steps_as_an_input_says(self):
        """fan-gallery's zstd_ipow: `x ^ n` for a random 64-bit n ends Lean with a stack overflow."""
        with TemporaryDirectory() as tmp:
            found = wraps.look(Path(tmp), file("def f (a b limit : U) : U := a ^ b.toNat", "f", SCALAR), ("f",), [])
        self.assertEqual((found["ran"], found.get("small")), (True, True))
        self.assertEqual([(p["kind"], p["text"]) for p in found["places"]], [("value", "a ^ b.toNat")])
        number, word, bits, *_ = found["places"][0]["facts"]
        self.assertEqual((int(number) % 2 ** 64, bits), (int(word), "64"))

    def test_powers_with_an_exponent_from_the_input(self):
        """They were never looked at, and the message still said that no `^` wraps."""
        for body, text in (("a ^ (b.toNat % 70)", None), ("limit * a ^ (b.toNat % 70) + 1", None),
                           ("BitVec.ofNat 64 ((a ^ (b.toNat % 70)).toNat / 3)", "a ^ (b.toNat % 70)"),
                           ("let p := a ^ (b.toNat % 70)\n  p ^^^ 1", "a ^ (b.toNat % 70)")):
            found = self.look(f"def f (a b limit : U) : U :=\n  {body}")
            self.assertIn(("value", text or body), [(p["kind"], p["text"]) for p in found], body)
        for body in ("(a &&& 1) ^ (b.toNat % 70)", "(2 : U) ^ (b.toNat % 64)"):
            self.assertEqual(self.look(f"def f (a b limit : U) : U := {body}"), [], body)
        # Powers of natural numbers do not wrap, and a comparison keeps its rule.
        self.assertEqual(self.look("def f (a b limit : U) : U := if 2 ^ (b.toNat % 70) < a.toNat then 1 else 0"), [])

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
