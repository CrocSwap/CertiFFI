# SPDX-License-Identifier: Apache-2.0
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from . import matrix, value_loop
from .value_tactic import definitions, fuel, reachable, tactic

HEAD = """abbrev U32 := BitVec 32
def unused (n : Nat) : Nat := n
"""
FUEL = HEAD + """def steps (xs : List U32) (k : U32) (lo hi : Nat) : Nat → Nat
  | 0 => lo
  | fuel + 1 =>
    if lo < hi then
      let m := lo + (hi - lo) / 2
      if xs[m]?.getD 0 < k then steps xs k (m + 1) hi fuel
      else steps xs k lo m fuel
    else lo
def search (xs : List U32) (k : U32) (lo hi : Nat) :=
  steps xs k lo hi (hi - lo)
def answer (xs : List U32) (k : U32) : BitVec 64 :=
  BitVec.ofNat 64 (search xs k 0 xs.length)
"""
TAIL = """layout Demo from image using AAPCS64
certify Demo.o07 (xs : roArray U32 @ x0 length x1) (k : U32 @ x2)
  returns x0 frame 0 keeps abi
  loop (lo hi) invariant (search xs k lo hi = search xs k 0 xs.length) decreases (hi - lo)
  models answer
"""
DIRECT = HEAD + """/- def hidden (n : Nat) := n -/
namespace Pure
def search (xs : List U32) (k : U32) (lo hi : Nat) : Nat :=
  if lo < hi then search xs k (lo + 1) hi else lo
termination_by hi - lo
end Pure
open Pure
def answer (xs : List U32) (k : U32) : BitVec 64 := BitVec.ofNat 64 (search xs k 0 xs.length)
"""


class ValueTactic(unittest.TestCase):
    def test_definitions(self):
        self.assertEqual(list(definitions(FUEL + TAIL)), ["unused", "steps", "search", "answer"])
        self.assertEqual(list(definitions(DIRECT + TAIL)), ["unused", "Pure.search", "answer"])
        self.assertEqual(reachable("answer", definitions(FUEL)), ["answer", "search", "steps"])

    def test_fuel(self):
        defs = definitions(FUEL + TAIL)
        self.assertEqual(fuel("search", defs), ("steps", "xs k lo hi", "hi - lo",
                         "(xs : List U32) (k : U32) (lo hi : Nat)", "xs k lo hi"))
        for name in ("unused", "steps", "answer"):
            self.assertIsNone(fuel(name, defs))
        self.assertIsNone(fuel("Pure.search", definitions(DIRECT)))

    def test_layout_first(self):
        """A definition ends where the certify line starts."""
        head, tail = TAIL.split("\n", 1)
        body, model = FUEL.split("def search")
        search, answer = ("def search" + model).split("def answer")
        late = head + "\n" + body + search + tail.replace("models answer", "models search")
        defs = definitions(late)
        self.assertEqual(defs["search"][1], ":=\n  steps xs k lo hi (hi - lo)")
        self.assertIsNotNone(fuel("search", defs))
        self.assertEqual(definitions(head + "\n" + FUEL + tail), definitions(FUEL + TAIL))

    def test_author(self):
        source = matrix.author(FUEL + TAIL, "Test", 1)[0]
        self.assertIn("grind [search, answer, steps, BitVec.toInt_eq_toNat_cond]", source)
        self.assertIn("hi - lo ≤ fuelN → hi - lo ≤ fuelM", source)
        self.assertNotIn("unused,", source)
        self.assertTrue(source.endswith("| skip\n"))
        self.assertNotIn("enough", matrix.author(DIRECT + TAIL, "Test", 1)[0])
        self.assertIn("Pure.search.eq_def", matrix.author(DIRECT + TAIL, "Test", 1)[0])
        proof = FUEL + TAIL.rstrip() + " by\n    exact proof\n"
        self.assertTrue(matrix.author(proof, "Test", 2)[0].endswith(proof))

    def test_columns(self):
        """Lean refuses a tactic block whose tactics start in different columns."""
        source = matrix.author(FUEL + TAIL, "Test", 1)[0]
        block = source[source.index("| (\n"):source.index("\n        | skip")].splitlines()[1:]
        columns = {}
        for line in block:
            columns.setdefault(len(line) - len(line.lstrip()), []).append(line.split()[0])
        self.assertEqual(columns[10], ["try", "have", "have", "have", "grind"])
        self.assertEqual(columns[12], ["intro", "induction", "fun", "fun"])
        self.assertEqual(set(columns), {10, 12, 14})
        self.assertEqual(source.count("("), source.count(")"))

    def test_goals_after_a_timeout(self):
        """The short proof is run for its goals only. The run still fails."""
        calls = []

        def record(out, key, command, report):
            calls.append((key, command))
            report["value_goals"] = "⊢ goal"
            raise RuntimeError("Goals exited 1")

        with TemporaryDirectory() as tmp, patch.object(matrix, "record_command", record):
            report = {}
            matrix.show_goals(Path(tmp), FUEL + TAIL, "Test", ["lake"], report)
            shown = (Path(tmp) / "goals/Author.lean").read_text()
        self.assertNotIn("grind", shown)
        self.assertIn(FUEL + TAIL, shown)
        self.assertEqual([key for key, _ in calls], ["Goals"])
        self.assertEqual(report, {"value_goals": "⊢ goal"})

    def test_goals_of_a_struct_after_a_timeout(self):
        text = ("layout Demo from image using AAPCS64\n  struct Token size 8 [kind : U8 @ 0, len : U32 @ 4]\n"
                "def model (t : Token) : BitVec 32 := t.len\n"
                "certify Demo.f (t : roStruct Token @ x0) returns U32 @ x0 frame 0 keeps abi models model")
        with TemporaryDirectory() as tmp, patch.object(matrix, "record_command"):
            out = Path(tmp)
            matrix.show_goals(out, text, "Test", ["lake"], {}, {"f": 4})
            self.assertEqual((out / "goals/Author.lean").read_text(), matrix.author(text, "Test", 1, {"f": 4}, short=True)[0])
            # The file for pass 2 takes the goal from the second log if the first one has none.
            open_goal = "Author.lean:9:4: error: unsolved goals\n⊢ t.kind = t.len\n"
            (out / "Author.log").write_text("Author.lean:9:4: error: (deterministic) timeout at `whnf`\n")
            self.assertEqual(matrix.full_goals(out), "")
            (out / "Goals.log").write_text(open_goal)
            self.assertIn("⊢ t.kind = t.len", matrix.full_goals(out))

    def test_exhausted(self):
        for log, want in (("error: Author.lean:1:2: (deterministic) timeout at `whnf`", True),
                          ("error: Author.lean:1:2: maximum recursion depth has been reached", True),
                          ("error: Author.lean:1:2: unsolved goals", False),
                          ("error: Author.lean:1:2: Type mismatch", False)):
            self.assertIs(matrix.exhausted(log), want)
        # A timeout after a mismatch follows from it: the first error decides.
        after = ("error: Gen/Image.lean:9:4: Application type mismatch: The argument\n  l1\nhas type\n  A\n"
                 "error: Gen/Image.lean:9:9: maximum recursion depth has been reached")
        self.assertFalse(matrix.exhausted(matrix.leading_error(after)))
        self.assertTrue(matrix.exhausted(matrix.leading_error("error: Gen/Image.lean:9:4: (deterministic) timeout at `whnf`")))
        report = {"status": "command_failed", "stage": "Author", "attempt": 1, "value_goals": "⊢ goal"}
        self.assertNotIn("budget", matrix.summary(report))
        self.assertTrue(matrix.summary(report | {"exhausted": True}).startswith(matrix.NOT_PASSED + "The default proof ran out"))

    def test_no_function(self):
        text = TAIL.replace("search xs k lo hi = search xs k 0 xs.length", "lo ≤ hi")
        interface, = value_loop.interfaces(text)[1].values()
        self.assertNotIn("grind", tactic(text, interface, "answer"))


if __name__ == "__main__":
    unittest.main()
