# SPDX-License-Identifier: Apache-2.0
"""What the compiled definitions change in the notes, on generated definitions, with Lean (D4113).

`kept_notes.json` guards the search in the text. accept.lean then reads the compiled definitions, and its facts replace a
part of what the search found. So a sign that accept.lean does not see would take a true note away, and no test without
Lean can show that. `compiled_notes.json` has every note that goes and every note that comes. Another one fails the test.
If it is meant, read the list that the test prints, then write the file again, from the folder `tools`:
    python3 -B -m walk_gen.safety.test_notes_compiled --write
"""
import json
from pathlib import Path
import re
import sys
import unittest

from . import matrix, test_accept, test_notes_kept as kept

STORED = Path(__file__).with_name("compiled_notes.json")
VALUES = [*kept.VALUES, "decide (a < b → a ≠ b)", "xs.all fun z => decide (z < a → z ≠ 0)", "decide (a / b = 3 → a ≠ b)",
          "decide ((a - b).toInt < 0 → a ≠ b)", "(xs.filter fun z =>\n    z < a).length", "a.toInt.tdiv b.toInt",
          "(xs.map fun z => if z.toInt < 0 then z.setWidth 64 else 0).sum", "(x.signExtend 64 - y.signExtend 64).toInt < 0",
          "(a.signExtend 64 - b.signExtend 64).toInt < 0", "a % 7 + (b >>> 16)", "(xs.filter fun z => (z - a).toInt < 0).length",
          "xs.foldl (fun m z => if z > m then z else m) a", "(List.range 32).countP (fun k => a.getLsbD k) % 2"]
PLACES = [kept.PLACES[k] for k in (0, 2, 3, 4, 7)]
# These do not compile in this place.
NOT = {"(a.toInt - xs.size) % 2", "1 <<< a - 1"}
NOT_IN_MAP = {"(a >>> 3).setWidth 8", "(a.toInt + b.toNat) / 2", "(a.toInt + xs.length) / 2", "a >>> 3", "a % 7 + (b >>> 16)"}
HEAD = test_accept.HEAD + "abbrev U32 := BitVec 32\nabbrev U8 := BitVec 8\nabbrev I32 := BitVec 32\n"


def said(report):
    """The notes and lines of a report, short and in a fixed order."""
    signs = report["unsigned"].split("The tool can't")[0].split("For the")[0]
    return sorted([re.sub(r", line \d+ of the author file,|, as Lean reads it,", "", n).split(" at the sign")[0] for n in report["signs"]]
                  + [f"{p['kind']} {p['text']}" for p in report["own"]] + [f"signs {s}" for s in re.findall(r"`([^`]*)`", signs)]
                  + ["rounds"] * report["rounds"] + ["divides"] * report["divides"])


def changes(place):
    """{value: (gone, new)} for the values that the compiled definitions change in this place."""
    values = [v for v in VALUES if v not in NOT and not ("fun a" in place and v in NOT_IN_MAP)]
    one = [kept.definition(v, place, name=f"f{k}") for k, v in enumerate(values)]
    text = HEAD + "".join(one) + "def get {α : Type} (_ : α) : U := 0\n" + "".join(
        f"def u{k} (x : U) : U := x + get f{k}\n" for k in range(len(values)))
    lean = test_accept.AcceptTests("test_accept")
    lean.setUp()
    try:
        # One file and one certify line for each definition, so that Lean starts only a few times.
        lean.build(text + test_accept.ONE + test_accept.cert("plusOne"))
        facts = lean.answer(text + "".join(test_accept.cert(f"u{k}").replace("Demo.bump", f"Demo.b{k}")
                                           for k in range(len(values))))["meaning"]
    finally:
        lean.doCleanups()
    out = {}
    for value, definition, fact in zip(values, one, facts, strict=True):
        if fact is None:
            raise AssertionError(f"no facts for {value!r}")
        alone = HEAD + definition
        old = dict(unsigned=matrix.unsigned(alone), divides=matrix.divides(alone), rounds=matrix.divides_integers(alone),
                   signs=matrix.sign_notes(alone), own=matrix.own_lines(alone))
        before, after = said(old), said(old | matrix.from_compiled(alone, [fact], old))
        gone, new = [n for n in before if n not in after], [n for n in after if n not in before]
        if gone or new:
            out[value] = [gone, new]
    return out


@unittest.skipUnless(test_accept.READY, "build CertiFFI.Card.Entry.CallSafety.ExitCertify first")
class CompiledNotesTests(unittest.TestCase):
    maxDiff = None

    def check(self, number):
        place = PLACES[number]
        self.assertEqual(changes(place), json.loads(STORED.read_text())[place], "[notes that go, notes that come]")

    def test_alone(self):
        self.check(0)

    def test_in_a_condition(self):
        self.check(1)

    def test_below_a_name(self):
        self.check(2)

    def test_beside_another_name(self):
        self.check(3)

    def test_in_a_function(self):
        self.check(4)


if __name__ == "__main__":
    if sys.argv[1:] == ["--write"]:
        STORED.write_text(json.dumps({place: changes(place) for place in PLACES}, ensure_ascii=False, indent=1) + "\n")
    else:
        unittest.main()
