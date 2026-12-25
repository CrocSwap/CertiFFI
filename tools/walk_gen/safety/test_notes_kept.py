# SPDX-License-Identifier: Apache-2.0
"""No change may lose a note of the pass message without a word (D4096). Two repairs of the text search did.

`kept_notes.json` has, for each generated definition, the notes that it gets. A lost or a new note fails the test. If it is
meant, read the list that the test prints, then write the file again, from the folder `tools`:
    python3 -B -m walk_gen.safety.test_notes_kept --write
"""
import json
from pathlib import Path
import re
import sys
import unittest

from walk_gen.safety import matrix

KEPT = Path(__file__).with_name("kept_notes.json")
HEAD = "abbrev U32 := BitVec 32\nlayout Demo from image using AAPCS64\n"
ARGUMENTS = "(a b : U32) (x y : U) (i j : I32) (n : Nat) (xs : List U32)"
VALUES = """(a - b).toInt < 0|0 > (a - b).toInt|(a - b).toInt >= 0|0 ≤ (a - b).toInt|(a - b).slt 0|(a - b).msb|(a - b) >>> 31
(a - b) >>> 7|(x - y) >>> 63|(a - b).toInt ≤ -1|(a + b - 1).toInt < 0|BitVec.slt (a - b) 0#32|(0#32).slt (a - b)|(a - 5).toInt < 0
x.setWidth 32|(x + y).setWidth 32|x.truncate 8|BitVec.setWidth 16 a|xs[0]!.setWidth 8|(a >>> 3).setWidth 8|a.setWidth 64|i.setWidth 64
i.signExtend 64|(i + j).setWidth 64|BitVec.zeroExtend 64 i
a - 100|x - 1|a - 0x10|1 <<< a - 1|a + b - 5|(a - 7) * 3|n - 1|a - 010
a.toInt / 2|(a.toInt + b.toInt) / 2|(xs.foldl (fun s x => s + x.toInt) 0) / 4|(a.toInt + xs.length) / 2|(a.toInt - xs.size) % 2
(a.toInt + b.toNat) / 2|(Int.natAbs a.toInt - b.toInt) / 2|(max a.toInt 0) / 2|(xs.filter (fun x => x.toInt < 0)).length / 2
(xs.countP (fun x => x.toInt < 0)) % 2|((xs.filter (fun x => x.toInt < 0)).length + 1) / 2|(Int.toNat (a.toInt - 1)) / 2
(a.toInt.natAbs + b.toInt.natAbs) / 2|a.toInt.natAbs / 2|((xs.map (·.toInt)).sum) / 2|(a.toInt - 32) * 5 / 9
a / b|a / 10|a % b|a.toNat / 10|a.udiv b|a.sdiv b|a.smod 3|xs.length / 2|a / (b + 1)|x / 0
a < b|a ≤ 5|a.toNat < b.toNat|a.toInt < b.toInt|a.ult b|a.slt b|a >>> 3|a.sshiftRight 3|(xs.filter (· < a)).length
(xs.filter (fun x => x < a)).length|xs.length < n|(xs.any (fun x => x ≥ a))|if a < b then a - 9 else x.setWidth 32
a &&& b|a + b|a ^^^ 5""".replace("\n", "|").split("|")
# The same reading where the numbers are fields of a struct behind a pointer.
STRUCT = ("abbrev U32 := BitVec 32\nlayout Demo from image using AAPCS64\n"
          "  struct Pair size 32 align 8 [a : U32 @ 0, b : U32 @ 4, i : I32 @ 8, c : U8 @ 12, x : U64 @ 16, y : U64 @ 24]\n")
FIELDS = ("(t.a - t.b).toInt < 0|(t.a - t.b).slt 0|(t.a - t.b) >>> 31|(t.x - t.y).msb|t.x.setWidth 32|t.i.setWidth 64|t.c.setWidth 32"
          "|t.a / t.b|t.a / 10|t.a % t.b|t.a.toInt / 2|t.a < t.b|t.a.toInt < t.b.toInt|t.a.ult t.b|t.a >>> 3|t.a &&& t.b").split("|")
PLACES = ("{}", "({})", "if n < 3 then {} else {}", "let d := {}\n  d", "let c := a - b\n  let e := {}\n  (c, e)",
          "match n with\n  | 0 => {}\n  | _ => {}", "(1, {})", "xs.map fun a => {}", "id ({})", "{} -- text")


def definition(value, place="{}", name="f"):
    return f"def {name} {ARGUMENTS} :=\n  {place.replace('{}', value)}\n"


def field_definition(value, place="{}", name="f"):
    return f"def {name} (t : Pair) (n : Nat) (xs : List U32) (a b : U32) :=\n  {place.replace(chr(123) + chr(125), value)}\n"


def notes(*definitions, head=HEAD):
    """All notes and lines about the meaning of these definitions, without line numbers, in a fixed order."""
    text = head + "".join(definitions)
    found = matrix.sign_notes(text) + [f"{p['kind']} {p['model']} {p['text']}" for p in matrix.own_lines(text)]
    found = [re.sub(r"^NOTE  `(.*?)` in (\S+), line \d+ of the author file, looks", r"sign \2 `\1`", n, flags=re.S).split(" at the sign")[0]
             for n in found]
    found += [f"signs {s}" for s in re.findall(r"`([^`]*)`", matrix.unsigned(text).split("The tool can't")[0].split("For the")[0])]
    found += ["rounds"] * matrix.divides_integers(text) + ["divides"] * matrix.divides(text)
    return sorted(found)


def table():
    return ({value: [notes(definition(value, place)) for place in PLACES] for value in VALUES} |
            {value: [notes(field_definition(value, place), head=STRUCT) for place in PLACES] for value in FIELDS})


class KeptTests(unittest.TestCase):
    maxDiff = None

    def test_every_note_is_still_there(self):
        kept, now = json.loads(KEPT.read_text()), table()
        self.assertEqual(list(kept), list(now), "other definitions: write the file again")
        lost, new = [], []
        for value in kept:
            for place, old, found in zip(PLACES, kept[value], now[value], strict=True):
                lost += [f"{n}  in  {place.replace('{}', value)!r}" for n in old if old.count(n) > found.count(n)]
                new += [f"{n}  in  {place.replace('{}', value)!r}" for n in found if found.count(n) > old.count(n)]
        self.assertEqual((lost, new), ([], []), "LOST notes first, then new ones")

    def test_no_definition_takes_a_note_from_another(self):
        # The crash of D4096: a shift of a difference in one definition, and all notes of the next one were gone.
        alone = {value: notes(definition(value)) for value in VALUES}
        other = {value: notes(definition(value, name="g")) for value in VALUES}
        lost = []
        for first in VALUES:
            for second in VALUES:
                both = notes(definition(first, name="g"), definition(second))
                lost += [f"{n}  of  {first!r} before {second!r}" for n in {*other[first], *alone[second]} if n not in both]
        self.assertEqual(lost, [])

    def test_the_two_losses_of_d4096(self):
        found = notes("def g (h k : U32) : U32 := (h - k) >>> 7\n",
                      "def f (a b : U32) (x : U) : U32 := if (a - b).toInt < 0 then 0 else x.setWidth 32\n",
                      "def z (x : U) : U := x - 100\n")
        self.assertLessEqual({"sign f `(a - b).toInt < 0`", "cut f x.setWidth 32", "minus z x - 100"}, set(found))
        for value in ("(xs.foldl (fun s x => s + x.toInt) 0) / 4", "(a.toInt + xs.length) / 2", "(a.toInt - xs.size) % 2",
                      "(a.toInt + b.toNat) / 2", "(Int.natAbs a.toInt - b.toInt) / 2"):
            self.assertIn("rounds", notes(definition(value)), value)


if __name__ == "__main__":
    if sys.argv[1:] == ["--write"]:
        rows = [f" {json.dumps(v, ensure_ascii=False)}: {json.dumps(n, ensure_ascii=False)}" for v, n in table().items()]
        KEPT.write_text("{\n" + ",\n".join(rows) + "\n}\n")
    else:
        unittest.main()
