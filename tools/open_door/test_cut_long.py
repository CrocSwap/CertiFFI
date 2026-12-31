# SPDX-License-Identifier: Apache-2.0
"""The cuts that `paths` and `memory` set by themselves."""
import contextlib
import io
from pathlib import Path
import re
import sys
import tempfile
import unittest
from unittest.mock import patch

from . import cut_long, listing, memory, paths, test_joint_files
from .test_open_door import program
from .test_shifted import TEXT, bl

LOAD, ADD, GIVE, RET = 0xF9400009, 0x91000529, 0xAA0903E0, 0xD65F03C0       # ldr x9, [x0]; add x9, x9, #1; mov x0, x9; ret
CMP, CSET = 0xF100013F, 0x9A9F17E0                                          # cmp x9, #0; cset x0, eq
ADRP, FAR, MOVK, SKIP = 0x90000008, 0xF940010A, 0xF2A00029, 0xB4000040      # adrp x8, page; ldr x10, [x8]; movk x9, #1, lsl #16; cbz x0, +2
SOURCE = "struct S size 8 align 8 [a : U64 @ 0]\nmemory (q : roStruct S @ x0) returns U64 @ x0"


def cuts(words, *given):
    rows, gaps = listing.rows_of("f", words)
    assert not gaps, gaps
    return cut_long.more(rows, given)


def put(words, **at):
    words = list(words)
    for i, word in at.items():
        words[int(i[1:])] = word
    return words


class CutLongTests(unittest.TestCase):
    long = [LOAD, *[ADD] * 398, GIVE, RET]       # 401 instructions

    def test_only_long_code_is_cut(self):
        self.assertEqual(cuts([LOAD, *[ADD] * 147, GIVE, RET]), [])
        found = cuts([LOAD, *[ADD] * 149, GIVE, RET])
        self.assertEqual(len(found), 1)
        found = cuts(self.long)
        ends = [0, *found, 400]
        self.assertEqual(len(found), 3)
        self.assertTrue(all(60 <= b - a <= 140 for a, b in zip(ends, ends[1:])), ends)

    def test_the_cuts_of_the_author_count(self):
        self.assertEqual(cuts(self.long, 100, 200, 300), [])
        self.assertTrue(all(200 < c < 400 for c in cuts(self.long, 100, 200)))
        self.assertEqual(cuts(self.long, *cuts(self.long)), [])       # A second time adds nothing.

    def test_a_branch_or_a_place_that_is_jumped_to_ends_the_stretch(self):
        self.assertEqual(cuts(put([LOAD, *[ADD] * 200, GIVE, RET], i100=SKIP)), [])

    def test_no_cut_between_a_comparison_and_its_use(self):
        words = put([LOAD, *[ADD] * 198, GIVE, RET], i60=CMP, i140=CSET)
        self.assertEqual(cuts(words), [])
        self.assertEqual(len(cuts(put(words, i60=ADD, i140=ADD))), 1)
        near = cuts(put(words, i60=ADD, i95=CMP))                     # The flags live from 96 to 140.
        self.assertTrue(near and all(c <= 95 for c in near), near)

    def test_no_cut_while_a_register_holds_an_address_in_the_program_file(self):
        self.assertEqual(cuts(put([LOAD, *[ADD] * 198, GIVE, RET], i60=ADRP, i140=FAR)), [])

    def test_no_cut_while_an_address_from_before_a_branch_is_in_use(self):
        """The register gets the address before the branch, or on one side of it, and is read at the end of the long piece behind it."""
        branch, plain = 0xB4000060, [LOAD, *[ADD] * 206, GIVE, RET]                     # cbz x0, +3
        for name, at in (("before", {"i1": ADRP, "i2": branch}), ("one side", {"i2": branch, "i3": ADRP})):
            for last, count in ((FAR, 0), (ADD, 2)):                                  # Not read again: nothing stands against the cut.
                with self.subTest(name, last=hex(last)):
                    self.assertEqual(len(cuts(put(plain, **at, i205=last))), count)
        # Written anew behind the branch, it is no address any more.
        self.assertEqual(len(cuts(put(plain, i1=ADRP, i2=branch, i6=0xF9400008, i205=FAR))), 2)     # ldr x8, [x0]

    def test_an_address_in_a_loop(self):
        """The address comes at the end of the loop and is read in its next round: the way back counts, too."""
        words = put([LOAD, *[ADD] * 208, GIVE, RET], i1=0xF9400008, i200=FAR, i203=ADRP, i204=0xB4000000 | (2 - 204 & 0x7FFFF) << 5)       # cbz x0, back to 2
        self.assertEqual(cuts(words), [])
        self.assertEqual(len(cuts(put(words, i203=ADD))), 2)

    def test_no_cut_in_a_number_that_comes_in_parts(self):
        plain = [LOAD, *[ADD] * 198, GIVE, RET]
        at, = cuts(plain)
        moved, = cuts(put(plain, **{f"i{at}": MOVK}))
        self.assertNotEqual(at, moved)

    def written(self, words, *options, only=None):
        """What both commands write for this function, and what they print."""
        with tempfile.TemporaryDirectory() as tmp:
            root, said = Path(tmp), []
            (root / "f.elf").write_bytes(program({"f": words}))
            (root / "f.mem").write_text(SOURCE)
            for tool, more in ((paths, []), (memory, ["--memory", str(root / "f.mem")])):
                argv = ["x", "--function", "f", "--elf", str(root / "f.elf"), "--out", tmp, *more, *options]
                with patch.object(sys, "argv", argv), contextlib.redirect_stdout(io.StringIO()) as out:
                    tool.main()
                said.append(out.getvalue())
            return [(root / f"OpenDoor/f/{part}.lean").read_text() for part in ("Paths", "Memory")], said

    def test_both_commands_set_the_same_cuts(self):
        added = cuts(self.long)
        files, said = self.written(self.long)
        for text in said:
            self.assertIn(f"cut at {', '.join(map(str, added))}, too", text)
        self.assertEqual([int(n) for n in re.findall(r"^def From(\d+)", files[1], re.M)], [0, *added])
        self.assertEqual(len(re.findall(r"^theorem way\d+", files[1], re.M)), len(added) + 1)
        by_hand, said = self.written(self.long, *(x for c in added for x in ("--cut", str(c))))
        self.assertEqual(files, by_hand)
        self.assertNotIn("without a branch", "".join(said))

    def test_the_code_before_an_exit_is_cut_too(self):
        """A file that Linux loads at any address. Its code can be read only if the exits are named."""
        g = TEXT + 0x500
        words = (LOAD, *[ADD] * 198, GIVE, 0xB4000040, RET, bl(TEXT + 4 * 202, g))         # cbz x0, +2; ret; bl g
        with tempfile.TemporaryDirectory() as tmp, patch.object(test_joint_files, "G", g):
            (Path(tmp) / "f.so").write_bytes(test_joint_files.file(words))
            for options, there in ((), True), ((cut_long.OPTION,), False):
                argv = ["x", "--function", "f", "--elf", f"{tmp}/f.so", "--out", tmp, "--exit", "g", *options]
                with patch.object(sys, "argv", argv), contextlib.redirect_stdout(io.StringIO()) as out:
                    paths.main()
                self.assertIn("exit at 202: a call (BL) of g", out.getvalue())
                self.assertEqual("More than 150 instructions without a branch: cut at " in out.getvalue(), there)

    def test_the_option_turns_it_off(self):
        files, said = self.written(self.long, cut_long.OPTION)
        self.assertEqual(len(re.findall(r"^theorem way\d+", files[1], re.M)), 1)
        self.assertNotIn("without a branch", "".join(said))


if __name__ == "__main__":
    unittest.main()
