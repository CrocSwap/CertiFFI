# SPDX-License-Identifier: Apache-2.0
"""Tests of kept.py: what the look at an assumed function with `keeps` lets through, and what it refuses. Nothing may be passed over in silence."""
import unittest
from unittest import mock

from ..walk_gen.safety.step_table import TABLE
from . import kept, listing, naming, vectors
from .test_joint_files import G, file
from .test_shifted import RET

MOV_X0_X1, NOP = 0xAA0103E0, 0xD503201F
# One word of each kind, and all general registers that it writes.
WRITES = {
    0x11000423: {3},                    # add w3, w1, #1: the whole of x3 changes
    0x52800003: {3},                    # mov w3, #0
    0xA9401023: {3, 4},                 # ldp x3, x4, [x1]
    0xA8C11023: {1, 3, 4},              # ldp x3, x4, [x1], #16
    0xF8408423: {1, 3},                 # ldr x3, [x1], #8
    0xF8008423: {1},                    # str x3, [x1], #8
    0xF8008C23: {1},                    # str x3, [x1, #8]!
    0xA9811023: {1},                    # stp x3, x4, [x1, #16]!
    0xF9000023: set(),                  # str x3, [x1]
    0xF100043F: set(),                  # cmp x1, #1
    0x9A841063: {3},                    # csel x3, x3, x4, ne
    0x88DFFC23: {3},                    # ldar w3, [x1]
    0x69401023: {3, 4},                 # ldpsw x3, x4, [x1]
    0x9E660003: {3},                    # fmov x3, d0
    0x4C9F7020: {1},                    # st1 {v0.16b}, [x1], #16
    NOP: set(),
}
# (the words of g, the registers of the list, what the refusal says)
REFUSED = (
    ((MOV_X0_X1, RET), [0], r"instruction 0 \(0xaa0103e0\) writes x0$"),
    ((0x2A0103E3, RET), [2, 3], r"writes x3$"),                                                     # mov w3, w1: a w register counts as x
    ((0xA8C11023, RET), [4], r"writes x4$"), ((0xA8C11023, RET), [1, 4], r"writes x1 and x4$"),     # the second of a pair, the moved base
    ((0xF8008423, RET), [1], r"writes x1$"),
    ((0xC8007C43, RET), [9], r"can't read it"),                                                     # stxr w0, x3, [x2]: it writes a status
    ((0xF8E10043, RET), [9], r"can't read it"),                                                     # ldaddal x1, x3, [x2]
    ((0, RET), [9], r"can't read it"), ((0xD4000001, RET), [9], r"can't read it"),         # no instruction; svc #0
    ((0xD53BD043, RET), [3], r"writes x3$"), ((0xD53B4403, RET), [9], r"can't read it|can't name the registers"),      # mrs x3, tpidr_el0; mrs x3, fpcr
    ((0xD503233F, RET), [9], r"can't name the registers.*branch protection"),                       # paciasp
    ((0x94000002, RET), [9], r"calls another function"), ((0xD63F0060, RET), [9], r"calls another function"),
    ((0xD65F0060,), [9], r"returns through another register than x30"),                             # ret x3
    ((MOV_X0_X1, NOP), [9], r"instruction 1 \(0xd503201f\) is the last one and no return"),
    ((0x14000002, RET), [9], r"instruction 0 .* jumps out of the function"), ((RET, 0x17FFFFFE), [9], r"instruction 1 .* jumps out of the function"),
    ((0x54000040, RET), [9], r"instruction 0 .* jumps out of the function"), ((0xB4000043, RET), [9], r"instruction 0 .* jumps out"), ((0x37000043, RET), [9], r"instruction 0 .* jumps out"),
    ((0x34000023, MOV_X0_X1, 0x34FFFFE3), [9], r"instruction 2 .* is the last one and no return"),   # cbz at the end: not taken, the code runs on
    ((RET, MOV_X0_X1, RET), [0], r"instruction 1 .* writes x0$"),                                   # No way reaches it: refused all the same.
    ((RET,), [16], r"only x0 to x15"), ((RET,), [18], r"only x0 to x15"), ((RET,), [], r"only x0 to x15"), ((RET,), [True], r"only x0 to x15"),
)


class Kept(unittest.TestCase):
    def test_what_an_instruction_writes(self):
        for word, wanted in WRITES.items():
            with self.subTest(hex(word)):
                row = listing.rows_of("g", [word])[0][0]
                self.assertIsNotNone(row)
                self.assertEqual(kept.written(row), wanted)

    def test_every_known_form_is_sorted(self):
        """A new kind in the table must be sorted by hand, and is refused until then."""
        self.assertEqual({e.mode for e in TABLE.values()} | {vectors.Entry.mode, vectors.SingleEntry.mode}, kept.MODES | {"system", "sign", "call"})
        self.assertEqual({t for t, e in TABLE.items() if e.mode not in kept.MODES}, {"mrs", "msr", "msrImm", "sb", "paciasp", "autiasp", "bl"})

    def test_refused(self):
        for words, keeps, why in REFUSED:
            with self.subTest(words=[*map(hex, words)], keeps=keeps), self.assertRaisesRegex(ValueError, why):
                kept.look(file(g=words), "g", G, keeps)

    def test_let_through(self):
        self.assertEqual(kept.look(file(g=(MOV_X0_X1, RET)), "g", G, [1, 2, 15]), (2, []))
        self.assertEqual(kept.look(file(g=(0xB4000043, MOV_X0_X1, RET)), "g", G, [9]), (3, []))                     # A jump inside.
        self.assertEqual(kept.look(file(g=(MOV_X0_X1, 0xD61F0020)), "g", G, [2]), (2, [1]))                         # br x1: named, not followed.
        said = kept.lines({"function": "g", "keeps": [2, 3]}, "g", 2, [1])
        self.assertEqual(said[0], "ASSUMED, NOT PROVED: g leaves x2, x3 unchanged. The calling convention doesn't ask that. g jumps through a register at instruction 1; it was not checked that every target lies inside g.")
        self.assertNotIn("jumps through a register", kept.lines({"function": "g", "keeps": [2]}, "g", 2, [])[0])

    def test_place_and_size(self):
        data = file(g=(MOV_X0_X1, RET))
        with self.assertRaisesRegex(ValueError, "stands at .* and not at"):
            kept.look(data, "g", G + 4, [2])
        one = naming.table(data)[0]["g"][0]
        for sizes, words in (([0], "0"), ([8, 12], "8, 12"), ([0, 8], "0, 8"), ([12], "12")):
            found = {f"n{i}": [mock.Mock(address=one.address, size=size)] for i, size in enumerate(sizes)}
            with self.subTest(sizes), mock.patch.object(kept.naming, "table", return_value=(found, {})), mock.patch.object(kept.shifted, "File") as played, self.assertRaisesRegex(ValueError, f"does not give one size .*: {words}$"):
                played.return_value.read_one.return_value = G, [MOV_X0_X1, RET]
                kept.look(data, "g", G, [2])


if __name__ == "__main__":
    unittest.main()
