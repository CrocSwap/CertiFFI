# SPDX-License-Identifier: Apache-2.0
"""Two alignment conditions that no address can meet together: `listing` and `paths` warn. Without Lean and without gcc."""
import contextlib
import io
from pathlib import Path
import tempfile
import unittest
from unittest import mock

from . import alignment, listing, paths
from .test_open_door import program

# name: the words, and the two instructions that the warning names
WARN = {
    # ldrh w1, [x0, #6]; ldurh w2, [x0, #9]; ret
    "halfwords": ((0x79400C01, 0x78409002, 0xD65F03C0), (0, 1)),
    # ldur w1, [x0, #2]; ldr w2, [x0, #4]; ret
    "words": ((0xB8402001, 0xB9400402, 0xD65F03C0), (0, 1)),
    # str x1, [x0, #8]; ldur x2, [x0, #20]; ret
    "store_beside_load": ((0xF9000401, 0xF8414002, 0xD65F03C0), (0, 1)),
    # ldrh w1, [x0, #6]; mov x3, x0; ldurh w2, [x3, #9]; ret
    "copy_of_the_pointer": ((0x79400C01, 0xAA0003E3, 0x78409062, 0xD65F03C0), (0, 2)),
    # ldrh w1, [x0, #6]; cbz x1, 1f; add x4, x4, #1; 1: ldurh w2, [x0, #9]; ret
    "after_a_branch": ((0x79400C01, 0xB4000041, 0x91000484, 0x78409002, 0xD65F03C0), (0, 3)),
    # 1: ldrh w1, [x0, #6]; ldurh w2, [x0, #9]; subs x3, x3, #1; b.ne 1b; ret
    "loop_that_keeps_it": ((0x79400C01, 0x78409002, 0xF1000463, 0x54FFFFA1, 0xD65F03C0), (0, 1)),
    # ldrh w1, [x0, #6]; cbz x1, 1f; add x0, x0, #1; 1: ldurh w2, [x0, #9]; ret
    "moved_on_one_branch": ((0x79400C01, 0xB4000041, 0x91000400, 0x78409002, 0xD65F03C0), (0, 3)),
    # 1: ldrh w1, [x0, #6]; add x0, x0, #1; ldurh w2, [x0, #9]; subs x3, x3, #1; b.ne 1b; ret
    "into_the_next_round": ((0x79400C01, 0x91000400, 0x78409002, 0xF1000463, 0x54FFFF81, 0xD65F03C0), (2, 0)),
    # 1: ldrh w1, [x0, #6]; cbz x1, 2f; ldurh w2, [x0, #9]; b 1b; 2: nop; ret
    "round_the_loop": ((0x79400C01, 0xB4000061, 0x78409002, 0x17FFFFFD, 0xD503201F, 0xD65F03C0), (0, 2)),
    # ldr x1, [sp, #8]; ldur x2, [sp, #20]; ret
    "own_stack": ((0xF94007E1, 0xF84143E2, 0xD65F03C0), (0, 1)),
}
# No warning: no contradiction, or the pointer changes, or nobody can see whether it does.
NONE = {
    # ldrh w1, [x0, #6]; ldrh w2, [x0, #8]; ret
    "both_even": (0x79400C01, 0x79401002, 0xD65F03C0),
    # ldrb w1, [x0, #6]; ldrb w2, [x0, #9]; ret
    "bytes": (0x39401801, 0x39402402, 0xD65F03C0),
    # ldrh w1, [x0, #6]; add x0, x0, #1; ldurh w2, [x0, #9]; ret
    "moved_by_add": (0x79400C01, 0x91000400, 0x78409002, 0xD65F03C0),
    # ldrh w1, [x0], #3; ldurh w2, [x0, #9]; ret
    "moved_after_the_load": (0x78403401, 0x78409002, 0xD65F03C0),
    # ldrh w1, [x0, #6]; ldrb w3, [x0, #3]!; ldrh w2, [x0, #8]; ret
    "moved_before_the_load": (0x79400C01, 0x38403C03, 0x79401002, 0xD65F03C0),
    # ldrh w1, [x0, #6]; ldr x0, [x3]; ldurh w2, [x0, #9]; ret
    "loaded_anew": (0x79400C01, 0xF9400060, 0x78409002, 0xD65F03C0),
    # ldrh w1, [x0, #6]; mov x0, x5; ldurh w2, [x0, #9]; ret
    "another_pointer": (0x79400C01, 0xAA0503E0, 0x78409002, 0xD65F03C0),
    # ldrh w1, [x0, #6]; mov w3, w0; ldurh w2, [x3, #9]; ret
    "half_of_the_pointer": (0x79400C01, 0x2A0003E3, 0x78409062, 0xD65F03C0),
    # cbz x3, 1f; ldrh w1, [x0, #6]; ret; 1: ldurh w2, [x0, #9]; ret
    "two_branches": (0xB4000063, 0x79400C01, 0xD65F03C0, 0x78409002, 0xD65F03C0),
    # ldrh w1, [x0, #6]; cbz x1, 1f; add x0, x0, #1; b 2f; 1: add x0, x0, #3; 2: ldurh w2, [x0, #9]; ret
    "moved_on_both_branches": (0x79400C01, 0xB4000061, 0x91000400, 0x14000002, 0x91000C00, 0x78409002, 0xD65F03C0),
    # 1: ldrh w1, [x0, #6]; add x0, x0, #3; subs x3, x3, #1; b.ne 1b; ret
    "loop_that_moves_it": (0x79400C01, 0x91000C00, 0xF1000463, 0x54FFFFA1, 0xD65F03C0),
    # ldrh w1, [x0, #6]; ldrh w2, [x0, x4]; ret
    "index_in_a_register": (0x79400C01, 0x78646802, 0xD65F03C0),
    # ldr x1, [sp, #8]; mov x3, xzr; ldur x2, [x3, #20]; ret
    "zero_is_not_sp": (0xF94007E1, 0xAA1F03E3, 0xF8414062, 0xD65F03C0),
    # ldrh w1, [x0, #6]; bl 2f; ldurh w2, [x0, #9]; ret; 2: nop; ret
    "call_between": (0x79400C01, 0x94000003, 0x78409002, 0xD65F03C0, 0xD503201F, 0xD65F03C0),
}
# ldr x1, [x0]; ldur x2, [x0, #6]; ret
DROPPED = (0xF9400001, 0xF8406002, 0xD65F03C0)


class AlignWarningTests(unittest.TestCase):
    def lines(self, words, loose=()):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "p.elf"
            path.write_bytes(program({"f": words}))
            rows, _ = listing.rows_of("f", listing.read(path, "f")[2])
            return alignment.warnings(rows, frozenset(loose), listing.ANY_ADDRESS)

    def test_contradictions_are_named(self):
        for name, (words, (first, second)) in WARN.items():
            with self.subTest(name):
                lines = self.lines(words)
                self.assertEqual(len(lines), 1, lines)
                self.assertIn(f"instruction {first} needs ", lines[0])
                self.assertIn(f"instruction {second} needs ", lines[0])
                self.assertIn(f"No call that goes from {first} to {second} with this pointer unchanged meets both", lines[0])

    def test_no_false_warning(self):
        for name, words in NONE.items():
            with self.subTest(name):
                self.assertEqual(self.lines(words), [])

    def test_any_address_takes_the_condition_away(self):
        self.assertIn("--any-address 0", self.lines(DROPPED)[0])
        self.assertEqual(self.lines(DROPPED, loose=[0]), [])

    def test_which_loads_can_go_without_the_condition(self):
        # ldur x2, [x0, #6]; ldurh w2, [x0, #9]; ldrh w1, [x0, #6]; ldursw x2, [x0, #1]; ldrsh w2, [x0, #2]
        # ldrh w1, [x0, x2]; ldr w0, [x0, x1, lsl #2]; ldrsw x10, [x0, x1, lsl #2]; ldrsh x8, [x0, x1]
        # str x1, [x0]; stur x2, [x0, #6]; strh w1, [x0]; sturh w1, [x0, #1]
        for word in (0xF8406002, 0x78409002, 0x79400C01, 0xB8801002, 0x79C00402, 0x78626801, 0xB8617800, 0xB8A1780A, 0x78A16808, 0xF9000001, 0xF8006002, 0x79000001, 0x78001001):
            with self.subTest(hex(word)):
                rows, _ = listing.rows_of("f", (word, 0xD65F03C0))
                self.assertEqual(listing.any_address(rows, [0]), {0})
        # ldurb w2, [x0, #1]; ldrb w1, [x0, x2]; strh w1, [x0, x2]; ret
        for word in (0x38401002, 0x38626801, 0x78226801, 0xD65F03C0):
            with self.subTest(hex(word)):
                rows, _ = listing.rows_of("f", (word, 0xD65F03C0))
                with self.assertRaisesRegex(ValueError, "is not a load or store that this is supported for"):
                    listing.any_address(rows, [0])

    def test_no_advice_for_the_stack(self):
        self.assertNotIn("--any-address", self.lines(WARN["own_stack"][0])[0])

    def test_one_line_for_each_access(self):
        # ldr x1, [x0]; ldur x2, [x0, #6]; ldur x3, [x0, #6]; ret
        self.assertEqual(len(self.lines((0xF9400001, 0xF8406002, 0xF8406003, 0xD65F03C0))), 1)

    def test_both_commands_warn_and_write_the_same_files(self):
        words = WARN["halfwords"][0]
        for command in (listing, paths):
            with self.subTest(command.__name__), tempfile.TemporaryDirectory() as folder:
                elf = Path(folder) / "p.elf"
                elf.write_bytes(program({"f": words}))
                results = []
                for out, silent in (("a", False), ("b", True)):
                    said = io.StringIO()
                    quiet = mock.patch.object(alignment, "warnings", lambda *a, **k: []) if silent else contextlib.nullcontext()
                    with quiet, contextlib.redirect_stdout(said), mock.patch("sys.argv", [
                            command.__name__, "--elf", str(elf), "--function", "f", "--out", str(Path(folder) / out)]):
                        code = command.main()
                    files = {p.relative_to(Path(folder) / out): p.read_bytes()
                             for p in sorted((Path(folder) / out).rglob("*")) if p.is_file()}
                    results.append((code or 0, files))
                    self.assertEqual("WARNING: instruction 0 needs " in said.getvalue(), not silent)
                self.assertTrue(results[0][1])
                self.assertEqual(results[0], results[1])


if __name__ == "__main__":
    unittest.main()
