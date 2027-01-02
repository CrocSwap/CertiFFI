# SPDX-License-Identifier: Apache-2.0
"""ADRP + ADD of a place where the loader writes its own start plus a number (Rust: the source position of a panic)."""
import contextlib
import io
import pathlib
import tempfile
import unittest
from unittest import mock

from . import listing, paths, shifted, stack_guard
from .test_joint_files import COUNT, F, LINK, file, to_data
from .test_shifted import ADD, RET, TEXT, ldr_uoff
from .test_stack_guard import GLOB_DAT, RELATIVE, SLOT

OPEN = LINK + 16 * 4096                     # Behind the part that is closed after the start.
add = lambda rd, rn, low: 0x91000000 | (low & 0xfff) << 10 | rn << 5 | rd
TAKES = (to_data(LINK), add(1, 1, LINK), RET)


def code(at, more=()):
    return (to_data(at), add(1, 1, at), *more, RET)


class AddressAlone(unittest.TestCase):
    def read(self, data, taken=None, **how):
        one = shifted.File(data)
        one.taken = taken
        return one.function("f", (), how.pop("ranges", ()), (), (), {}, True)

    def refused(self, why, data, taken=(), **how):
        with self.assertRaisesRegex(ValueError, why):
            self.read(data, None if taken is None else {}, **how)

    def test_the_address_is_taken_and_told(self):
        self.assertEqual(self.read(file(TAKES), taken := {})[0], F)
        self.assertEqual(taken, {("f", 0, LINK): LINK})
        line, = stack_guard.alone_lines(taken)
        self.assertIn(f"ADDRESS ALONE: instruction 0 of f takes the address of {LINK:#x}", line)
        self.assertIn("says nothing about what stands there", line)

    def test_each_further_use_is_judged_and_told(self):
        """The old search ended at the first instruction that uses the page."""
        there = add(3, 1, LINK)
        for words, taken in (((to_data(LINK), add(2, 1, LINK), there, RET), (0, 2)), ((to_data(LINK), 0xb4000044, add(2, 1, LINK), there, RET), (0, 3))):
            self.read(file(words), told := {})
            self.assertEqual(sorted(told), [("f", i, LINK) for i in taken])
            self.assertEqual([line.split(" takes")[0] for line in stack_guard.alone_lines(told)], [f"ADDRESS ALONE: instruction {i} of f" for i in taken])
        ok, bad = add(2, 1, LINK), ((add(3, 1, LINK + 4), "instruction {} of f takes the address .* not the beginning of one place"), (add(3, 1, LINK + 8), "takes an address in the program file"),
                                    (ldr_uoff(3, 3, 1, LINK & 0xfff), "instruction {} of f loads the address"), (0xF9000000 | (LINK & 0xfff) // 8 << 10 | 1 << 5 | 2, "instruction {} of f .*relocation of type 1027"),
                                    (0xaa0103e3, "takes an address in the program file"))
        for word, why in bad:
            for words, at in (((ok, word), 2), ((ok, there, word), 3), ((ok, 0xb4000044, RET, word), 4)):
                with self.subTest(why=why, at=at):
                    self.refused(why.format(at), file((to_data(LINK), *words, RET)))

    def test_a_command_that_does_not_tell_its_reader_refuses(self):
        self.refused("accesses a relocation of type 1027", file(TAKES), taken=None)

    def test_a_load_and_a_store_stay_as_they_were(self):
        for word, why in ((ldr_uoff(3, 1, 1, LINK & 0xfff), "loads the address"), (0xF9000000 | (LINK & 0xfff) // 8 << 10 | 1 << 5 | 2, "relocation of type 1027")):
            self.refused(why, file((to_data(LINK), word, RET)))

    def test_a_store_there_names_the_option(self):
        """A variable that the loader fills before the start: the message must not speak of the stack guard alone."""
        store = 0xF9000000 | (LINK & 0xfff) // 8 << 10 | 1 << 5 | 2
        with mock.patch.object(shifted.File, "advice", lambda self, at, joint: f". If it is a variable, give --variable NAME={at:#x}:BYTES"):
            self.refused(f"relocation of type 1027 at {LINK:#x}, .*give --variable NAME={LINK:#x}:BYTES", file((to_data(LINK), store, RET)))

    def test_not_the_beginning_of_the_place(self):
        for off in (4, 7):
            self.refused("is not the beginning of one place", file(code(LINK + off)))
        self.refused("takes an address in the program file", file(code(LINK + 8)))

    def test_two_relocations(self):
        both = ((SLOT, GLOB_DAT, 1, 0), (LINK, RELATIVE, 0, COUNT))
        self.refused("is not the beginning of one place", file(TAKES, relocations=(*both, (LINK, RELATIVE, 0, F))))
        self.refused("is not the beginning of one place", file(TAKES, relocations=(*both, (LINK + 4, RELATIVE, 0, F))))

    def test_a_place_that_stays_open(self):
        self.refused("can still be written when the program runs", file(code(OPEN), relocations=((SLOT, GLOB_DAT, 1, 0), (OPEN, RELATIVE, 0, COUNT))))
        self.refused("can still be written when the program runs", file(TAKES, closed=()))

    def test_another_type(self):
        self.refused("which is for", file(TAKES, relocations=((SLOT, GLOB_DAT, 1, 0), (LINK, GLOB_DAT, 3, 0))))
        self.refused("takes the address of the stack guard slot", file(code(SLOT)))

    def test_listing_and_paths_print_the_line(self):
        with tempfile.TemporaryDirectory() as folder:
            elf = pathlib.Path(folder, "f.so")
            elf.write_bytes(file(TAKES))
            for tool in (listing, paths):
                said = io.StringIO()
                with contextlib.redirect_stdout(said), mock.patch("sys.argv", [tool.__name__, "--elf", str(elf), "--function", "f", "--out", folder]):
                    tool.main()
                self.assertEqual(said.getvalue().count("ADDRESS ALONE: instruction 0 of f"), 1, tool.__name__)


class Loaded(unittest.TestCase):
    """ADRP + LDR of such a place: the address that stands there is used. What lies at it must be named, as a constant or as a variable."""
    WORDS = (to_data(LINK), ldr_uoff(3, 1, 1, LINK & 0xfff), ldr_uoff(2, 0, 1, 0), RET)
    TABLE = TEXT + 0x900                    # Among the code, which is only read.

    def run_paths(self, data, *more):
        with tempfile.TemporaryDirectory() as folder:
            elf = pathlib.Path(folder, "f.so")
            elf.write_bytes(data)
            said = io.StringIO()
            with contextlib.redirect_stdout(said), mock.patch("sys.argv", ["paths", "--elf", str(elf), "--function", "f", "--out", folder, *more]):
                paths.main()
            return said.getvalue()

    def test_a_constant_is_enough(self):
        data = file(self.WORDS, relocations=((SLOT, GLOB_DAT, 1, 0), (LINK, RELATIVE, 0, self.TABLE)))
        said = self.run_paths(data, "--constant", f"table={self.TABLE:#x}:8")
        self.assertIn(f"LINK: the loader writes an address into {LINK:#x}: load address + {self.TABLE:#x}", said)
        self.assertIn("--joint", said)

    def test_the_refusal_names_the_option(self):
        with self.assertRaises(SystemExit) as why:
            self.run_paths(file(self.WORDS))
        self.assertIn(f"loads the address {COUNT:#x} from {LINK:#x}", str(why.exception))
        self.assertIn("give --variable count", str(why.exception))

    def test_the_address_alone_needs_the_joint_claim(self):
        self.assertIn("--joint", self.run_paths(file(TAKES)))


if __name__ == "__main__":
    unittest.main()
