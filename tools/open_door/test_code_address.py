# SPDX-License-Identifier: Apache-2.0
"""The address of a function of the same file as a number: where it is allowed, and what the reader is told. The programs are made here, without a compiler."""
import unittest

from tools.open_door import code_address, shifted, stack_guard

F, G, H = 0x1000, 0x1100, 0x1200           # f is read. g and h are other functions of 16 bytes.
PLACE = 0x4000
RET, NOP = 0xd65f03c0, 0xd503201f


def adr(at, to, rd):
    far = to - at
    return 0x10000000 | (far & 3) << 29 | (far >> 2 & (1 << 19) - 1) << 5 | rd


def adrp(at, to, rd):
    far = (to >> 12) - (at >> 12)
    return 0x90000000 | (far & 3) << 29 | (far >> 2 & (1 << 19) - 1) << 5 | rd


def add(low, rd, rn):
    return 0x91000000 | (low & 0xfff) << 10 | rn << 5 | rd


def ldr(low, rt, rn):
    return 0xf9400000 | (low & 0xfff) // 8 << 10 | rn << 5 | rt


def both(to, rd=1):
    return [adrp(F, to, rd), add(to, rd, rd)]


def file(rows=None, relocations=(), closed=((PLACE, 0xc000),), numbers=True):
    """A file with the parts that these functions look at."""
    one = shifted.File.__new__(shifted.File)
    one.symbols = [("f", F, 32, 1, None), ("g", G, 16, 1, None), ("h", H, 16, 1, None)] if rows is None else rows
    one.loads = [(0, 0x2000, 0x2000, 0, shifted.R | shifted.X), (PLACE, 0xc000, 0xc000, PLACE, shifted.R | shifted.W)]
    one.closed, one.relocations, one.sections, one.tags = list(closed), list(relocations), [], {}
    one.written = [(at, 8) for at, *_ in relocations]
    one.assumed, one.outer, one.outside_names, one.taken, one.numbers = (), None, (), {}, numbers
    one.again = one.signed = one.late = True
    one.section_names, one.objects = lambda: [], lambda: []
    return one


def pass_(one, words, links=None, ranges=()):
    return shifted.alone("f", [*words, RET], F, ranges, one, links={} if links is None else links, registers=True)


class CodeAddress(unittest.TestCase):
    def test_allowed_by_adr_and_by_adrp(self):
        for words in ([adr(F, G, 1)], both(G), [NOP, *[adrp(F, G, 9), NOP, add(G, 0, 9)]]):
            for ranges in ((), ((0x1800, 16),)):
                one = file()
                pass_(one, words, ranges=ranges)
                (fn, _, name, at, place), = code_address.found(one, {"f": (F, words)})
                self.assertEqual((fn, name, at, place), ("f", "g", G, None))

    def test_other_commands_still_refuse(self):
        for words in ([adr(F, G, 1)], both(G)):
            with self.assertRaisesRegex(ValueError, "takes an address"):
                pass_(file(numbers=False), words)

    def test_not_the_first_instruction_of_one_function(self):
        g = ("g", G, 16, 1, None)
        for why, to, rows in (("inside", G + 4, [g]), ("behind the end", G + 16, [g]), ("in no function", 0x1300, [g]), ("a chooser", G, [("g", G, 16, None, None)]),
                              ("a chooser with a second name", G, [g, ("i", G, 16, None, None)]), ("no size", G, [("g", G, 0, 1, None)]),
                              ("also inside another one", G, [g, ("large", G - 16, 64, 1, None)]), ("not in code", PLACE + 0x10, [("g", PLACE + 0x10, 16, 1, None)]), ("not a multiple of 4", G + 2, [("g", G + 2, 16, 1, None)])):
            with self.subTest(why):
                one = file([("f", F, 32, 1, None), *rows])
                self.assertIsNone(code_address.whose(one, to))
                with self.assertRaises(ValueError):
                    pass_(one, both(to))

    def test_two_names_are_one_function(self):
        self.assertEqual(code_address.whose(file([("g2", G, 16, 1, None), ("g1", G, 16, 1, None)]), G), "g1")

    def test_a_read_of_code_stays_refused(self):
        with self.assertRaises(ValueError):
            pass_(file(), [adrp(F, G, 1), ldr(G, 1, 1)])
        self.assertEqual(code_address.found(file(), {"f": (F, [adrp(F, G, 1), ldr(G, 1, 1)])}), [])

    def test_itself(self):
        words = [adr(F, F, 1)]
        self.assertEqual([x[2] for x in code_address.found(file(), {"f": (F, words)})], ["f"])

    def test_from_the_loader(self):
        words, entry = [adrp(F, PLACE, 0), ldr(PLACE, 0, 0)], (PLACE, stack_guard.RELATIVE, 0, G)
        links, one = {}, file(relocations=[entry])
        pass_(one, words, links)
        self.assertEqual(links, {PLACE: G})
        self.assertEqual(code_address.found(one, {"f": (F, words)}), [("f", 0, "g", G, PLACE)])
        for why, wrong in (("can still be written", file(relocations=[entry], closed=())), ("no function begins there", file(relocations=[(PLACE, stack_guard.RELATIVE, 0, G + 4)])),
                           ("another command", file(relocations=[entry], numbers=False))):
            with self.subTest(why), self.assertRaises(ValueError):
                pass_(wrong, words)

    def test_an_address_in_another_file_stays_refused(self):
        one, words = file(relocations=[(PLACE, stack_guard.GLOB_DAT, 0, G)]), [adrp(F, PLACE, 0), ldr(PLACE, 0, 0)]
        with self.assertRaises(ValueError):
            pass_(one, words)
        self.assertEqual(code_address.found(one, {"f": (F, words)}), [])

    def test_the_lines(self):
        numbers = [("f", 3, "g", G, None), ("f", 5, "h", H, PLACE)]
        first, second = code_address.lines(numbers)
        self.assertEqual(first, "ADDRESS OF A FUNCTION: instruction 3 of f takes the address of g (0x1100) as a number. The code of g was not compared for this. This check doesn't compare what the statement says about this number. "
                         "Without `points` in the header it can say no more than that the number is a multiple of 4096 plus 0x1100.")
        self.assertIn("as a number, from 0x4000, where the loader writes it.", second)
        self.assertTrue(code_address.lines(numbers, moved=False)[0].endswith("as a number. The code of g was not compared for this."))
        self.assertEqual(code_address.assumed_lines(numbers, ()), [])
        self.assertEqual(code_address.assumed_lines([], ("qsort",)), [])
        line, = code_address.assumed_lines(numbers[:1], ("qsort",))
        for part in ("ASSUMED, NOT PROVED: qsort may get the address of g", "what g writes", "(`room`)", "(`outside`)", "that g comes back."):
            self.assertIn(part, line)
        line, = code_address.assumed_lines(numbers, ("qsort", "bsearch", "qsort"))
        self.assertIn("qsort and bsearch may get the address of g and h", line)
        self.assertIn("g and h come back.", line)


if __name__ == "__main__":
    unittest.main()
