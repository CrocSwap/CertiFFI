# SPDX-License-Identifier: Apache-2.0
"""The choice of a function by its name in the symbol table, with a source file or an address. Only the reader in linked.py."""
from pathlib import Path
import struct
from tempfile import TemporaryDirectory
import unittest

from .linked import load_image

BASE, RET = 0x4000, 0xD65F03C0
LOCAL, GLOBAL, WEAK = 0, 1, 2
DATA, FUNC, FILE, IFUNC = 1, 2, 4, 10
AT = [BASE + 0x200 + 8 * i for i in range(6)]     # Six functions of two words. Number i adds i + 1 to x0.


class Chosen(str):
    def __new__(cls, own, symbol, file=None, at=None):
        self = super().__new__(cls, own)
        self.symbol, self.file, self.at = symbol, file, at
        return self


def image(*symbols):
    """A program with the symbols (name, binding, type, address) in this order. Functions and data have 8 bytes."""
    code = b"".join(struct.pack("<2I", 0x91000000 | (i + 1) << 10, RET) for i in range(len(AT)))
    names, table = b"\0", bytes(24)
    for name, binding, kind, address, *more in symbols:
        size, section = [*more, *(8, 1)[len(more):]]
        table += struct.pack("<IBBHQQ", len(names), binding << 4 | kind, 0, 0xFFF1 if kind == FILE else section, address, 0 if kind == FILE else size)
        names += name.encode() + b"\0"
    page = (b"\x7fELF\x02\x01\x01" + bytes(9) + struct.pack("<HHIQQQIHHHHHH", 2, 183, 1, AT[0], 64, 0x1000, 0, 64, 56, 1, 64, 4, 0) +
            struct.pack("<IIQQQQQQ", 1, 5, 0, BASE, BASE, 0x300, 0x300, 0x1000)).ljust(0x200, b"\0") + code
    tail = 0x1000 + 4 * 64
    rows = ((0, 1, 6, AT[0], 0x200, len(code), 0, 0, 4, 0), (0, 2, 0, 0, tail, len(table), 3, 1, 8, 24), (0, 3, 0, 0, tail + len(table), len(names), 0, 0, 1, 0))
    return page.ljust(0x1000, b"\0") + bytes(64) + b"".join(struct.pack("<IIQQQQIIQQ", *r) for r in rows) + table + names


def file(name):
    return name, LOCAL, FILE, 0


TWO = (file("a.c"), ("common", LOCAL, FUNC, AT[0]), file("b.c"), ("common", LOCAL, FUNC, AT[1]), file("a.c"), ("other", LOCAL, FUNC, AT[2]),
       file(""), ("common", GLOBAL, FUNC, AT[3]), ("mine", GLOBAL, FUNC, AT[4]))


class ChoiceTests(unittest.TestCase):
    def load(self, symbols, *names):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "f.elf"
            path.write_bytes(image(*symbols))
            return load_image(path, names)

    def finds(self, symbols, name, number):
        fn = self.load(symbols, name)[name]
        self.assertEqual((fn.name, fn.pc, fn.words), (str(name), AT[number], (0x91000000 | (number + 1) << 10, RET)))

    def refused(self, symbols, reason, *names):
        with self.assertRaisesRegex(ValueError, reason):
            self.load(symbols, *names)

    def test_names_that_lean_cannot_write(self):
        for symbol in ("quorem.isra.0", "tick.part.0", "f.constprop.1", "größe"):
            table = (symbol, LOCAL, FUNC, AT[1]), (symbol.split(".")[0] + "_", GLOBAL, FUNC, AT[0])
            self.finds(table, Chosen("own", symbol), 1)
            self.refused(table, "no function", Chosen("own", symbol + "0"))
            self.refused(table, "no function", Chosen("own", symbol[:-1]))

    def test_by_source_file(self):
        self.finds(TWO, Chosen("x", "common", file="a.c"), 0)
        self.finds(TWO, Chosen("x", "common", file="b.c"), 1)
        self.finds(TWO, Chosen("x", "other", file="a.c"), 2)              # The second entry a.c.
        self.refused(TWO, "no function 'other' under b.c", Chosen("x", "other", file="b.c"))
        for binding in (GLOBAL, WEAK):                                    # They belong to no file, also right behind an entry.
            self.refused((file("a.c"), ("f", binding, FUNC, AT[0])), "no function 'f' under a.c", Chosen("x", "f", file="a.c"))
        self.refused(TWO, "no function 'common' under c.c", Chosen("x", "common", file="c.c"))
        self.refused(TWO, "can't be read", Chosen("x", "common", file=""))
        self.refused(TWO, "has 3 functions 'common'", Chosen("x", "common"))

    def test_a_table_without_files_and_one_file_name_twice(self):
        bare = [s for s in TWO if s[2] != FILE]
        self.refused(bare, "no function 'common' under a.c", Chosen("x", "common", file="a.c"))
        self.finds(bare, Chosen("x", "common", at=AT[1]), 1)
        twice = file("util.c"), ("f", LOCAL, FUNC, AT[0]), file("util.c"), ("f", LOCAL, FUNC, AT[1])    # From two directories.
        self.refused(twice, "has 2 functions 'f' under util.c", Chosen("x", "f", file="util.c"))
        self.finds(twice, Chosen("x", "f", at=AT[0]), 0)

    def test_by_address(self):
        for number in (0, 1, 3):
            self.finds(TWO, Chosen("x", "common", at=AT[number]), number)
        for address in (AT[2], AT[0] + 4, 0):                             # Another function, inside one, nothing.
            self.refused(TWO, "no function 'common' at", Chosen("x", "common", at=address))
        self.refused(TWO, "only one of them", Chosen("x", "common", file="a.c", at=AT[0]))

    def test_the_own_name_says_nothing_about_the_file(self):
        self.finds(TWO, Chosen("mine", "other"), 2)
        self.finds(TWO, "mine", 4)
        self.refused(TWO, "ambiguous symbol common", "common")            # Without a choice as before.
        both = self.load(TWO, "mine", Chosen("common", "common", file="b.c"))
        self.assertEqual([both[n].pc for n in ("mine", "common")], [AT[4], AT[1]])
        self.refused(TWO, "empty or duplicate", "mine", Chosen("mine", "other"))
        self.refused(TWO, "unsupported identifier", Chosen("quorem.isra.0", "other"))

    def test_two_names_for_one_function(self):
        self.refused(TWO, "overlapping functions", "mine", Chosen("x", "mine"))
        self.refused(TWO, "overlapping functions", Chosen("x", "other"), Chosen("y", "other"))
        same = ("f", LOCAL, FUNC, AT[1]), ("f", GLOBAL, FUNC, AT[1]), ("g", WEAK, FUNC, AT[1])
        self.finds(same, Chosen("x", "f"), 1)                             # The same name, address and size: one function.
        self.refused((*same, ("f", GLOBAL, FUNC, AT[1], 4)), "has 2 functions", Chosen("x", "f"))

    def test_what_is_no_function(self):
        data = ("f", LOCAL, DATA, AT[2])
        self.finds((data, ("f", LOCAL, FUNC, AT[1])), Chosen("x", "f"), 1)
        self.refused((data,), "no function 'f'", Chosen("x", "f"))
        self.refused((("f", GLOBAL, FUNC, 0, 0, 0),), "no function 'f'", Chosen("x", "f"))          # Undefined.
        self.refused((("f", GLOBAL, FUNC, AT[0], 8, 0xFFF1),), "in no section", Chosen("x", "f"))   # Only an address.
        pick = ("f", GLOBAL, IFUNC, AT[0])
        self.refused((pick,), "f is chosen when the program starts", Chosen("x", "f"))
        self.refused((pick, ("f", LOCAL, FUNC, AT[1])), "f is chosen when", Chosen("x", "f"))
        self.finds((pick, ("f", LOCAL, FUNC, AT[1])), Chosen("x", "f", at=AT[1]), 1)


if __name__ == "__main__":
    unittest.main()
