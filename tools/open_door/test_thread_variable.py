# SPDX-License-Identifier: Apache-2.0
"""--thread: what a program file says about the place of a thread variable. The files here are made by hand, with a table of segments and one of symbols."""
import struct
import unittest

from tools.open_door import thread_variable as tv
from tools.open_door.test_shifted import DATA


def file(symbols, kind=2, tls=(DATA, 16, 8), interp=False, pie=False):
    """An ELF file. `symbols`: (name, value, size, type). `tls`: start, size, alignment of PT_TLS."""
    names, table = b"\0", bytes(24)
    for name, value, size, sort in symbols:
        table += struct.pack("<IBBHQQ", len(names), 1 << 4 | sort, 0, 1, value, size)
        names += name.encode() + b"\0"
    dynamic = struct.pack("<QQQQ", 0x6ffffffb, 0x8000000, 0, 0)
    heads = ([(tv.PT_TLS, *tls)] if tls else []) + ([(3, 0, 1, 1)] if interp else []) + ([(2, 0, len(dynamic), 8)] if pie else [])
    at = 64 + 56 * len(heads)
    spot = {3: at, 2: at, tv.PT_TLS: at}
    body = dynamic + table + names
    segments = b"".join(struct.pack("<IIQQQQQQ", sort, 4, spot[sort], start, start, len(dynamic) if sort == 2 else 0, size, align) for sort, start, size, align in heads)
    sections = at + len(body)
    head = b"\x7fELF\2\1\1" + bytes(9) + struct.pack("<HHIQQQIHHHHHH", kind, 183, 1, 0, 64, sections, 0, 64, 56, len(heads), 64, 3, 0)
    first = at + len(dynamic)
    return head + segments + body + bytes(64) + struct.pack("<IIQQQQIIQQ", 0, 2, 0, 0, first, len(table), 2, 1, 8, 24) + struct.pack("<IIQQQQIIQQ", 0, 3, 0, 0, first + len(table), len(names), 0, 0, 1, 0)


TLS, OBJECT = 6, 1


class ThreadVariable(unittest.TestCase):
    def test_option(self):
        self.assertEqual(tv.asked("depth=16:4"), ("depth", 16, 4))
        self.assertEqual(tv.asked("depth=0x18:0x8"), ("depth", 24, 8))
        for wrong in ("depth", "depth=16", "=16:4", "depth=-1:4", "depth=16:4:1"):
            with self.subTest(wrong), self.assertRaisesRegex(SystemExit, "write NAME=DISTANCE:SIZE"):
                tv.asked(wrong)

    def test_compared(self):
        data = file([("$d", 0, 0, TLS), ("_TLS_MODULE_BASE_", 0, 0, TLS), ("depth", 0, 4, TLS), ("other", 4, 4, TLS)])
        self.assertEqual((tv.compared(data, "depth", 16, 4, False)[0], tv.compared(data, "other", 20, 4, False)[0]), (True, True))
        # An alignment of 64: the segment begins 64 bytes behind the thread register, and not 16.
        wide = file([("depth", 0, 4, TLS)], tls=(DATA, 16, 64))
        self.assertTrue(tv.compared(wide, "depth", 64, 4, False)[0])
        with self.assertRaisesRegex(SystemExit, "has depth 64 bytes behind the thread register"):
            tv.compared(wide, "depth", 16, 4, False)

    def test_refused(self):
        data = file([("$d", 0, 0, TLS), ("depth", 0, 8, TLS), ("plain", 0x100, 4, OBJECT)])
        for name, distance, size, why in (("depth", 24, 8, "has depth 16 bytes behind"), ("depth", 16, 4, "name the whole variable: depth has 8 bytes"), ("depth", 16, 16, "with 8 bytes, and the statement says 16 and 16"),
                                          ("plain", 16, 4, "is no variable of the thread"), ("wrong", 16, 8, "at this distance stands depth"), ("wrong", 20, 8, "at this distance stands depth")):
            with self.subTest(name=name, distance=distance), self.assertRaisesRegex(SystemExit, why):
                tv.compared(data, name, distance, size, False)

    def test_not_compared(self):
        known = [("depth", 0, 4, TLS)]
        for data, name, library, why in ((file(known), "depth", True, "this is a shared library"), (file(known), "free", False, "the file has no name for this place"), (file([], tls=None), "x", False, "no thread variables"),
                                         (file(known, tls=(DATA + 4, 16, 8)), "depth", False, "no multiple of its alignment 8"), (file([*known, ("depth", 8, 4, TLS)]), "depth", False, "has 2 thread variables with the name")):
            with self.subTest(why):
                same, words = tv.compared(data, name, 16 if name == "depth" else 40, 4, library)
                self.assertFalse(same)
                self.assertIn(why, words)

    def test_library(self):
        self.assertFalse(tv.library(file([], kind=2)))
        self.assertTrue(tv.library(file([], kind=3)))
        self.assertFalse(tv.library(file([], kind=3, interp=True)))
        self.assertFalse(tv.library(file([], kind=3, pie=True)))

    def test_the_statement_and_the_options_agree(self):
        data = file([("depth", 0, 4, TLS)])
        for options, found in (([], [[16, 4, True]]), (["depth=16:4"], []), (["depth=16:4"], [[16, 8, True]]), (["depth=16:4", "depth=16:4"], [[16, 4, True]])):
            with self.subTest(options=options, found=found), self.assertRaisesRegex(SystemExit, "Give each one, and no other"):
                tv.check(data, options, found, False)
        rows = tv.check(data, ["depth=16:4"], [[16, 4, True]], False)
        text = "\n".join(tv.lines(rows, True, ["g"]))
        for words in ("no statement about several threads", "depth: proved is what the statement says of the 4 bytes at thread register + 16", "assumed, not proved.", "COMPARED: the file has a thread variable `depth`",
                      "none of the assumed functions changes the thread register", "only as long as this thread lives"):
            self.assertIn(words, text)
        self.assertNotIn("ASSUMED, NOT PROVED", "\n".join(tv.lines(rows, False, ["g"])))
        self.assertEqual(tv.lines([], True, ["g"]), [])


if __name__ == "__main__":
    unittest.main()
