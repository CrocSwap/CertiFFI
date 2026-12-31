# SPDX-License-Identifier: Apache-2.0
"""exceptions.py: small program files, built here byte by byte, with and without places where a function goes on after a C++ exception."""
import struct
import unittest

from tools.open_door import exceptions, joint

CODE, FRAME, SIDE, HEAD = 0x1000, 0x2000, 0x3000, 0x4000
NOP, BL, RET = 0xD503201F, 0x94000000, 0xD65F03C0
WORDS = [NOP, BL, NOP, BL | 1, RET, NOP, NOP, RET]            # Calls at 1 and 3. Places to go on at 5 and 6.
CATCH, CLEAN = b"\x01\x00", b"\x00\x00"


def side(entries, actions=b"", lead=b"\xff", types=b"\xff"):
    """An exception table with numbers in the short form. `entries`: (first byte, length, place, action)."""
    rows = b"".join(bytes(e) for e in entries)
    return lead + types + b"\x01" + bytes([len(rows)]) + rows + actions


def program(table=None, marks=b"zRL", header=True, form=0x3B, code=0x1B, names=False, listed=1, table_name=b".gcc_except_table", side_form=0x1B, rules=b"", own=b""):
    """A shared library with one function of WORDS. `table`: its exception table. `rules`, `own`: what the common entry and the function's own entry say of the caller's registers."""
    body = {CODE: struct.pack("<8I", *WORDS), SIDE: table or b"\0"}
    common = struct.pack("<IB", 0, 1) + marks + b"\0" + b"\x04\x78\x1e" + (bytes([len(marks) - 1, code]) + (bytes([side_form]) if b"L" in marks else b"") if marks else b"") + rules
    common += bytes(-len(common) % 4)
    common = struct.pack("<I", len(common)) + common
    at = FRAME + len(common)
    entry = struct.pack("<Iii", at + 4 - FRAME, CODE - (at + 8), 4 * len(WORDS)) + (b"\x04" + struct.pack("<i", SIDE - (at + 17) if table else 0) if b"L" in marks else b"\0") + own
    entry += bytes(-len(entry) % 4)
    body[FRAME] = common + struct.pack("<I", len(entry)) + entry + bytes(4)
    body[HEAD] = bytes([1, 0x1B, 3, form]) + struct.pack("<iIii", FRAME - HEAD - 4, listed, CODE - HEAD, at - HEAD)
    texts = b"\0.shstrtab\0" + table_name + b"\0"
    raw = bytearray(0x5000)
    for place, what in body.items():
        raw[place:place + len(what)] = what
    raw[0x4800:0x4800 + len(texts)] = texts
    heads = [(1, 5 if a == CODE else 4, a, a, a, 0x800, 0x800, 0x1000) for a in body] + [(exceptions.EH_FRAME, 4, HEAD, HEAD, HEAD, 20, 20, 4)] * header
    for i, row in enumerate(heads):
        struct.pack_into("<IIQQQQQQ", raw, 64 + 56 * i, *row)
    for i, row in enumerate([(0,) * 6, (1, 3, 0, 0, 0x4800, len(texts)), (11, 1, 2, SIDE, SIDE, 8)]):
        struct.pack_into("<IIQQQQ", raw, 0x4900 + 64 * i, *row)
    raw[:64] = b"\x7fELF\x02\x01\x01" + bytes(9) + struct.pack("<HHIQQQIHHHHHH", 3, 183, 1, 0, 64, 0x4900 if names else 0, 0, 64, 56, len(heads), 64, 3 if names else 0, 1 if names else 0)
    return bytes(raw)


class Places(unittest.TestCase):
    def read(self, *args, words=WORDS, **more):
        return exceptions.places(program(*args, **more), CODE, words)

    def test_catch_and_cleanup(self):
        found, unread = self.read(side([(4, 4, 20, 1), (12, 4, 24, 0)], CATCH))
        self.assertEqual([(p.at, p.calls, p.catches) for p in found], [(CODE + 20, (1,), True), (CODE + 24, (3,), False)])
        self.assertEqual(unread, {})

    def test_one_place_for_two_calls(self):
        found, _ = self.read(side([(4, 12, 20, 1)], CATCH))
        self.assertEqual([p.calls for p in found], [(1, 3)])

    def test_chain(self):
        """First a cleanup, behind it in the chain a `catch`."""
        self.assertTrue(self.read(side([(4, 4, 20, 1)], b"\x00\x01" + CATCH))[0][0].catches)
        self.assertFalse(self.read(side([(4, 4, 20, 1)], CLEAN))[0][0].catches)
        self.assertTrue(self.read(side([(4, 4, 20, 1)], b"\x7f\x00"))[0][0].catches)

    def test_no_place(self):
        for table in (None, side([(4, 4, 0, 0)]), side([]), side([(8, 4, 20, 0)])):
            self.assertEqual(self.read(table), ([], {}))
        self.assertEqual(self.read(marks=b"zR"), ([], {}))

    def test_what_stands_behind_the_entry_is_not_read(self):
        """clang lets the length of the first table reach into the second."""
        found, unread = self.read(side([(4, 4, 20, 1), (16, 4, 21, 0)], CATCH))
        self.assertEqual(([p.calls for p in found], unread), ([(1,)], {}))

    def test_no_instruction_there(self):
        """One call leads to an address between two instructions, or to data. The other one is still read."""
        found, unread = self.read(side([(4, 4, 21, 1), (12, 4, 24, 0)], CATCH))
        self.assertEqual(([p.calls for p in found], [*unread]), ([(3,)], [1]))
        self.assertIn("where no instruction can stand", unread[1])
        found, unread = self.read(side([(4, 4, 4, 1)], CATCH, lead=b"\x1b" + struct.pack("<i", 0x800)))
        self.assertEqual((found, [*unread]), ([], [1]))

    def test_piece_of_its_own(self):
        """The table gives the place from another start: the compiler has moved it away."""
        there = CODE + 0x100
        self.assertEqual(self.read(side([(4, 4, 8, 1)], CATCH, lead=b"\x1b" + struct.pack("<i", there - (SIDE + 1))))[0][0].at, there + 8)

    def test_cut_off(self):
        _, unread = self.read(side([(4, 4, 20, 1)], b"\x80" * 12))
        self.assertIn("too long", unread[1])

    def test_unknown_forms_are_said(self):
        for more in (dict(form=0xFF), dict(marks=b"zX"), dict(marks=b"eh"), dict(header=False, names=True), dict(header=False), dict(listed=0, names=True), dict(listed=0), dict(side_form=0x9B)):
            data = program(side([(4, 4, 20, 1)], CATCH), **more)
            with self.assertRaises(ValueError):
                exceptions.places(data, CODE, WORDS)
            line, = exceptions.lines(data, {"f": (CODE, WORDS)})
            self.assertTrue(line.startswith("NOT LOOKED AT: whether f goes on somewhere after a C++ exception."), line)
        for more in (dict(header=False), dict(listed=0)):                       # The names of the sections show that there is no exception table.
            self.assertEqual(self.read(names=True, table_name=b".rodata", **more), ([], {}))

    def test_unknown_form_of_the_calls(self):
        for form in (0x81, 0x11, 0xFF):
            table = bytearray(side([(4, 4, 20, 1)], CATCH))
            table[2] = form
            found, unread = self.read(bytes(table))
            self.assertEqual((found, [*unread]), ([], [1, 3]))

    def test_a_broken_entry_of_another_function(self):
        """The list has a second entry, of a function behind this one, and it leads nowhere. This one is still read; the other one is said."""
        data = bytearray(program(side([(4, 4, 20, 1)], CATCH)))
        struct.pack_into("<I", data, HEAD + 8, 2)
        struct.pack_into("<ii", data, HEAD + 20, CODE + 0x100 - HEAD, 0x5000)
        self.assertEqual([p.calls for p in exceptions.places(bytes(data), CODE, WORDS)[0]], [(1,)])
        with self.assertRaises(ValueError):
            exceptions.places(bytes(data), CODE + 0x100, WORDS)
        struct.pack_into("<i", data, HEAD + 20, CODE - 0x100 - HEAD)
        with self.assertRaisesRegex(ValueError, "not sorted"):
            exceptions.places(bytes(data), CODE, WORDS)

    def test_lines(self):
        data = program(side([(4, 4, 20, 1), (12, 4, 24, 0)], CATCH))
        first, second = exceptions.lines(data, {"f": (CODE, WORDS)}, {CODE + 4: "callee"}.get)
        self.assertEqual(first, "ATTENTION: f has a C++ `catch` block at 0x1014, for its call at instruction 1 (callee). If such a call throws a C++ exception, f goes on there. "
                                "THIS RESULT SAYS NOTHING ABOUT THAT: it covers only calls that come back. If that can happen, say so in your answer.")
        self.assertIn("f has a cleanup at 0x1018, for its call at instruction 3. If such a call is left by an exception, or the thread is cancelled there, f goes on at this place, and then the exception or the cancellation goes on to its caller. ", second)
        self.assertEqual(exceptions.lines(program(), {"f": (CODE, WORDS)}), [])

    def test_the_statement_ends_at_the_call(self):
        """Two calls with one place. At the second one the statement ends, so nothing may say that it comes back."""
        first, second = exceptions.lines(program(side([(4, 12, 20, 1)], CATCH)), {"f": (CODE, WORDS)}, {CODE + 12: "__cxa_throw"}.get, {CODE + 12})
        self.assertIn("for its call at instruction 1. If such a call throws", first)
        self.assertEqual(second, "ATTENTION: f has a C++ `catch` block at 0x1014, for its call at instruction 3 (__cxa_throw). The statement ends at this call. THIS RESULT SAYS NOTHING ABOUT WHAT HAPPENS AT 0x1014.")


class Pieces(unittest.TestCase):
    """Whether a function can begin where an entry of the unwind table begins."""
    START, END = CODE, CODE + 4 * len(WORDS)
    ENTRY = b"\x0c\x1f\x00"                                   # The caller's stack pointer is sp + 0.

    def fresh(self, own=b"", rules=ENTRY, **more):
        (first, end, fresh), = exceptions.pieces(program(rules=rules, own=own, **more), self.START, self.END)
        self.assertEqual((first, end), (self.START, self.END))
        return fresh

    def test_a_function_begins(self):
        for marks in (b"zRL", b"zR"):
            self.assertTrue(self.fresh(marks=marks))
            self.assertTrue(self.fresh(b"\x41\x0e\x10\x9d\x02\x9e\x01", marks=marks))      # The frame comes with the second instruction.
        for ahead in (b"\x02\x04", b"\x03\x04\x00", b"\x04\x04\x00\x00\x00"):
            self.assertTrue(self.fresh(ahead + b"\x0e\x10"))
        self.assertTrue(self.fresh(b"\x07\x12"))

    def test_a_frame_stands_there(self):
        for own in (b"\x0e\x10", b"\x9e\x01", b"\x0c\x1d\x10", b"\x0d\x1d", b"\x2d", b"\x05\x1e\x01", b"\x40\x0e\x10", b"\x0f\x01\x30",
                    b"\x02\x00\x0e\x10", b"\x03\x00\x00\x0e\x10", b"\x04\x00\x00\x00\x00\x0e\x10"):          # An advance by 0 is none.
            self.assertFalse(self.fresh(own), own.hex())
        self.assertFalse(self.fresh(rules=b""))
        self.assertFalse(self.fresh(rules=b"\x0c\x1f\x10"))

    def test_unknown_rule_is_said(self):
        for rule in (0x3F, 0x13, 0x01):
            with self.assertRaisesRegex(ValueError, f"a rule of the unwind table that is not known: {rule:#x}"):
                self.fresh(bytes([rule]) + bytes(8))
        with self.assertRaisesRegex(ValueError, "^a rule of an entry is cut off$"):
            exceptions._fresh([self.ENTRY, b"\x04\x01"])

    def test_only_entries_that_meet_the_range(self):
        data = program(rules=self.ENTRY)
        for start, stop, many in ((self.START + 8, self.START + 12, 1), (self.START - 8, self.START + 4, 1), (self.START - 8, self.START, 0), (self.END, self.END + 8, 0)):
            self.assertEqual(len(exceptions.pieces(data, start, stop)), many)
        self.assertIsNone(exceptions.pieces(program(header=False), self.START, self.END))


class Names(unittest.TestCase):
    THROW = ("__cxa_throw", "__cxa_rethrow", "_Unwind_Resume", "_ZSt17__throw_bad_allocv", "_ZSt20__throw_length_errorPKc", "_ZSt24__throw_out_of_range_fmtPKcz", "_ZNSt3__120__throw_length_errorB8ne180100EPKc",
             "_ZNSt6__ndk120__throw_length_errorEPKc", "_ZSt17rethrow_exceptionNSt15__exception_ptr13exception_ptrE", "__cxa_throw@plt")

    def test_refused(self):
        for name in self.THROW:
            with self.assertRaisesRegex(SystemExit, "it throws a C\\+\\+ exception and does not come back"):
                joint.refuse_unfit([name], delete=True)
            self.assertFalse(joint.stays_away(name))              # The caller can catch it and come back, after the system calls of malloc and the unwinder.

    def test_others_pass(self):
        names = ["callee", "throw_ball", "my_throw", "rethrow", "_Z5throwv", "__cxa_begin_catch", "__cxa_guard_acquire"]
        joint.refuse_unfit(names, delete=True)
        self.assertFalse(any(map(joint.stays_away, names)))


if __name__ == "__main__":
    unittest.main()
