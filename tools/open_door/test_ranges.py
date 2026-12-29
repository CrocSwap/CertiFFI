# SPDX-License-Identifier: Apache-2.0
"""A person supplied an interval. Nothing may silently extend it or select a symbol by the new name."""
import struct
from unittest import mock

from . import listing, memory, naming, paths, ranges, shifted
from .test_choices import Commands, TOP
from .test_open_door import ADD, PAGE, PC, RET, program
from .test_shifted import GOT, TEXT, b_to, bl, multi_program, plt_stub


def span(name, at, length):
    return f"{name} at {at:#x} to {at + length:#x}"


def static(words, others=None):
    """Remove the first function symbol. Leave its executable section and mapping intact."""
    bodies = {"old": words, **(others or {})}
    raw = bytearray(program(bodies))
    sym = PAGE + 4 * sum(map(len, bodies.values()))
    raw[sym + 24:sym + 48] = bytes(24)
    return bytes(raw)


class RangeTests(Commands):
    def test_stripped_leaf(self):
        self.elf.write_bytes(static((ADD, RET, ADD, RET)))
        report = self.all_three(span("add_one", PC + 8, 8))
        self.assertEqual((report["address"], len(report["instructions"])), (PC + 8, 2))
        self.assertIn("A person chose", report["kind"])
        self.assertIn("A person chose", (self.out / "add_one.lean").read_text().splitlines()[0])

    def test_stripped_call(self):
        callee = span("actual", PC, 8)
        caller = span("caller", PC + 8, 20)
        self.elf.write_bytes(static((ADD, RET, 0xA9BF7BFD, 0x910003FD, bl(PC + 16, PC), 0xA8C17BFD, RET)))
        self.all_three(callee)
        self.all_three(caller, callee)
        text = self.command(paths, caller, "--callee", callee)
        self.assertIn(f"--callee '{callee}'", text)
        self.assertIn("call at 2: bl actual.", text)

    def test_movable_call(self):
        callee = span("callee_1", TEXT, 8)
        self.elf.write_bytes(multi_program([("top", TOP, (0xA9BF7BFD, 0x910003FD, bl(TOP + 8, TEXT), 0xA8C17BFD, RET), 0x12, 1)],
                                           extra_chunks=[(TEXT, struct.pack("<II", ADD, RET))]))
        self.all_three(callee)
        self.all_three("top", callee)
        self.command(paths, "top", fails="without a function name")

    def test_named_edges(self):
        self.elf.write_bytes(program({"f": (ADD, RET, ADD, RET)}))
        for at, size in ((PC, 8), (PC + 8, 8)):
            for module in (listing, paths, memory):
                self.command(module, span("m", at, size), fails="inside f")
        self.assertFalse(self.out.exists())

    def test_alignment_and_bounds(self):
        self.elf.write_bytes(static((ADD, RET)))
        for at, length in ((PC + 1, 7), (PC, 7), (PC, 0), (PC + 4, -4)):
            self.command(listing, span("r", at, length), fails="multiples of 4")
        for at, length in ((PC - 4, 12), (PC, 12), (0, 4)):
            self.command(listing, span("r", at, length), fails="one code section")
        self.assertFalse(self.out.exists())

    def test_non_executable(self):
        raw = bytearray(static((ADD, RET)))
        heads, = struct.unpack_from("<Q", raw, 40)
        struct.pack_into("<Q", raw, heads + 64 + 8, 2)
        self.elf.write_bytes(raw)
        self.command(listing, span("bad", PC, 8), fails="code section")

    def test_never_infer_an_end(self):
        for last in (ADD, 0xd503201f, bl(PC + 4, PC + 8), b_to(PC + 4, PC), 0x54ffffe1, 0xd63f0000):
            self.elf.write_bytes(static((RET, last), {"ordinary": (RET,)}))
            self.command(listing, span("x", PC, 8), fails="does not leave")
        for last in (RET, 0xd61f0000, b_to(PC + 4, PC + 8), bl(PC + 4, PC + 8)):
            self.elf.write_bytes(static((ADD, last), {"abort": (RET,)}))
            self.command(listing, span("x", PC, 8))

    def test_external_branches(self):
        for word in (b_to(PC, PC + 12), 0x54000061, 0xb4000060, 0x36000060):
            self.elf.write_bytes(static((word, RET), {"other": (ADD, RET)}))
            self.command(listing, span("x", PC, 8), fails="not the start")
        self.elf.write_bytes(static((b_to(PC, PC + 4), ADD, RET)))
        self.command(listing, span("x", PC, 4), fails="not the start")
        self.command(paths, span("x", PC, 4), "--callee", span("y", PC + 4, 8))

    def test_overlap_and_disagreement(self):
        self.elf.write_bytes(static((ADD, RET, ADD, RET)))
        self.command(paths, span("caller", PC, 16), "--callee", span("inner", PC + 8, 8), fails="overlap")
        with mock.patch.object(ranges, "independent", return_value=(PC, 8, 1)):
            for module in (listing, paths, memory):
                self.command(module, span("m", PC + 8, 8), fails="chose different functions")
        self.assertFalse(self.out.exists())

    def test_stub_or_chooser(self):
        for kind, section, error in ((0x1a, 1, "GNU_IFUNC"), (0x12, 5, "@plt")):
            at = TEXT + 0x800 if section == 5 else TEXT
            self.elf.write_bytes(multi_program([("f", at, (ADD, RET), kind, section),
                                                ("caller", TOP, (bl(TOP, at), RET), 0x12, 1)],
                                               extra_sections=[(".plt", TEXT + 0x800, 16)]))
            self.command(listing, span("x", at, 8), fails=error)
            self.command(listing, span("y", TOP, 8), fails=error)
            self.command(paths, "caller", "--callee", span("x", at, 8), fails=error)
        self.assertFalse(self.out.exists())


    def test_unnamed_stub_identified_by_relocation(self):
        at, slot = TEXT + 0x40, GOT + 24
        stub = plt_stub(at, slot)
        self.elf.write_bytes(multi_program([], jmprel=((slot, 1026, 0, 0),),
                                           extra_chunks=[(at, struct.pack("<III", *stub))]))
        # Even without a .plt section, this range ends in BR and reaches a JUMP_SLOT.
        with self.assertRaisesRegex(SystemExit, "stub for another library"):
            naming.take(self.elf.read_bytes(), span("x", at, 12))
        # A symbol at the stub doesn't make it a function of this file.
        named = multi_program([("puts", at, stub, 0x12, 1)], jmprel=((slot, 1026, 0, 0),))
        with self.assertRaisesRegex(ValueError, "the entry of puts is a stub for another library"):
            shifted.File(named).read_one("puts")
        self.command(listing, span("x", at, 12), fails="stub for another library (@plt)")

    def test_named_caller_with_stripped_callee(self):
        self.elf.write_bytes(static((ADD, RET), {"caller": (0xA9BF7BFD, 0x910003FD, bl(PC + 16, PC), 0xA8C17BFD, RET)}))
        callee = span("chosen", PC, 8)
        self.all_three(callee)
        self.all_three("caller", callee)
        self.command(paths, "caller", "--callee", span("bad", PC + 4, 4), fails="has no name")
