# SPDX-License-Identifier: Apache-2.0
"""A person supplied an interval. Nothing may silently extend it or select a symbol by the new name."""
import struct
from unittest import mock

from . import check, exceptions, listing, memory, naming, paths, ranges, shifted
from .test_choices import Commands, TOP
from .test_open_door import ADD, PAGE, PC, RET, program
from . import test_shared_libraries as shared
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
            self.command(paths, "caller", "--callee", span("x", at, 8), fails=error)
            self.elf.write_bytes(multi_program([("f", at, (ADD, RET), kind, section)], extra_chunks=[(TOP, struct.pack("<2I", bl(TOP, at), RET))],
                                               extra_sections=[(".plt", TEXT + 0x800, 16)]))
            self.command(listing, span("y", TOP, 8), fails=error if kind == 0x1a else "the stub at 0x1800 has a form that this script does not know")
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

    def test_the_unwind_table(self):
        """The file says where its pieces of code begin and end, also without names. A range that says something else is refused."""
        self.elf.write_bytes(static((ADD, RET, ADD, RET)))
        x = span("x", PC, 8)
        with mock.patch.object(exceptions, "pieces", return_value=[(PC, PC + 8, True)]):
            self.assertIn("has an entry with the same start and end. Such an entry can also belong to a part of a function. Nothing here says", self.command(listing, x))
        with mock.patch.object(exceptions, "pieces", return_value=[]):
            self.assertIn("Nothing in the file confirms the start or the end: its unwind table has no entry there.", self.command(listing, x))
        with mock.patch.object(exceptions, "pieces", side_effect=ValueError("broken")):
            self.assertIn("its unwind table can't be read (broken).", self.command(listing, x))
        for module in (listing, paths, memory):
            for found in ([(PC, PC + 16, True)], [(PC - 4, PC + 8, True)], [(PC + 4, PC + 8, True)], [(PC, PC + 4, True), (PC + 4, PC + 8, True)]):
                with mock.patch.object(exceptions, "pieces", return_value=found):
                    self.command(module, x, fails="the unwind table of the file contradicts the range")
            with mock.patch.object(exceptions, "pieces", return_value=[(PC, PC + 8, False)]):
                self.command(module, x, fails="a stack frame stands there already")

    def test_a_jump_back_at_the_end(self):
        """Compilers write it. The person alone is not believed that the function ends there."""
        self.elf.write_bytes(static((0xb4000060, ADD, b_to(PC + 8, PC), RET, b_to(PC + 16, PC))))
        x = span("x", PC, 20)
        self.command(listing, x, fails="does not leave")
        with mock.patch.object(exceptions, "pieces", return_value=[(PC, PC + 20, True)]):
            for module in (listing, paths):
                self.command(module, x)

    def test_a_call_at_the_end(self):
        """Only the unwind table can say that the function ends behind a call of a function without a name."""
        self.elf.write_bytes(static((ADD, bl(PC + 4, PC + 8), RET)))
        x, y = span("x", PC, 8), span("y", PC + 8, 4)
        self.command(listing, x, "--callee", y, fails="does not leave")
        with mock.patch.object(exceptions, "pieces", side_effect=lambda data, start, stop: [(start, stop, True)]):
            self.assertEqual(naming.take(self.elf.read_bytes(), x, [y])[0].found, True)

    def test_names_that_are_left(self):
        self.elf.write_bytes(static((ADD, RET), {"other": (ADD, RET)}))
        self.command(listing, span("other", PC, 8), fails="the program has another function other")
        self.command(listing, span("x", PC + 8, 8), fails="has a name in the file, other. Give that name")
        self.command(listing, span("x", PC, 16), fails="inside the range")
        raw = bytearray(self.elf.read_bytes())
        sym = PAGE + 16 + 48                                    # `other` without a length, as assembly leaves it.
        self.assertEqual(struct.unpack_from("<QQ", raw, sym + 8), (PC + 8, 8))
        raw[sym + 16:sym + 24] = bytes(8)
        self.elf.write_bytes(raw)
        self.command(listing, span("x", PC + 8, 8))

    def test_a_jump_to_a_described_place(self):
        """A function without a name that only the author describes: a jump to it is as good as a call."""
        self.elf.write_bytes(multi_program([], extra_chunks=[(TOP, struct.pack("<2I", ADD, b_to(TOP + 4, TEXT))), (TEXT, struct.pack("<2I", ADD, RET))]))
        x, y = span("x", TOP, 8), f"y at {TEXT:#x}"
        for module in (listing, paths):
            self.command(module, x, fails="give --assumed 'NAME at")
            self.command(module, x, "--assumed", f"y at {TEXT + 4:#x}", fails="not the start of another function")
            self.command(module, x, "--assumed", y)
            for found, why in (([(TEXT - 8, TEXT + 8, True)], "lies inside the piece of code"), ([(TEXT, TEXT + 8, False)], "part of a function that the compiler moved away")):
                with mock.patch.object(exceptions, "pieces", side_effect=lambda data, start, stop: found if start == TEXT else []):
                    self.command(module, x, "--assumed", y, fails=why)

    def test_a_chooser_without_a_name(self):
        """In a stripped file only an entry for the loader (IRELATIVE, 1032) says which code chooses."""
        self.elf.write_bytes(multi_program([], jmprel=((GOT + 24, 1032, 0, TEXT),),
                                           extra_chunks=[(TEXT, struct.pack("<2I", ADD, RET)), (TOP, struct.pack("<2I", ADD, b_to(TOP + 4, TEXT)))]))
        for module in (listing, paths):
            self.command(module, span("x", TEXT, 8), fails="GNU_IFUNC")
            self.command(module, span("y", TOP, 8), "--assumed", f"x at {TEXT:#x}", fails="GNU_IFUNC")

    def test_names_without_a_type(self):
        """Assembly has them, for functions as well as for marks inside of one. One with a length that contradicts is refused, the others are said."""
        data = bytearray(program({"f": (ADD, ADD, RET), "g": (ADD, RET)}))
        table = [at for at in range(0, len(data) - 24) if data[at + 4:at + 5] in (b"\x02", b"\x12") and struct.unpack_from("<Q", data, at + 8)[0] in (PC, PC + 12)]
        self.assertEqual(len(table), 2)
        for at in table:
            data[at + 4] &= 0xF0
        for size, start, length, why in ((12, PC, 12, None), (12, PC + 4, 8, "contradicts the range"), (12, PC, 20, "contradicts the range"), (0, PC, 12, None), (0, PC, 20, None)):
            for at in table:
                struct.pack_into("<Q", data, at + 16, size if struct.unpack_from("<Q", data, at + 8)[0] == PC else size and 8)
            self.elf.write_bytes(data)
            x = span("x", start, length)
            for module in (listing, paths):
                self.command(module, x, **({"fails": why} if why else {}))
            if not why:
                said = naming.take(bytes(data), x)[0].notice()
                self.assertIn("The file has the name f with the same start and end, but not as that of a function, so this command can't take it" if size else
                              f"Names that don't tell where a function begins and ends stand in this range: f at {PC:#x}", said)
                self.assertIn("Nothing in the file confirms" if not size else "The file's unwind table doesn't confirm the start or the end", said)

    def test_a_command_without_described_functions(self):
        """`memory` and `example` have no option for them, so they must not advise one."""
        self.elf.write_bytes(static((ADD, b_to(PC + 4, PC + 8), ADD, RET)))
        with self.assertRaises(SystemExit) as said:
            naming.take(self.elf.read_bytes(), span("x", PC, 8))
        self.assertIn("This command doesn't support that. If a function begins there, `listing` and `paths` take it", str(said.exception))
        self.assertNotIn("0xEND", str(said.exception))
        self.elf.write_bytes(static((ADD, b_to(PC + 4, PC + 16), ADD, RET, ADD, RET)))
        with self.assertRaisesRegex(SystemExit, "This command doesn't support that"):          # A range behind --callee doesn't change that.
            naming.take(self.elf.read_bytes(), span("x", PC, 8), [span("y", PC + 8, 8)])

    def test_a_name_at_the_start_that_could_be_taken_over(self):
        """A function name without a length, or a name without a type, may stand there: assembly has both. Another file can take it over, so the answer has to say it."""
        for info, size in ((0x12, 0), (0x10, 0), (0x10, 8), (0x11, 0), (0x11, 8)):
            data = multi_program([("old", TEXT, (ADD, RET), info, 1)])
            for at in range(0, len(data) - 24):
                if data[at + 4] == info and struct.unpack_from("<QQ", data, at + 8) == (TEXT, 8):
                    data = data[:at + 16] + struct.pack("<Q", size) + data[at + 24:]
            x, *_ = naming.take(data, span("x", TEXT, 8))
            self.assertIn("the name old with the same start and end, but not as that of a function" if size else f"stand in this range: old at {TEXT:#x}", x.notice(), (info, size))
            self.assertIn('or if another file takes over the name "old", a call can run other code', "\n".join(check.moved_lines(data, x, TEXT, joint=True)))
        data = multi_program([], extra_chunks=[(TEXT, struct.pack("<2I", ADD, RET))])
        x, *_ = naming.take(data, span("x", TEXT, 8))
        self.assertNotIn("takes over", "\n".join(check.moved_lines(data, x, TEXT, joint=True)))

    def test_a_table_that_cannot_be_read_at_a_jump(self):
        data = multi_program([], extra_chunks=[(TEXT, struct.pack("<2I", ADD, RET)), (TOP, struct.pack("<2I", ADD, b_to(TOP + 4, TEXT)))])
        for more, said in (({"side_effect": ValueError("rule 0x13")}, "The file's unwind table can't be read (rule 0x13), so nothing shows whether a function begins at"), ({"return_value": None}, "")):
            file, target = shifted.File(data), naming.Entry("y", TEXT)
            file.assumed = (target,)
            with mock.patch.object(exceptions, "pieces", **more):
                file.called("x", TOP, 1, 2, TEXT, (), tail=True)
            self.assertEqual("unwind table" in target.notice(), bool(said))
            self.assertTrue(target.notice().startswith(said))

    def test_a_moved_part_with_a_name(self):
        """The name doesn't make a function of it. An entry that begins earlier says nothing about a name inside of it."""
        self.elf.write_bytes(multi_program([("part", TEXT + 16, (ADD, RET), 0x12, 1)], extra_chunks=[(TEXT, struct.pack("<2I", ADD, RET)), (TOP, struct.pack("<2I", ADD, b_to(TOP + 4, TEXT)))]))
        data = self.elf.read_bytes()
        at, = [f.address for f in naming.table(data)[0]["part"]]
        for piece, fails in (((at, at + 8, False), "a stack frame stands there already"), ((at, at + 8, True), None), ((at - 8, at + 8, False), None)):
            file = shifted.File(data)
            file.assumed = ("part",)
            with mock.patch.object(exceptions, "pieces", return_value=[piece]):
                if fails:
                    with self.assertRaisesRegex(ValueError, fails):
                        file.called("x", TOP, 1, 2, at, (), tail=True)
                else:
                    self.assertEqual(file.called("x", TOP, 1, 2, at, (), tail=True).name, "part")
                self.assertEqual(file.called("x", TOP, 1, 3, at, ()).name, "part")
        with mock.patch.object(exceptions, "pieces", side_effect=ValueError("rule 0x13")):
            self.assertEqual([file.called("x", TOP, 1, 2 + more, at, (), tail=not more).unread for more in (0, 1)], ["rule 0x13", None])

    def test_a_call_through_a_register(self):
        """`listing` takes it in a function with a name, so it takes it in a range, too, also if another range stands beside it."""
        blr = 0xd63f0020
        self.elf.write_bytes(multi_program([], extra_chunks=[(TEXT, struct.pack("<2I", ADD, RET)), (TOP, struct.pack("<4I", blr, bl(TOP + 4, TEXT), ADD, RET))]))
        self.command(listing, span("top", TOP, 16), "--callee", span("x", TEXT, 8))
        self.elf.write_bytes(multi_program([], extra_chunks=[(TOP, struct.pack("<3I", blr, ADD, RET))]))
        self.command(listing, span("top", TOP, 12))

    def test_a_function_that_only_the_other_table_names(self):
        """With fixed addresses only .symtab is read for the names that one can give. An exported name counts all the same, also if .symtab has the same name somewhere else."""
        self.elf.write_bytes(static((ADD, ADD, RET), {"out": (ADD, RET)}))
        real = naming.definitions
        for kind, at, size, why in ((naming.FUNCTION, PC, 12, None), (naming.FUNCTION, PC, 8, "the file has the name out for"), (naming.FUNCTION, PC + 4, 4, "the file has the name out for"),
                                    (naming.CHOOSER, PC, 12, "chooser"), (naming.CHOOSER, PC + 4, 0, "chooser")):
            with mock.patch.object(naming, "definitions", lambda file: [*real(file), ("out", kind, at, size, 1)]):
                for module in (listing, paths):
                    self.command(module, span("x", PC, 12), **({"fails": why} if why else {}))
                if why:
                    continue
                for table in (True, None):
                    with mock.patch.object(exceptions, "pieces", return_value=[(PC, PC + 12, True)] if table else None):
                        said = naming.take(self.elf.read_bytes(), span("x", PC, 12))[0].notice()
                    self.assertIn("The file has the name out with the same start and end, but only in its table of exported names, so this command can't take it.", said)
                    for false in ("No name in the file", "Nothing in the file", "don't tell where"):
                        self.assertNotIn(false, said)
                    self.assertIn("has an entry with the same start and end" if table else "doesn't confirm the start or the end: it has no unwind table", said)


class RangesInAProgramWithALoader(Commands):
    """Fixed addresses and shared libraries. The names are gone, as after `strip`."""
    def write(self, words=(ADD, RET), **how):
        raw = shared.program(words, **how)
        row = struct.pack("<BBHQQ", 0x12, 0, 1, TEXT, 4 * len(words))
        self.assertEqual(raw.count(row), 1)
        at = raw.index(row) - 4
        self.elf.write_bytes(raw[:at] + bytes(24) + raw[at + 24:])

    def test_a_function_without_a_name(self):
        self.write()
        report = self.all_three(span("n", TEXT, 8))
        self.assertEqual((report["address"], len(report["instructions"])), (TEXT, 2))

    CALL = (0xA9BF7BFD, 0x910003FD, bl(TEXT + 8, shared.STUB), 0xA8C17BFD, RET)

    def test_a_call_of_the_library(self):
        name = span("n", TEXT, 20)
        self.write(self.CALL)
        self.command(listing, name, "--assumed", "puts", fails="at the first call, and it doesn't lead to the linker's table")
        self.write(self.CALL, closed=((shared.DATA, 1 << 16),))
        now = self.elf.read_bytes().replace(struct.pack("<QQ", 3, GOT), struct.pack("<QQ", 24, 0))          # As with -z now.
        self.elf.write_bytes(now)
        self.command(listing, name, "--assumed", "puts")
        self.command(paths, name, "--assumed", "puts")
        self.command(paths, name, "--assumed", "strlen", fails="no call of it in n")
        self.command(paths, name, fails="puts at instruction 2")

    def test_a_slot_that_the_loader_fills_twice(self):
        """Nobody can say then which function the stub leads to."""
        self.write(self.CALL, closed=((shared.DATA, 1 << 16),), relocations=((shared.SLOT, shared.GLOB_DAT, 1, 0),))
        now = self.elf.read_bytes().replace(struct.pack("<QQ", 3, GOT), struct.pack("<QQ", 24, 0))
        self.elf.write_bytes(now)
        for module in (listing, paths):
            self.command(module, span("n", TEXT, 20), "--assumed", "puts", fails="--assumed puts: no call of it in n")
            self.command(module, span("n", TEXT, 20), "--assumed", f"p at {shared.STUB:#x}", fails="is a stub for another library")
        self.command(paths, span("n", TEXT, 20), fails=f"{shared.STUB:#x} at instruction 2")

    def test_an_exit_of_a_function_that_never_returns(self):
        """The call of the exit is the last instruction: nothing stands behind it, and only --exit says that the function ends there. The unwind table must confirm the end of the range."""
        name = span("n", TEXT, 12)
        self.write((0xA9BF7BFD, 0x910003FD, bl(TEXT + 8, shared.STUB)), closed=((shared.DATA, 1 << 16),))
        self.elf.write_bytes(self.elf.read_bytes().replace(struct.pack("<QQ", 3, GOT), struct.pack("<QQ", 24, 0)))          # As with -z now.
        self.command(paths, name, "--exit", "puts", fails="does not leave the function")
        with mock.patch.object(ranges, "confirmed", return_value=True):
            said = self.command(paths, name, "--exit", "puts")
            self.assertIn("exit at 2: a call (BL) of puts at", said)
            for more in ((), ("--assumed", "puts"), ("--never", "puts")):
                with self.subTest(more):
                    self.command(paths, name, *more, fails="missing RET: n")
            self.command(paths, name, "--exit", "strlen", fails="--exit strlen: no jump to it and no call of it in n")

    def test_a_stub_is_no_function(self):
        self.write()
        for module in (listing, paths):
            self.command(module, span("n", shared.STUB, 16), fails="linker stub")

    def test_what_the_loader_writes_is_still_read(self):
        for why, how in (("which is code or not in a segment that can be written", dict(relocations=((TEXT, shared.GLOB_DAT, 1, 0),))),
                         ("relocation", dict(relocations=((shared.FREE, 9999, 1, 0),)))):
            self.write(**how)
            for module in (listing, paths):
                with self.subTest(why=why, module=module.__name__):
                    self.command(module, span("n", TEXT, 8), fails=why)
