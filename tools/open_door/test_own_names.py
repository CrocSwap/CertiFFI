# SPDX-License-Identifier: Apache-2.0
"""own_names.py: variables and functions of this file that its code finds through the loader's table. Each wrong case differs in one point from a right one."""
import contextlib
import hashlib
import io
import pathlib
import platform
import shutil
import struct
import subprocess
import tempfile
import unittest
from unittest import mock

from . import joint, outer, own_names, paths, shifted, stack_guard, stubs
from .test_joint_files import COUNT, F, G, LEN_SLOT, LEN_STUB, LINK, file, late_file, to_data
from .test_shifted import RET, ldr_uoff
from .test_stack_guard import GLOB_DAT, RELATIVE, SLOT

OPEN = LINK + (1 << 16)
ALL = ((COUNT, 8),)
FIRST = [("__stack_chk_guard", 0x11, 8), ("__stack_chk_fail", 0x12, 0), ("strlen", 0x12, 0)]


def counted(got, names):
    """The made-up files have no section for the names that the loader reads, and a real one has."""
    got.sections = [*got.sections, (0, 11, 2, got.tags[stack_guard.SYMTAB], 0, 24 * (len(names) + 1), 0, 0, 8, 24)]
    got.tags[10] = 1 + sum(len(n) + 1 for n, *_ in names)
    return got


def program(name="level", info=0x11, size=8, at=COUNT, section=7, places=((LINK, 4, 0),), more=(), words=None, also=()):
    """The program of test_joint_files. Its symbol number 4 is a variable of the file itself, and the loader writes its address at each of `places`: (address, number, addend). `also`: further names."""
    got = counted(shifted.File(file(words, symbols=(names := [*FIRST, (name, info, size), *also]), relocations=((SLOT, GLOB_DAT, 1, 0), *((p, GLOB_DAT, n, a) for p, n, a in places), *more))), names)
    plain, where = got.bytes, got.tags[stack_guard.SYMTAB] + 24 * 4
    def read(start, count):
        raw = bytearray(plain(start, count))
        for i, b in enumerate(struct.pack("<HQ", section, at)):           # Section and value of this one symbol.
            if start <= where + 6 + i < start + count:
                raw[where + 6 + i - start] = b
        return bytes(raw)
    got.bytes = read
    return got


class Place(unittest.TestCase):
    def refused(self, why, data, at=LINK, width=8, ranges=ALL):
        with self.assertRaisesRegex(ValueError, why):
            own_names.place(data, at, width, ranges)

    def test_accepted(self):
        for info in (0x11, 0x10, 0x21, 0xA1):                   # A variable, a symbol without a type, a weak one, and one that is unique in the process.
            self.assertEqual(own_names.place(program(info=info), LINK, 8, ALL), ("level", COUNT, "variable", info >> 4))

    def test_it_must_be_given_whole(self):
        for ranges in ((), ((COUNT, 4),), ((COUNT + 4, 8),)):
            self.refused("Give the whole variable, 8 bytes, with --variable level", program(), ranges=ranges)

    def test_a_name_of_another_file(self):
        self.refused("doesn't hold the address of a variable or function of this file", program(section=0))

    def test_what_stands_there(self):
        for info, why in ((0x12, "not the beginning of exactly one function"), (0x16, "memory of a thread"), (0x1A, "picks when it starts")):
            self.refused(why, program(info=info))
        self.refused("doesn't move with the file", program(section=0xfff1))

    def test_names_that_programs_replace(self):
        for name in ("stderr", "environ", "optarg", "argp_program_version", "__malloc_hook"):
            self.refused("variable of the C library", program(name=name))
        with mock.patch.object(own_names, "soname", lambda _: "libc.so.6"):
            self.refused("variable of the C library", program())

    def test_the_entry(self):
        self.refused("addend", program(places=((LINK, 4, 8),)))
        self.refused("can still be written", program(places=((OPEN, 4, 0),)), at=OPEN)
        self.refused("more than once", program(places=((LINK, 4, 0), (LINK, 4, 0))))
        self.refused("more than once", program(places=((LINK, 4, 0), (LINK + 4, 4, 0))))
        self.refused("only the whole address of level", program(), width=4)
        self.refused("only the whole address of level", program(), at=LINK + 4, width=4)
        self.refused("doesn't hold", program(places=(), more=((LINK, RELATIVE, 0, COUNT),)))

    def test_a_second_name(self):
        self.refused("2 entries with the name level", program(also=[("level", 0x11, 8)]))
        real = own_names.symbols(data := program(also=[("other", 0x11, 8)]))
        for at, size, room in ((COUNT, 8, True), (COUNT + 4, 8, True), (COUNT - 4, 8, True), (COUNT + 8, 8, False), (COUNT - 8, 8, False)):
            data.loader_symbols = {**real, "other": [(5, 1, 0, 7, at, size)]}
            if room:
                self.refused("level has another name that others can see, 'other'", data)
            else:
                self.assertEqual(own_names.place(data, LINK, 8, ALL).name, "level")
        data.loader_symbols = {**real, "other": [(5, 1, 0, 0, COUNT, 8)]}            # One of another file.
        self.assertEqual(own_names.place(data, LINK, 8, ALL).name, "level")

    def test_how_many_names(self):
        data = program()
        data.sections = [h for h in data.sections if h[1] != 11]
        self.refused("doesn't say how many names", data)

    def test_a_copy(self):
        self.refused("makes a copy of it", program(more=((COUNT, stack_guard.COPY, 3, 0),)))


def behind_stub(name="twice", info=0x12, size=8, at=G, late=False, assumed=("twice",), own=True, also=(), **how):
    """The program of test_joint_files. The function behind its stub is one of the file itself, at G."""
    got = counted(shifted.File((late_file if late else file)(symbols=(names := [*FIRST[:2], (name, info, size), *also]), **how)), names)
    plain, where = got.bytes, got.tags[stack_guard.SYMTAB] + 24 * 3
    def read(start, count):
        raw = bytearray(plain(start, count))
        for i, b in enumerate(struct.pack("<HQ", 7, at)):
            if start <= where + 6 + i < start + count:
                raw[where + 6 + i - start] = b
        return bytes(raw)
    got.bytes, got.assumed, got.own = read, assumed, {} if own else None
    return got


class Assumed(unittest.TestCase):
    """A function of this file that is called through its stub, and that the author only describes (--assumed)."""
    def refused(self, why, data):
        with self.assertRaisesRegex(ValueError, why):
            stubs.at(data, LEN_STUB)
        self.assertFalse(data.own)                              # Nothing is told of what was refused.

    def test_accepted_and_told(self):
        for info in (0x12, 0x22, 0xA2):                         # An ordinary one, a weak one, and one that is unique in the process.
            data = behind_stub(info=info)
            found = stubs.at(data, LEN_STUB)
            self.assertEqual((found.name, found.slot, found.own, found.version), ("twice", LEN_SLOT, G, None))
            self.assertEqual(data.own, {LEN_SLOT: ("twice", G, "described", info >> 4)})
            self.assertIn("this file has a function of this name itself", str(found))

    def test_only_if_somebody_assumes_it(self):
        self.refused("give --assumed twice", behind_stub(assumed=()))
        self.refused("give --assumed twice", behind_stub(assumed=("other",)))
        self.refused("give --assumed twice", behind_stub(own=False))                 # A command that doesn't tell its reader.

    def test_what_it_is(self):
        for info, why in ((0x11, "a symbol of type 1"), (0x10, "a symbol of type 0"), (0x16, "memory of a thread"), (0x1A, "picks when it starts")):
            self.refused(why, behind_stub(info=info))
        self.refused("with 0 bytes", behind_stub(size=0))

    def test_names_that_programs_replace(self):
        for name in ("malloc", "free", "aligned_alloc"):
            self.refused("programs do that on purpose", behind_stub(name=name, assumed=(name,)))

    def test_twice_in_the_file(self):
        self.refused("2 entries with the name twice", behind_stub(also=[("twice", 0x12, 8)]))

    def test_special_marks(self):
        for marks in (1, 2, 3, 0x80):
            data = behind_stub()
            data.loader_symbols = {**own_names.symbols(data), "twice": [(3, 2, marks, 7, G, 8)]}
            self.refused("has special marks", data)

    def test_the_statement_ends_in_front_of_it(self):
        """--exit: nothing is said about what the stub leads to, so nothing is assumed of it."""
        for name in ("twice", "free"):
            data = behind_stub(name=name, assumed=())
            data.fronts = (name,)
            self.assertEqual((stubs.at(data, LEN_STUB).own, data.own), (G, {}))
        data.fronts = ("other",)
        self.refused("give --assumed free", data)

    def test_no_name_writes_a_line(self):
        name = "twice\nCHECKED"
        self.refused("has signs that no name", behind_stub(name=name, assumed=(name,)))

    def test_the_slot(self):
        self.refused("can still be written", behind_stub(closed=()))
        self.refused("for the first time", behind_stub(late=True))
        data = behind_stub(late=True)                           # Only the joint claim has room for a slot that the loader fills at the first call.
        data.late = True
        self.assertEqual((stubs.at(data, LEN_STUB).late, data.own), (True, {LEN_SLOT: ("twice", G, "described", 1)}))


class Command(unittest.TestCase):
    CODE = (to_data(LINK), ldr_uoff(3, 2, 1, LINK & 0xfff), RET)

    def check(self, data, links, ranges=ALL):
        return stack_guard.check_adrp(data, "f", 0, ("load", LINK & 0xfff, 8), LINK & ~0xfff, ranges, links)

    def test_only_a_command_that_tells_its_reader(self):
        data, links = program(), {}
        with self.assertRaisesRegex(ValueError, "accesses the relocation"):
            self.check(data, links)
        data.own = {}
        with self.assertRaisesRegex(ValueError, "accesses the relocation"):
            self.check(data, None)                              # This claim has no room for an address of the loader.
        self.assertEqual(data.own, {})
        self.assertTrue(self.check(data, links))
        self.assertEqual((links, data.own), ({LINK: COUNT}, {LINK: ("level", COUNT, "variable", 1)}))

    def test_together_with_outer(self):
        """The option decides: with --outer the address of a variable of this file is only a number, and nothing is assumed. Never both. One of another file is still a case for --outer."""
        data = program()
        data.own, data.outer, data.outside_names = {}, {}, ()
        self.assertTrue(self.check(data, {}))
        self.assertEqual((data.outer, data.own[LINK].name), ({}, "level"))
        data = program()
        data.own, data.outer, data.outside_names = {}, {}, ("level",)
        links = {}
        self.assertTrue(self.check(data, links, ()))
        self.assertEqual((data.own, data.outer, links), ({}, {LINK: "level"}, {}))
        with self.assertRaisesRegex(ValueError, "Give only one"):
            self.check(data, {})
        data = program(section=0)
        data.own, data.outer, data.outside_names = {}, {}, ("level",)
        self.assertTrue(self.check(data, {}))
        self.assertEqual((data.own, data.outer), ({}, {LINK: "level"}))

    def test_a_second_name_of_the_same_variable(self):
        """--outer names one, --variable the other: the bytes count, not the name."""
        data = program(also=(("other", 0x11, 8),))
        data.own, data.outer, data.outside_names = {}, {}, ("level",)
        with self.assertRaisesRegex(ValueError, "level is given with --outer, and the same variable with --variable"):
            self.check(data, {}, ((COUNT + 4, 4),))

    def test_a_refusal_names_the_instruction(self):
        data = program()
        data.own = {}
        with self.assertRaisesRegex(ValueError, "^instruction 0 of f: the code reaches level"):
            self.check(data, {}, ())


class Words(unittest.TestCase):
    def test_the_sentence(self):
        var, fun, far = own_names.Own("level", COUNT, "variable"), own_names.Own("twice", G, "function"), own_names.Own("rate", G, "described")
        found = {LINK: var, LINK + 8: var, LINK + 16: fun, LINK + 24: far}
        first, second, last = own_names.lines(found)            # Each name once, and nothing for a function that is only described.
        self.assertTrue(first.startswith("ASSUMED, NOT PROVED: when the program runs, level is the one of this file."))
        self.assertIn("-no-pie", first)
        self.assertTrue(second.startswith("ASSUMED, NOT PROVED: when the program runs, twice is the one of this file."))
        self.assertIn("LD_PRELOAD is one way", second)
        self.assertIn("No program was looked at", last)
        self.assertEqual(own_names.lines(found, ["LOOKED AT"])[2:], ["LOOKED AT"])
        self.assertEqual((own_names.lines({}), own_names.lines({LINK: far}), own_names.lines({LINK: far}, ["LOOKED AT"])), ([], [], ["LOOKED AT"]))
        self.assertEqual([own_names.conditional(x) for x in (found, {LINK: var}, {LINK: far}, {})], ["level and twice being the ones of this file", "level being the one of this file", "", ""])
        told = own_names.told(found)
        self.assertEqual(len(told), 4)
        self.assertIn("ASSUMED of rate, whatever file it comes from", told[3])
        self.assertNotIn("is the one of this file", told[3])

    def test_names_that_several_files_bring(self):
        for bound, word in ((1, None), (2, "is a weak name"), (10, "is a unique name")):
            for kind in ("variable", "function"):
                said = own_names.condition(own_names.Own("level", COUNT, kind, bound))
                self.assertEqual(len(said), 1 + bool(word))
                if word:
                    self.assertIn(word, said[1])
                    self.assertIn("this condition is often FALSE", said[1])

    def test_who_may_change_a_variable(self):
        """Every function that could reach a variable is named, with what its description says."""
        var, far = own_names.Own("level", COUNT, "variable"), own_names.Own("rate", G, "described")
        lines = own_names.quiet_lines
        self.assertEqual(lines({}, {"strtod": {}}, ["mine"]), [])
        said, = lines({LINK: var}, {"strtod": {}, "rate": {}}, ["level", "mine"])      # Others know level by its name, but not mine.
        self.assertEqual(said, "ASSUMED, NOT PROVED: strtod and rate do not change level. Other files can reach level by its name.")
        first, second = lines({LINK: far}, {"strtod": {}, "rate": {"mine": False}}, ["mine"])
        self.assertEqual(first, "ASSUMED, NOT PROVED: rate does not change mine. rate stands in this file and could.")
        self.assertEqual(second, "ASSUMED, TOO: rate changes no variable of this file that its description does not name. If it does, for example a counter of its own, the description is false, and the result says nothing about the call.")
        self.assertEqual(lines({LINK: far}, {"rate": {"mine": True}}, ["mine"])[0], "The description lets rate change mine.")
        self.assertEqual(lines({LINK: far}, {"rate": {}}, []), [second])
        kept = "rate may also change memory of its own and of the C library. A variable of this file that the statement does not name can be such memory: the result does not say what stands in it afterwards."
        self.assertEqual(lines({LINK: far}, {"rate": {}}, [], {"rate"}), [kept])                               # `library := true`
        self.assertEqual(lines({LINK: far}, {"rate": {"mine": False}}, ["mine"], {"rate"}), [first, kept])     # A variable that the statement names lies apart from that memory.

        self.assertEqual(lines({}, {"rate": {}, "strtod": {}}, [], (), ["rate"]), [second])                    # Called directly, by no name that others can take.

    def test_which_code_was_searched(self):
        self.assertEqual(own_names.searched("rate", False, False), "")
        line = " That was the rate of this file. If the loader takes another one, nobody has looked at that one: that it makes no system call{} is then only assumed."
        self.assertEqual(own_names.searched("rate", True, True), line.format(""))
        self.assertEqual(own_names.searched("rate", False, True), line.format(" and changes no memory of the C library"))

    def test_an_address_that_is_asked_for_by_name(self):
        for kind, word in (("variable", True), ("function", True), ("described", False)):
            self.assertEqual(own_names.place_line(own_names.Own("rate", G, kind)), " For rate that is so only if rate is the one of this file: see ASSUMED above." * word)
        self.assertEqual(own_names.place_line(None), "")

    def test_which_names_the_first_lines_tell(self):
        var, code, far = (own_names.Own(n, G, kind) for n, kind in (("level", "variable"), ("twice", "function"), ("rate", "described")))
        self.assertEqual(own_names.assumed_names({1: var, 2: code, 3: far, 4: var}), ["level", "twice"])
        self.assertEqual(own_names.assumed_names({3: far}), [])

    def test_the_answer_about_a_described_function(self):
        def far(*names, late=False):
            outside = {("f", i): stubs.Stub(n, LEN_STUB + 64 * i, LEN_SLOT + 8 * i, None, None, late, None if n == "strlen" else G) for i, n in enumerate(names)}
            functions = [dict(name=n, contract="strlen" * (n == "strlen"), start=LEN_STUB + 64 * i, calls=[F + 4 * i], inner=[], jumps=[]) for i, n in enumerate(names)]
            return "\n".join(joint.far_lines(functions, [{"function": n, "room": 64} for n in names], outside, {"f": (F, [0, 0, RET])}))
        own, both, other = far("twice"), far("twice", "strlen"), far("strlen")
        for said in (own, both):
            self.assertIn("ASSUMED of twice, whatever file it comes from. This file has a function twice, and nobody has compared its code with the description.", said)
            self.assertIn("the loader writes the address of twice, of this file or of an earlier one, into the slot", said)
        self.assertNotIn("in the library that the file names", own)
        self.assertIn("finds each of the other functions in the library that the file names", both)
        self.assertIn("finds each of these functions in the library that the file names", other)
        self.assertNotIn("whatever file it comes from", other)
        self.assertNotIn("TRUSTED FOR THIS", far("twice", late=True))                       # Then another sentence speaks of the loader.
        self.assertIn("GLIBC'S LOADER", far("twice", late=True))

    def test_the_answer_asks_both_kinds_the_same(self):
        """`joint.answer` asks each assumed function for `slot` and `chosen`, whether it stands behind a stub or not."""
        for one in (stubs.Stub("g", 0x500, 0x1000, None, None, own=0x600), stubs.Stub("puts", 0x500, 0x1000, None, None), stubs.Inside("g", 0x600, False)):
            self.assertIs(one.chosen, False)
            self.assertEqual(one.slot, None if isinstance(one, stubs.Inside) else 0x1000)

    def test_the_loader_at_a_first_call(self):
        """A file without -z now. What is said of a library that must have been there, and of a name taken over, doesn't fit a described function of this file."""
        mine, far = stubs.Stub("tick", LEN_STUB, LEN_SLOT, None, None, True, G), stubs.Stub("strlen", LEN_STUB + 16, LEN_SLOT + 8, None, None, True)
        own, both, other = ("\n".join(joint.late_lines(x)) for x in ([mine], [mine, far], [far]))
        here = "  For tick, which stands in this file: only if this file was there when the program started, or the loader takes tick from one that was, and only if it is an ordinary function there."
        for said, name in ((own, None), (both, "strlen"), (other, "strlen")):
            self.assertEqual(here in said.splitlines(), said is not other)
            self.assertEqual("the library with strlen was there when the program started" in said, bool(name))
            self.assertEqual("this result is not about it" in said, bool(name))
            self.assertNotIn("the library with tick", said)
            self.assertIn("This is true only if ", said)
        self.assertIn("takes over the name strlen (LD_PRELOAD)", both)
        self.assertIn("takes over such a name (LD_PRELOAD)", other)

    def test_whose_code_can_be_read(self):
        """The search for system calls, and `library := false`, depend on it."""
        self.assertEqual([stubs.stands_here(x) for x in (stubs.Inside("g", G, False), stubs.Stub("g", LEN_STUB, LEN_SLOT, None, None, False, G), stubs.Stub("g", LEN_STUB, LEN_SLOT, None, None))], [True, True, False])
        mine = {("f", 0): stubs.Stub("strtod", LEN_STUB, LEN_SLOT, None, None, False, G), ("f", 1): stubs.Stub("strtol", LEN_STUB, LEN_SLOT, None, None)}
        self.assertEqual(joint.own_functions(True, mine, b""), ["strtod"])                  # A description from the reviewed list doesn't count for it.

    def test_names_of_the_library(self):
        self.assertTrue({"stdin", "stdout", "stderr", "environ"} <= own_names.LIBRARY)
        self.assertEqual(set(own_names.KINDS) & set(outer.TYPES), set())


LIBRARY = """
long twice(long x); __asm__(".text\\n.p2align 4\\n.global twice\\n.type twice,%function\\ntwice:\\n  add x0, x0, x0\\n  ret\\n.size twice, .-twice\\n");
long away(long x);
long more(long x) { return twice(x) + 1; }
long last(long x) { return twice(x + 1); }
long far_off(long x) { return away(x) + 1; }
"""
PROGRAM = "long more(long x); long away(long x) { return x; }\n%s\nint main(void) { return more(20) != 41; }"


@unittest.skipUnless(platform.machine() == "aarch64" and platform.system() == "Linux" and shutil.which("gcc"), "needs gcc for AArch64")
class Built(unittest.TestCase):
    """Files that the linker has made, and programs that use them."""
    @classmethod
    def setUpClass(cls):
        folder = tempfile.TemporaryDirectory()
        cls.addClassCleanup(folder.cleanup)
        cls.at = pathlib.Path(folder.name)
        def gcc(out, text, *options):
            (cls.at / f"{out}.c").write_text(text)
            subprocess.run(["gcc", "-O2", "-mbranch-protection=none", "-fno-stack-protector", f"{out}.c", "-o", out, *options], cwd=cls.at, check=True, capture_output=True)
        for name, link in (("libmore.so", "-Wl,-z,relro,-z,now"), ("liblazy.so", "-Wl,-z,relro,-z,lazy")):
            gcc(name, LIBRARY, "-fPIC", "-shared", link)
        for name, more in (("libguarded.so", ""), ("libsigned.so", ",-z,pac-plt")):
            gcc(name, LIBRARY, "-fPIC", "-shared", "-mbranch-protection=standard", "-Wl,-z,relro,-z,now,-z,force-bti" + more)
        gcc("right", PROGRAM % "", "-L.", "-lmore", "-rdynamic", "-Wl,-rpath,$ORIGIN")
        gcc("takes", PROGRAM % "long twice(long x) { return 100 * x; }", "-L.", "-lmore", "-rdynamic", "-Wl,-rpath,$ORIGIN")
        cls.data = (cls.at / "libmore.so").read_bytes()
        cls.stubs = {}
        seen = shifted.File(cls.data)
        for at in range(0, 0x2000, 4):
            with contextlib.suppress(ValueError, IndexError, struct.error):
                if seen.section_at(at) == ".plt" and (name := stubs.name(seen, at)):
                    cls.stubs.setdefault(name, at)

    def paths(self, *options, function="more", elf="libmore.so"):
        """What `paths` prints, or the text of its refusal."""
        out = io.StringIO()
        try:
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out), mock.patch("sys.argv", ["paths", "--elf", str(self.at / elf), "--function", function, "--out", str(self.at / "out"), *options]):
                paths.main()
        except SystemExit as why:
            return f"{out.getvalue()}{why}"
        return out.getvalue()

    def span(self, name="twice", first=0, last=0, elf=None):
        at = self.stubs[name]
        if elf:
            seen = shifted.File((self.at / elf).read_bytes())
            at = next(a for a in range(0, 0x2000, 4) if seen.section_at(a) == ".plt" and seen.stub_slot(a) is not None and stubs.name(seen, a) == name)
        return f"{name}_stub at {at + first:#x} to {at + 16 + last:#x}"

    def test_the_stub_is_compared_code(self):
        for function in ("more", "last"):                       # By a call, and by a jump at the end.
            said = self.paths("--callee", self.span(), "--callee", "twice", function=function)
            self.assertIn("ASSUMED, NOT PROVED: when the program runs, twice is the one of this file", said)
            self.assertIn("they are the linker's stub for twice, a function of this file", said)
            self.assertNotIn("Nothing in the file confirms", said)
            self.assertIn("wrote ", said)

    def test_the_stub_alone_is_not_enough(self):
        self.assertIn("Give --callee twice, too", self.paths("--callee", self.span()))

    def test_wrong_ranges(self):
        for first, last in ((0, -4), (0, 4), (4, 0), (4, 4)):
            self.assertNotIn("wrote ", self.paths("--callee", self.span(first=first, last=last), "--callee", "twice"))

    def test_a_function_of_another_file(self):
        self.assertIn("is not for a function of this file", self.paths("--callee", self.span("away"), function="far_off"))
        self.assertNotIn("wrote ", self.paths("--assumed", "twice", function="far_off"))

    def test_a_file_that_is_filled_at_the_first_call(self):
        said = self.paths("--callee", self.span(), "--callee", "twice", elf="liblazy.so")
        self.assertNotIn("wrote ", said)
        self.assertIn("-z now", said)
        self.assertIn("wrote ", self.paths("--assumed", "twice", elf="liblazy.so"))

    def test_a_file_that_is_built_for_bti(self):
        """Its stubs jump through a register to a guarded page. `paths` says so at once, not `check` behind a finished proof. To describe the function works."""
        said = self.paths("--callee", self.span(elf="libguarded.so"), "--callee", "twice", elf="libguarded.so")
        self.assertNotIn("wrote ", said)
        self.assertIn("jumps through a register to twice, and this file asks Linux to guard its code pages (it is built for BTI)", said)
        self.assertIn("with --assumed twice, or build the file without BTI (-mbranch-protection=none)", said)
        self.assertIn("wrote ", self.paths("--assumed", "twice", elf="libguarded.so"))

    def test_a_stub_of_another_form(self):
        for options in (("--callee", self.span(elf="libsigned.so"), "--callee", "twice"), ("--assumed", "twice")):
            said = self.paths(*options, elf="libsigned.so")
            self.assertNotIn("wrote ", said)
            self.assertIn("has a form that this script does not know", said)

    def test_assumed(self):
        for function in ("more", "last"):
            said = self.paths("--assumed", "twice", function=function)
            self.assertIn("ASSUMED of twice, whatever file it comes from", said)
            self.assertNotIn("is the one of this file", said)
            self.assertIn("the code of twice is not compared", said)
            self.assertIn("wrote ", said)

    def test_the_advice_without_an_option(self):
        said = self.paths()
        self.assertNotIn("wrote ", said)
        self.assertIn("give --assumed twice", said)
        self.assertIn(f"--callee '{self.span()}'", said)
        self.assertIn("another library", self.paths(function="far_off"))
        self.assertNotIn("itself", self.paths(function="far_off"))

    def test_an_end_that_is_no_return(self):
        """The statement ends in front of the stub, so nothing is assumed of what stands behind it."""
        said = self.paths("--exit", "twice")
        self.assertIn("wrote ", said)
        self.assertNotIn("ASSUMED", said)

    def compare(self, program, names=("twice",), library="libmore.so", digest=None, kind="function"):
        return own_names.compare(str(self.at / program), str(self.at / library), digest or hashlib.sha256(self.data).hexdigest(), {n: own_names.Own(name, 0, kind) for n, name in enumerate(names)})

    def test_one_program(self):
        self.assertEqual(subprocess.run([self.at / "right"]).returncode, 0)          # The loader itself agrees.
        self.assertEqual(subprocess.run([self.at / "takes"]).returncode, 1)
        said, = self.compare("right")
        self.assertRegex(said, r"looks through these files before this one, and twice was not found in them: \S*/right\. ")
        self.assertIn("NOT in it: LD_PRELOAD", said)
        with self.assertRaisesRegex(ValueError, "^there the loader may take twice from .*takes, not from this file. So the statement may not be about what runs there$"):
            self.compare("takes")
        self.compare("takes", ("last",))                        # Only the names of the statement count.
        with self.assertRaisesRegex(ValueError, "may take twice"):
            self.compare("takes", ("last", "twice"))

    def test_one_program_and_a_described_function(self):
        """Another file is no fault then: what is assumed is assumed of the function in that file."""
        said, = self.compare("takes", kind="described")
        self.assertRegex(said, r" There the loader may take twice from \S*/takes\. What is assumed of twice is then assumed of that one: look whether the description fits it\. ")
        self.assertNotIn("not found in them", said)
        said, = self.compare("right", kind="described")
        self.assertIn(" There the loader takes twice from this file, so what is assumed of twice is assumed of the one that stands here. ", said)
        self.assertNotIn("not found in them", said)
        for program, names, why in (("takes", {1: ("twice", "function"), 2: ("last", "described")}, "may take twice"), ("takes", {1: ("last", "function"), 2: ("twice", "described")}, None)):
            found = {at: own_names.Own(name, 0, kind) for at, (name, kind) in names.items()}
            how = (str(self.at / program), str(self.at / "libmore.so"), hashlib.sha256(self.data).hexdigest(), found)
            if why:
                with self.assertRaisesRegex(ValueError, why):
                    own_names.compare(*how)
            else:
                said, = own_names.compare(*how)
                self.assertRegex(said, "last was not found in them: .* There the loader may take twice from ")

    def test_one_program_and_a_file_whose_names_have_versions(self):
        """Whether the loader passes over such a file depends on versions, which check doesn't compare: then it names each file that it may be. A compared function stays refused."""
        (self.at / "old.c").write_text("long twice(long x) { return 100 * x; }\n")
        (self.at / "old.map").write_text("OLD { global: twice; };\n")
        (self.at / "plain.c").write_text("extern long last(long); int main(void) { return last(0) != 0; }\n")
        for cmd in (["-shared", "-fPIC", "-nostdlib", "old.c", "-o", "libold.so", "-Wl,-soname,libold.so", "-Wl,--version-script=old.map"],
                    ["plain.c", "-o", "perhaps", "-Wl,--no-as-needed,--allow-shlib-undefined", "-L.", "-lold", "-lmore", "-Wl,-rpath,$ORIGIN"]):
            subprocess.run(["gcc", *cmd], cwd=self.at, check=True)
        said, = self.compare("perhaps", kind="described")
        self.assertRegex(said, r" There the loader may take twice from \S*/libold\.so or this file\. Which one can depend on the versions of their names, and check doesn't compare them\. "
                               r"What is assumed of twice is then assumed of the one that it takes: look whether the description fits the function in each of these files\. ")
        with self.assertRaisesRegex(ValueError, r"^there the loader may take twice from \S*/libold\.so, not from this file"):
            self.compare("perhaps")

    def test_a_comparison_that_says_nothing(self):
        for why, how in (("has changed while", dict(digest="0" * 64)), ("nothing to compare", dict(names=()))):
            with self.assertRaisesRegex(ValueError, why):
                self.compare("right", **how)
        for program in ("absent", "right.c", "libmore.so"):
            with self.assertRaisesRegex(ValueError, "isn't certain"):
                self.compare(program)
        with self.assertRaisesRegex(ValueError, "isn't certain"):
            self.compare("right", library="liblazy.so", digest=hashlib.sha256((self.at / "liblazy.so").read_bytes()).hexdigest())

    def test_a_path_writes_no_line(self):
        self.assertEqual(own_names.clean("a\nCHECKED\x1b"), "a\\nCHECKED\\x1b")
