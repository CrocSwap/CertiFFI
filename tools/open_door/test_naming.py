# SPDX-License-Identifier: Apache-2.0
"""A name of your own for a function (`from`, `in`, `at`): the choice, the refusals, and what the commands print. No Lean here."""
import contextlib
import io
import json
from pathlib import Path
import random
import re
import shlex
import struct
import sys
import tempfile
import unittest
from unittest import mock

from . import check, listing, memory, naming, paths, states
from .test_check import bl, deps
from .test_open_door import ADD, PAGE, PC, RET
from tools.open_door.test_check import judges, without_lean  # noqa: E402

SUB = 0xCB010000                                   # sub x0, x0, x1
LOCAL, GLOBAL = 0, 1


def program(rows, codes):
    """A static program: `codes` are the functions' words, one behind the other, and `rows` its table of symbols: ("file", NAME) or
    (NAME, number of the code, binding, type, section, more bytes). A word ("bl", N) calls code N, and ("b", N) jumps to it."""
    start, at = [], 0
    for words in codes:
        start.append(at)
        at += len(words)
    code = b"".join(struct.pack("<I", bl(start[k] + i, start[w[1]]) & (0x7FFFFFFF if w[0] == "b" else 0xFFFFFFFF) if isinstance(w, tuple) else w) for k, words in enumerate(codes) for i, w in enumerate(words))
    names, symbols = b"\0", bytes(24)
    for row in rows:
        if row[0] == "file":
            symbols += struct.pack("<IBBHQQ", len(names) if row[1] else 0, 4, 0, 0xFFF1, 0, 0)
            names += row[1].encode() + b"\0"
            continue
        name, k, bind, kind, section, more = (*row, *(GLOBAL, 2, 1, 0)[len(row) - 2:])
        symbols += struct.pack("<IBBHQQ", len(names), bind << 4 | kind, 0, section, PC + 4 * start[k], 4 * len(codes[k]) + more)
        names += name.encode("utf-8", "surrogateescape") + b"\0"
    sym, strings = PAGE + len(code), PAGE + len(code) + len(symbols)
    head = b"\x7fELF\x02\x01\x01" + bytes(9) + struct.pack("<HHIQQQIHHHHHH", 2, 183, 1, PC, 64, strings + len(names), 0, 64, 56, 1, 64, 4, 3)
    load = struct.pack("<IIQQQQQQ", 1, 5, PAGE, PC, PC, len(code), len(code), PAGE)
    row = lambda *x: struct.pack("<IIQQQQIIQQ", *x)
    table = (row(*[0] * 10) + row(0, 1, 6, PC, PAGE, len(code), 0, 0, 4, 0) + row(0, 2, 0, 0, sym, len(symbols), 3, 1, 8, 24)
             + row(0, 3, 0, 0, strings, len(names), 0, 0, 1, 0))
    return (head + load).ljust(PAGE, b"\0") + code + symbols + names + table


def setUpModule():
    without_lean()


class NamingTests(unittest.TestCase):
    #        0           1         2           3            4            5
    CODES = [(ADD, RET), (SUB, RET), (ADD, RET), (ADD, ADD, RET), (("bl", 0), ("bl", 3), RET), (SUB, SUB, RET)]
    ROWS = [("file", "acosh.c"), ("common", 0, LOCAL), ("file", "asinh.c"), ("common", 1, LOCAL), ("tick.part.0", 3, LOCAL), ("file", ""),
            ("common", 2, LOCAL), ("top", 4), ("quorem.isra.0", 5), ("x.cold", 1), ("pick", 1, GLOBAL, 10), ("number", 1, GLOBAL, 1)]

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.dir = Path(folder.name).resolve()
        self.data = self.build(self.ROWS, self.CODES)

    def build(self, rows, codes):
        self.elf, self.codes = self.dir / "p.elf", codes
        self.elf.write_bytes(program(rows, codes))
        naming.table.cache_clear()
        return self.elf.read_bytes()

    def at(self, k):
        return PC + 4 * sum(map(len, self.codes[:k]))

    def choice(self, text, data=None):
        return naming.choose(data or self.data, naming.parse(text, "--function")).address

    def stops(self, text, data=None):
        with self.assertRaises(SystemExit) as stop:
            self.choice(text, data)
        return stop.exception.code

    @contextlib.contextmanager
    def wrong(self, k):
        """The second reader makes a fault: it finds code `k` for each name with `from`. The commands import linked.py under two names."""
        def moved(original):
            def symbols(data, sections, wanted, *more):
                found = original(data, sections, wanted, *more)
                return {n: (self.at(k), 4 * len(self.codes[k]), at[2]) if isinstance(n, naming.Named) else at for n, at in found.items()}
            return symbols
        with contextlib.ExitStack() as stack:
            for module in {listing.linked, paths.linked}:
                stack.enter_context(mock.patch.object(module, "_symbols", moved(module._symbols)))
            yield

    def command(self, module, *options):
        out, err = io.StringIO(), io.StringIO()
        with mock.patch.object(sys, "argv", ["x", *map(str, options)]), contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            try:
                code = module.main()
            except SystemExit as stop:
                return stop.code, out.getvalue()
        return (err.getvalue() if code == 2 else code or 0), out.getvalue()

    # The spelling
    def test_what_is_read(self):
        for text, seen in (('a from "b.c$1"', ("a", "b.c$1", None, None)), ('a_1  from  "b" in "x y.c"', ("a_1", "b", "x y.c", None)), ('a from "b" at 0x38F8', ("a", "b", None, 0x38F8))):
            name = naming.parse(text, "--function")
            self.assertEqual((str(name), name.symbol, name.file, name.at), seen)
            self.assertEqual(naming.spelled(naming.parse(naming.spelled(name), "--function")), naming.spelled(name))
        self.assertNotIsInstance(naming.parse("plain_1", "--function"), naming.Named)

    def test_what_is_not_read(self):
        for text in ('common_1 of "common"', 'a from "b" in "c" at 0x10', 'a from "b" at 10', 'a from b', 'a from ""', '1a from "b"', '_ from "b"', 'a from "b" ', "a b", "", 'a from "b\n"', 'a.b from "c"'):
            with self.subTest(text), self.assertRaises(SystemExit) as stop:
                naming.parse(text, "--callee")
            self.assertRegex(stop.exception.code, r"\AERROR: --callee .* can't be read\. Write NAME, or 'NAME from \"SYMBOL\"', and behind it in \"FILE\" or at 0x\.\.\. if needed\.\Z")
        with self.assertRaises(SystemExit) as stop:
            naming.parse('common_1 of "common"', "--function")
        self.assertEqual(stop.exception.code, "ERROR: --function 'common_1 of \"common\"' can't be read. Write NAME, or 'NAME from \"SYMBOL\"', and behind it in \"FILE\" or at 0x... if needed.")

    def test_a_name_that_lean_cannot_use(self):
        self.assertEqual(self.stops("quorem.isra.0"), "ERROR: Lean can't use the name quorem.isra.0. Choose a name of your own: --function 'quorem_isra from \"quorem.isra.0\"'")

    def test_a_printed_option_can_be_copied(self):
        for symbol in ("a.part.0", "a$b.isra.0", "it's", "$(id)", "`id`", "a\\b", "!x"):
            with self.subTest(symbol), self.assertRaises(SystemExit) as stop:
                naming.parse(symbol, "--function")
            flag, text = shlex.split(stop.exception.code.split("own: ")[1])
            self.assertEqual((flag, naming.parse(text, flag).symbol), ("--function", symbol))

    # The choice
    def test_right_choices(self):
        for text, k in (('a from "common" in "acosh.c"', 0), ('a from "common" in "asinh.c"', 1), (f'a from "common" at {self.at(2):#x}', 2), ('a from "quorem.isra.0"', 5), ('a from "top"', 4)):
            with self.subTest(text):
                self.assertEqual(self.choice(text), self.at(k))
                self.assertEqual(check.function(self.data, naming.parse(text, "--function"))[0], self.at(k))

    def test_refused_choices(self):
        a, b, c = map(self.at, range(3))
        self.assertEqual(self.stops('q from "common"'), f'ERROR: The program has 3 functions "common": {a:#x} (8 bytes, acosh.c), {b:#x} (8 bytes, asinh.c), {c:#x} (8 bytes, no source file listed). '
                         "Choose one: --function 'q from \"common\" in \"acosh.c\"', or at 0x... for one without a source file.")
        self.assertEqual(self.stops('a from "quorem.isra.1"'), 'ERROR: The program has no function "quorem.isra.1".')
        self.assertEqual(self.stops('a from "common" in "tanh.c"'), 'ERROR: The program lists no function "common" under tanh.c.')
        self.assertEqual(self.stops('a from "top" in "asinh.c"'), 'ERROR: The program lists no function "top" under asinh.c.')         # global, behind that file
        self.assertEqual(self.stops(f'a from "common" at {self.at(3):#x}'), f'ERROR: The function "common" does not begin at {self.at(3):#x}.')
        self.assertEqual(self.stops(f'a from "nothing" at {a:#x}'), 'ERROR: The program has no function "nothing".')
        self.assertEqual(self.stops('a from "number"'), 'ERROR: The program has no function "number".')                                 # data
        self.assertEqual(self.stops('a from "pick"'), "ERROR: pick is chosen when the program starts (IFUNC, as in glibc). So this file does not say which code runs, and neither a "
                         "certify line nor a proof by hand can name it")
        for text in ('a from "x.cold"', "x.cold"):
            self.assertEqual(self.stops(text), 'ERROR: "x.cold" looks like a part of x that the compiler moved away, and not like a function. It cannot be proved by itself.')
        self.assertIn("looks like a part of f.isra.0 that", self.stops('a from "f.isra.0.cold.1"'))

    def test_a_file_without_entries_for_source_files(self):
        data = self.build([("common", 0, LOCAL), ("common", 1, LOCAL)], self.CODES)
        self.assertEqual(self.stops('a from "common" in "acosh.c"', data), 'ERROR: The program lists no function "common" under acosh.c.')
        said = self.stops('a from "common"', data)
        self.assertTrue(said.endswith(f"Choose one: --function 'a from \"common\" at {self.at(0):#x}'. The command is then valid for this build only."), said)

    def test_one_file_name_in_two_folders(self):
        data = self.build([("file", "util.c"), ("common", 0, LOCAL), ("file", "util.c"), ("common", 1, LOCAL)], self.CODES)
        a, b = self.at(0), self.at(1)
        self.assertEqual(self.stops('a from "common" in "util.c"', data), f'ERROR: The program has 2 functions "common" under util.c: {a:#x} (8 bytes), {b:#x} (8 bytes). '
                         "Write at 0x... instead. The command is then valid for this build only.")
        self.assertEqual(self.choice(f'a from "common" at {b:#x}', data), b)
        self.assertIn(f"at {a:#x}'. The command is then valid", self.stops('a from "common"', data))

    def test_one_function_that_stands_there_twice(self):
        data = self.build([("file", "a.c"), ("same", 0, LOCAL), ("file", "b.c"), ("same", 0, LOCAL)], self.CODES)
        for text in ('a from "same"', 'a from "same" in "a.c"', 'a from "same" in "b.c"'):
            self.assertEqual(self.choice(text, data), self.at(0))

    def test_a_long_list_ends(self):
        codes = [(ADD, RET)] * 13
        said = self.stops('a from "f"', self.build([("f", k, LOCAL) for k in range(13)], codes))
        self.assertEqual(said.count("no source file listed"), 10)
        self.assertIn(") and 3 more. Choose one", said)

    def test_a_name_in_the_file_makes_no_line_of_its_own(self):
        said = self.stops('a from "f"', self.build([("file", "x\nCHECKED"), ("f", 0, LOCAL), ("f", 1, GLOBAL)], self.CODES))
        self.assertNotIn("\n", said)

    def test_no_program(self):
        for data in (b"", b"\x7fELF", b"no program at all" * 9, self.data[:200]):
            with self.subTest(data[:8]):
                self.assertEqual(self.stops('a from "f"', data or b" "), naming.NOT_ELF)

    def test_a_chooser_beside_a_function(self):
        data = self.build([("file", "a.c"), ("f", 0, LOCAL), ("file", ""), ("f", 1, GLOBAL, 10)], self.CODES)
        for text in ('a from "f"', f'a from "f" at {self.at(1):#x}'):
            self.assertIn("f is chosen when the program starts", self.stops(text, data))
        for text in ('a from "f" in "a.c"', f'a from "f" at {self.at(0):#x}'):
            self.assertEqual(self.choice(text, data), self.at(0))

    def test_both_readers_say_the_same(self):
        """Tables of symbols by chance, with everything that is refused, and all questions about them: the same function, or both refuse."""
        chance, right, refused = random.Random(1), 0, 0
        for _ in range(300):
            rows = [("file", chance.choice(("a.c", "b.c", ""))) if chance.random() < .3 else
                    (chance.choice(("f", "f.isra.0", "g.part.0", "\\xff", "\udcff")), chance.randrange(6), chance.choice((LOCAL, LOCAL, GLOBAL, 2)), chance.choice((2,) * 9 + (1, 10)),
                     chance.choice((1,) * 12 + (0, 0xFFF1)), chance.choice((0,) * 9 + (4,))) for _ in range(chance.randrange(1, 12))]
            data = self.build(rows, self.CODES)
            sections, _ = listing.linked._tables(data)
            for symbol in ("f", "f.isra.0", "g.part.0", "\\xff", "h"):
                for file, at in ((None, None), ("a.c", None), ("b.c", None), ("c.c", None), *((None, self.at(k)) for k in range(6)), (None, self.at(0) + 4)):
                    name = naming.Named("own", symbol, file, at)
                    try:
                        mine = naming.choose(data, name)
                    except SystemExit:
                        mine = None
                    try:
                        pc, size, section = listing.linked._symbols(data, sections, {name})[name]
                        other = pc, size, sections.index(section)
                    except ValueError:
                        other = None
                    self.assertEqual(mine and (mine.address, mine.size, mine.section), other, (rows, naming.spelled(name)))
                    right, refused = right + (mine is not None), refused + (mine is None)
        self.assertGreater(min(right, refused), 500)

    # Several names
    def take(self, *names):
        with self.assertRaises(SystemExit) as stop:
            naming.take(self.data, *names)
        return stop.exception.code

    def test_one_function_is_named_once(self):
        a = self.at(3)
        said = f"ERROR: t and u are the same function at {a:#x}. Name it once."
        self.assertEqual(self.take("top", ['t from "tick.part.0"', f'u from "tick.part.0" at {a:#x}']), said)
        self.assertEqual(self.take('t from "tick.part.0"', [], ['u from "tick.part.0"']), said)
        self.data = self.build([("top", 4), ("one", 0), ("other", 0)], self.CODES)
        self.assertEqual(self.take("top", ["one", 'o from "other"']), f"ERROR: one and o are the same function at {self.at(0):#x}. Name it once.")
        self.assertIn("same function", self.take("top", ["one", "other"]))

    def test_one_own_name_for_two_functions(self):
        self.assertIn("once, and not the function itself", self.take("top", ['t from "tick.part.0"', 't from "common" in "acosh.c"']))
        self.assertIn("once, and not the function itself", self.take("t", ['t from "tick.part.0"']))

    def test_a_plain_name_of_several_functions(self):
        self.assertIn("Choose one: --callee 'common_1 from \"common\" in \"acosh.c\"', or at 0x...", self.take("top", ["common"]))
        self.assertIn("Choose one: --assumed 'common_1 from", self.take("top", [], ["common"]))
        self.assertIn("Choose one: --callee 'common_2 from", self.take("common_1", ["common"]))
        self.assertIn("Choose one: --function 'common_1 from", self.command(listing, "--elf", self.elf, "--function", "common", "--out", self.dir)[0])

    def test_a_file_loaded_at_any_address(self):
        self.data = self.data[:16] + b"\x03\0" + self.data[18:]
        self.assertIn('no function "x.isra.0"', self.take('a from "x.isra.0"'))
        self.assertEqual(naming.take(self.data, 'a from "top"')[3], {self.at(4): "a"})
        self.assertIn('quorem_isra from "quorem.isra.0"', self.take("quorem.isra.0"))
        self.assertEqual(naming.take(self.data, "top")[0], "top")

    # What is printed
    def test_the_lines(self):
        lines = lambda text: naming.lines(self.data, [naming.parse(text, "--function")])
        self.assertIn("No source file is listed.", lines("top")[0])
        self.assertEqual(lines('c from "common" in "asinh.c"'), [f'c is the function "common" at {self.at(1):#x}, 8 bytes. The symbol table lists it under asinh.c.'])
        self.assertEqual(lines('q from "quorem.isra.0"'), [f'q is the function "quorem.isra.0" at {self.at(5):#x}, 12 bytes. No source file is listed.', 'The name "quorem.isra.0" looks like a copy that the compiler made '
                         "from `quorem`. The arguments of such a copy can differ from those in the source: read them from the instructions. A theorem about it says nothing about `quorem` itself, "
                         "nor about other copies."])
        self.assertEqual(lines('t from "tick.part.0"')[1], 'The name "tick.part.0" looks like a piece of `tick` that the compiler made a function of its own. Its arguments need not be those of '
                         "`tick`: read them from the instructions. A theorem about it says nothing about `tick` itself.")
        for symbol, form in (("f.constprop.3", naming.COPY), ("f.isra.0.constprop.1", naming.COPY), ("f.part.0.isra.0", naming.COPY), ("f.isra.0.part.1", naming.PART)):
            self.assertTrue(form.fullmatch(symbol), symbol)
        for symbol in ("f.lto_priv.0", "f.localalias", "isra", "f_isra_0"):
            self.assertFalse(naming.COPY.fullmatch(symbol) or naming.PART.fullmatch(symbol), symbol)

    # The commands, with both readers
    TOP = ["--callee", 'c from "common" in "acosh.c"', "--callee", 't from "tick.part.0"']

    def test_listing_and_paths(self):
        code, said = self.command(listing, "--elf", self.elf, "--function", 'q from "quorem.isra.0"', "--out", self.dir)
        self.assertEqual(code, 0)
        self.assertIn("looks like a copy", said)
        self.assertIn(f"{self.at(5):#x}", (self.dir / "OpenDoor/q.lean").read_text())
        code, said = self.command(paths, "--elf", self.elf, "--function", "top", *self.TOP, "--out", self.dir)
        self.assertEqual(code, 0)
        self.assertIn("call at 0: bl c.", said)
        self.assertIn("looks like a piece", said)
        again = shlex.split(said.split("Then run: ")[1])
        self.assertEqual([x for x in again if " from " in x], self.TOP[1::2])
        code, said = self.command(paths, "--elf", self.elf, "--function", 'q from "quorem.isra.0"', "--out", self.dir)
        self.assertIn("--function 'q from \"quorem.isra.0\"' --dir", said)

    def test_a_called_function_that_needs_such_a_name(self):
        code, _ = self.command(paths, "--elf", self.elf, "--function", "top", *self.TOP[:2], "--out", self.dir)
        self.assertEqual(code, "ERROR: top reaches tick.part.0: add --callee 'tick_part_0 from \"tick.part.0\"', or --never tick.part.0 to leave out the ways to it")
        code, _ = self.command(paths, "--elf", self.elf, "--function", "top", *self.TOP[2:], "--out", self.dir)
        self.assertIn(f"add --callee 'common_1 from \"common\" in \"acosh.c\"', or --never {self.at(0):#x} to", code)

    def test_an_own_name_that_another_function_has(self):
        """top calls `one` and `two`. The author calls `two` "one": the call of the real `one` must not count as that."""
        codes = [(ADD, RET), (SUB, RET), (("bl", 0), ("bl", 1), RET)]
        self.data = self.build([("one", 0), ("two", 1), ("top", 2)], codes)
        code, _ = self.command(paths, "--elf", self.elf, "--function", "top", "--callee", 'one from "two"', "--out", self.dir)
        self.assertIn("ERROR: top reaches one: add --callee 'one_1 from \"one\"'", code)
        code, said = self.command(paths, "--elf", self.elf, "--function", "top", "--callee", 'one from "two"', "--callee", 'z from "one"', "--out", self.dir)
        self.assertEqual(code, 0)
        self.assertIn("call at 0: bl z.", said)
        self.assertIn("call at 1: bl one.", said)
        # The function itself has the name of the one that it calls.
        code, _ = self.command(paths, "--elf", self.elf, "--function", 'one from "top"', "--callee", "two", "--out", self.dir)
        self.assertIn("ERROR: one reaches one: add --callee 'one_1 from \"one\"'", code)

    def checked(self, *options):
        answer = {"claim": "", "statement": "S", "example": "E", "definitions": [], "axioms": [], "replayed": 1, "assumed": [], "example_name": "X"}
        for name in ("top", "c", "t"):
            (self.dir / "OpenDoor" / name).mkdir(parents=True, exist_ok=True)
            for part in check.PARTS:
                (self.dir / "OpenDoor" / name / f"{part}.lean").write_text("-- nothing\n")
        with mock.patch.object(check, "run", side_effect=lambda *a: (0, json.dumps(answer) if judges(a[0]) else deps())) as run:
            return *self.command(check, "--elf", self.elf, "--dir", self.dir, "--lean", "lean", *options), run

    def listings(self):
        for text in ("top", *self.TOP[1::2]):
            self.command(listing, "--elf", self.elf, "--function", text, "--out", self.dir)

    def test_check(self):
        self.listings()
        code, said, run = self.checked("--function", "top", *self.TOP)
        self.assertEqual(code, check.OWN_STATEMENT, said)
        given = run.call_args.args
        self.assertIn(f"c:{self.at(0)}:{ADD},{RET}:1,1:proved", given)
        self.assertIn(f"t:{self.at(3)}:{ADD},{ADD},{RET}:1,1,1:proved", given)
        self.assertEqual(said.count('c is the function "common"'), 2)         # at the start and at the end
        self.assertLess(said.index("looks like a piece"), said.index("THE STATEMENT"))
        self.assertGreater(said.rindex("looks like a piece"), said.index("CHECKED"))

    def test_check_with_an_assumed_function(self):
        self.listings()
        code, _, _ = self.checked("--function", "top", "--callee", self.TOP[1], "--assumed", self.TOP[3])
        self.assertEqual(code, check.OWN_STATEMENT)
        codes = [(ADD, RET), (("bl", 0), RET), (("bl", 1), RET)]                  # top -> mid -> low.part.0
        self.data = self.build([("low.part.0", 0), ("mid", 1), ("top", 2)], codes)
        code, _, _ = self.checked("--function", "top", "--assumed", "mid")
        self.assertIn("ERROR: mid reaches low.part.0: add --callee 'low_part_0 from \"low.part.0\"'", code)

    def test_constants_with_a_called_function(self):
        """top calls x.isra.0, which the author calls g, and the file has another g. The constants are compared with the chosen code and its description."""
        self.data = self.build([("g", 0), ("x.isra.0", 1), ("top", 2), ("price", 3, GLOBAL, 1)], [(ADD, RET), (SUB, RET), (("bl", 1), RET), (1, 2)])
        chosen = 'g from "x.isra.0"'
        for text in ("top", chosen):
            self.command(listing, "--elf", self.elf, "--function", text, "--out", self.dir)
        code, said = self.command(paths, "--elf", self.elf, "--function", "top", "--callee", chosen, "--constant", "price", "--out", self.dir)
        self.assertEqual(code, 0)
        self.assertIn(f"--callee {shlex.quote(chosen)} --constant price", said)
        (self.dir / "OpenDoor/g").mkdir(exist_ok=True)
        for part in check.PARTS:
            (self.dir / f"OpenDoor/g/{part}.lean").write_text("-- nothing\n")
        code, said, run = self.checked("--function", "top", "--callee", chosen, "--constant", "price")
        self.assertEqual(code, check.OWN_STATEMENT, said)
        self.assertIn(f"g:{self.at(1)}:{SUB},{RET}:1,1:proved", run.call_args.args)
        self.assertIn(f"constant:{self.at(3)}:1,0,0,0,2,0,0,0", run.call_args.args)
        code, _, run = self.checked("--function", "top", "--callee", chosen, "--constant", f"p={self.at(1):#x}:4")
        self.assertIn("p shares bytes with the code of g", str(code))
        self.assertFalse(run.called)
        code, _, _ = self.checked("--function", "top", "--callee", chosen, "--constant", f"p={self.at(0):#x}:4")       # the g that nobody chose
        self.assertEqual(code, check.OWN_STATEMENT)
        code, _, _ = self.checked("--function", "top", "--callee", "g", "--constant", "price")
        self.assertIn("ERROR: top reaches x.isra.0: add --callee 'x_isra_0 from", str(code))
        # The description of the called function stands in the folder of its own name.
        source = "memory (x : U32 @ x0) returns U32 @ x0 constants price : U16 length 4"
        for at, right in ((self.at(3), True), (self.at(2), False)):
            writer = memory.Writer("g", memory.read(source), source, memory.RULES)
            writer.bytes = {"price": (at, (1, 0, 0, 0, 2, 0, 0, 0))}
            (self.dir / "OpenDoor/g/Memory.lean").write_text(writer.text(), encoding="utf-8")
            with mock.patch.object(check, "compile_all", return_value={}):        # Lean is played, so there is no compiled file to move.
                code, _, _ = self.checked("--function", "top", "--callee", chosen, "--constant", "price")
            self.assertTrue(code == check.OWN_STATEMENT if right else str(code).startswith("NOT CHECKED: OpenDoor/g/Memory.lean: the callee reads price"), code)

    def test_a_jump_at_the_end(self):
        """top ends with a jump into t. Its own name may be that of another function, and a jump needs the whole option, too."""
        self.data = self.build([("tick.part.0", 0), ("t", 1), ("top", 2)], [(ADD, RET), (SUB, RET), (ADD, ("b", 0))])
        code, said = self.command(paths, "--elf", self.elf, "--function", "top", "--callee", 't from "tick.part.0"', "--out", self.dir)
        self.assertEqual(code, 0)
        order, sites, _ = paths.reached(self.elf, "top", (t := naming.parse('t from "tick.part.0"', "--callee"),), book={self.at(0): t})
        self.assertEqual((order, sites), (["t"], {1: "t"}))
        self.assertIsInstance(order[0], naming.Named)
        for callee in ("t", 'u from "t"'):
            code, _ = self.command(paths, "--elf", self.elf, "--function", "top", "--callee", callee, "--out", self.dir)
            self.assertIn("ERROR: top reaches tick.part.0: add --callee 'tick_part_0 from \"tick.part.0\"', or --never tick.part.0 to", code)
        for text in ("top", 't from "tick.part.0"'):
            self.command(listing, "--elf", self.elf, "--function", text, "--out", self.dir)
        code, _, run = self.checked("--function", "top", "--callee", 't from "tick.part.0"')
        self.assertEqual(code, check.OWN_STATEMENT)
        self.assertIn(f"t:{self.at(0)}:{ADD},{RET}:1,1:proved", run.call_args.args)
        code, _, _ = self.checked("--function", "top", "--assumed", 't from "tick.part.0"')
        self.assertIn("a jump into t at the end (a tail call). Together with --assumed that isn't supported", code)

    def test_a_function_assumed_by_a_description(self):
        """The description says `assumes parse`, and the file has a function parse, too: the chosen one must not turn into that."""
        self.data = self.build([("parse.isra.0", 0), ("parse", 1), ("top", 2)], [(ADD, RET), (SUB, RET), (("bl", 1), RET)])
        with mock.patch.object(check, "assumed_by_description", return_value=["parse"]):
            code, _, run = self.checked("--function", "top", "--assumed", 'parse from "parse.isra.0"')
            self.assertEqual(code, "ERROR: top assumes parse by a description. That doesn't go together with a name with `from` for parse yet")
            self.assertFalse(run.called)

    def test_names_are_compared_by_the_address(self):
        """What `check` says about other code, if the own name of the function is the name of one that it calls."""
        me = naming.parse('one from "top"', "--function")
        gone = lambda name, at: {(me, 0): (name, at)}
        said = lambda *call: check.call_lines(me, gone(*call), {0x40: me})[0]
        self.assertEqual(said("one", 0x10), "The function calls one at instruction 0. Its code was not compared.")
        self.assertEqual(said("top", 0x40), "The function calls itself at instruction 0.")
        self.assertEqual(check.call_lines("top", {("top", 0): ("top", 0x40)})[0], "The function calls itself at instruction 0.")
        other = naming.parse('two from "x.isra.0"', "--callee")
        ends = lambda names, at: " ".join(check.end_lines(lambda fn: dict(runs_on=dict(index=1, address=at, names=names, call=False)) if fn is me else None, me, [other], {0x40: me, 0x80: other}))
        self.assertIn("That code was not compared.", ends(["two"], 0x10))
        self.assertNotIn("not compared", ends(["x.isra.0"], 0x80))
        seen = []
        def report(fn):
            seen.append(fn)
            return dict(instructions=[], calls=[dict(names=["one"], address=0x10, index=3)] if fn == "mid" else [])
        with mock.patch.object(check, "no_way_back", side_effect=lambda report, fn: "why" if fn == "one" else None):
            self.assertEqual([x[0] for x in check.deeper(report, me, gone("mid", 0x20), ())[0]], ["one"])

    def test_two_functions_with_one_text_are_read_separately(self):
        self.data = self.build([("one", 0), ("top", 1)], [(ADD, RET), (SUB, SUB, RET)])
        report = check.reports(self.elf)
        self.assertEqual([len(report(n)["instructions"]) for n in ("one", naming.parse('one from "top"', "--function"), "one")], [2, 3, 2])

    def test_the_two_readers_choose_differently(self):
        """The other function has the same code, so only the address shows it."""
        end = " chose different functions for c from \"common\" in \"acosh.c\". That is a fault of the tool, not of your command. Nothing was "
        self.listings()
        with self.wrong(2):
            for module in (listing, paths):
                code, _ = self.command(module, "--elf", self.elf, "--function", self.TOP[1], "--out", self.dir)
                self.assertEqual(code.strip(), "ERROR: Two parts of this tool" + end + "written.")
            code, _, _ = self.checked("--function", "top", *self.TOP)
            self.assertIn(end + "written.", code)
            err = io.StringIO()
            with mock.patch.object(sys, "argv", ["x", "--elf", str(self.elf), "--dir", str(self.dir), "--lean", "lean", "--function", "top", *self.TOP]), \
                    contextlib.redirect_stderr(err), contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(check.command(), 1)
            self.assertIn(end + "checked.", err.getvalue())

    def test_without_the_second_reader_nothing_is_accepted(self):
        """linked.py as it may be without a choice of its own: a name with `from` must stop, also if the file has a function of the own name."""
        def plain(original):
            return lambda data, sections, wanted, *more: original(data, sections, {str(n) for n in wanted}, *more)
        with contextlib.ExitStack() as stack:
            for module in {listing.linked, paths.linked}:
                stack.enter_context(mock.patch.object(module, "_symbols", plain(module._symbols)))
            for text in ('q from "quorem.isra.0"', 'top from "quorem.isra.0"'):
                for module in (listing, paths):
                    code, _ = self.command(module, "--elf", self.elf, "--function", text, "--out", self.dir)
                    self.assertIn("Two parts of this tool chose different functions", code)
            self.assertFalse((self.dir / "OpenDoor").exists())

    def test_states_and_memory(self):
        code, _ = self.command(states, "--function", 'q from "quorem.isra.0"', "--out", self.dir)
        self.assertEqual(code, "ERROR: states takes only your own name for the function, here: --function q")
        source = self.dir / "a.mem"
        source.write_text("nothing")
        for options in (["--function", "a.b"], ["--function", 'q from "none"', "--elf", self.elf]):
            code, _ = self.command(memory, *options, "--memory", source, "--out", self.dir)
            self.assertRegex(str(code), "Lean can't use the name a.b|has no function \"none\"")

    def test_memory_with_a_called_function(self):
        """A missing or ambiguous symbol still needs a choice for --example too."""
        source = self.dir / "a.mem"
        for words, said in (("calls common_b", "no function of this name"),
                            ("calls common", '3 functions "common"'),
                            ("assumes common_b", "no function of this name")):
            source.write_text(f"struct Count size 4 align 4 [n : U32 @ 0]\nmemory (c : rwStruct Count @ x0) returns void stack 32 {words}\n")
            for more in ([], ["--example"]):
                for name in ("top", 't from "top"'):
                    code, _ = self.command(memory, "--elf", self.elf, "--function", name, "--memory", source, "--out", self.dir, *more)
                    self.assertIn(said, str(code))
        source.write_text("struct Count size 4 align 4 [n : U32 @ 0]\nmemory (c : rwStruct Count @ x0) returns void stack 32 calls top\n")
        code, _ = self.command(memory, "--elf", self.elf, "--function", 'top from "tick.part.0"', "--memory", source, "--out", self.dir)
        self.assertEqual(str(code), "ERROR: calls top: that is your own name for the function itself. Choose another one for it")
        self.assertFalse((self.dir / "OpenDoor").exists())



class ByAddress(unittest.TestCase):
    """`--assumed 'NAME at 0xADDRESS'`: a person says that a function without a name begins there. The program is built here, so gcc is needed."""
    SOURCE = """
    __attribute__((noinline, noclone)) static int helper(int x) { __asm__ volatile("" : "+r"(x)); return x + 1; }
    __attribute__((noinline, noclone)) static int other(int x) { __asm__ volatile("" : "+r"(x)); return x + 2; }
    int twice(int i) { return helper(i) + other(i); }
    """

    @classmethod
    def setUpClass(cls):
        import pathlib, shutil, subprocess, tempfile
        gcc = next((g for g in ("aarch64-linux-gnu-gcc", "gcc") if shutil.which(g) and "aarch64" in subprocess.run([g, "-dumpmachine"], capture_output=True, text=True).stdout), None)
        if gcc is None:
            raise unittest.SkipTest("no gcc for AArch64")
        cls.dir = pathlib.Path(cls.enterClassContext(tempfile.TemporaryDirectory()))
        (cls.dir / "p.c").write_text(cls.SOURCE)
        subprocess.run([gcc, "-O2", "-mgeneral-regs-only", "-shared", "-fPIC", "-Wl,-z,now", "-o", cls.dir / "full.so", cls.dir / "p.c"], check=True)
        subprocess.run([gcc, "-O2", "-mgeneral-regs-only", "-shared", "-fPIC", "-Wl,-z,now", "-s", "-o", cls.dir / "bare.so", cls.dir / "p.c"], check=True)
        cls.full, cls.bare = (cls.dir / "full.so").read_bytes(), (cls.dir / "bare.so").read_bytes()
        cls.at = {n: naming.table(cls.full)[0][n][0].address for n in ("helper", "other", "twice")}

    def refused(self, why, *texts, data=None):
        with self.assertRaisesRegex(SystemExit, why):
            naming.descriptions(data or self.bare, texts)

    def test_an_address_without_a_name(self):
        one, two = naming.descriptions(self.bare, [f"mine at {self.at['helper']:#x}", "strlen"])
        self.assertEqual((one, one.at, two), ("mine", self.at["helper"], "strlen"))
        self.assertIn("A person chose the name mine", one.notice())
        self.assertNotIsInstance(two, naming.Entry)

    def test_a_chosen_name_never_earns_what_a_library_name_does(self):
        """The judge knows a reviewed description by the name of the function alone."""
        from tools.open_door import joint
        for name in (*joint.LISTED, "strlen", "malloc", "free"):
            with self.subTest(name=name):
                self.refused(name, f"{name} at {self.at['helper']:#x}")
                self.refused(name, f'{name} from "helper"', data=self.full)

    def test_a_chosen_name_that_the_file_gives_to_something_else(self):
        self.refused("something else named other", 'other from "helper"', data=self.full)
        same, = naming.descriptions(self.full, ['helper from "helper"'])
        self.assertEqual((same, same.target), ("helper", self.at["helper"]))

    def test_wrong_addresses(self):
        at = self.at["helper"]
        self.refused("belongs to helper", f"mine at {at:#x}", data=self.full)
        self.refused("belongs to twice", f"mine at {self.at['twice'] + 4:#x}")
        self.refused("not a multiple of 4", f"mine at {at + 2:#x}")
        self.refused("does not lie in one code section", "mine at 0x10020000")
        self.refused("only once", f"mine at {at:#x}", f"yours at {at:#x}")
        self.refused("without an end address", f"mine at {at:#x} to {at + 8:#x}")


class TheSameNameTwice(unittest.TestCase):
    """Two C files, each with a static function `twin`: the message names the one that the code calls. `second` ends with a plain jump to it."""
    ONE = "static __attribute__((noinline, noclone)) long twin(long x) { return x * 3 + 1; }\nlong first(long x) { return twin(x) + 1; }\n"
    TWO = "static __attribute__((noinline, noclone)) long twin(long x) { return x * 5 + 2; }\nlong second(long x) { return twin(x); }\nlong none(long x) { return x + 1; }\n"

    @classmethod
    def setUpClass(cls):
        import pathlib, shutil, subprocess
        gcc = next((g for g in ("aarch64-linux-gnu-gcc", "gcc") if shutil.which(g) and "aarch64" in subprocess.run([g, "-dumpmachine"], capture_output=True, text=True).stdout), None)
        if gcc is None:
            raise unittest.SkipTest("no gcc for AArch64")
        folder = pathlib.Path(cls.enterClassContext(tempfile.TemporaryDirectory()))
        (folder / "a.c").write_text(cls.ONE)
        (folder / "b.c").write_text(cls.TWO)
        subprocess.run([gcc, "-O2", "-mgeneral-regs-only", "-shared", "-fPIC", "-Wl,-z,now", "-o", folder / "p.so", folder / "a.c", folder / "b.c"], check=True)
        cls.data = (folder / "p.so").read_bytes()
        cls.twins = [f.address for f in naming.table(cls.data)[0]["twin"]]

    def said(self, *code):
        with self.assertRaises(SystemExit) as stop:
            naming.descriptions(self.data, ['t from "twin"'], code)
        return str(stop.exception)

    def test_the_called_one_is_named(self):
        called = {}
        for name in ("first", "second"):
            at, = naming.goes_to(self.data, [name]) & {*self.twins}
            called[name] = at
            said = self.said(name)
            self.assertIn(f"has 2 functions \"twin\" at {self.twins[0]:#x}, {self.twins[1]:#x}. Your code calls the one at {at:#x}: give --assumed ", said)
            self.assertIn(f'from "twin" at {at:#x}', said)
            start = naming.table(self.data)[0][name][0].address
            self.assertEqual(self.said(f'mine from "{name}" at {start:#x}'), said)
            took, = naming.descriptions(self.data, [f't from "twin" at {at:#x}'], [name])
            self.assertEqual(took.target, at)
        self.assertEqual({*called.values()}, {*self.twins})

    def test_both_or_none(self):
        self.assertIn("Your code calls 2 of them. Give each a name of its own and its address", self.said("first", "second"))
        for code in ((), ("none",), ("nobody",), ("twin",), ('x from "nobody"',), ("x at 0x10 to 0x20",)):
            with self.subTest(code=code):
                self.assertIn(f"Choose one by address, for example --assumed 't from \"twin\" at {self.twins[0]:#x}'", self.said(*code))


if __name__ == "__main__":
    unittest.main()
