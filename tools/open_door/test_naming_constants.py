# SPDX-License-Identifier: Apache-2.0
"""Names of one's own (`from`) together with constants of the program file: both must reach each reader. No Lean here."""
import contextlib
import io
from pathlib import Path
import shlex
import sys
import tempfile
import unittest
from unittest import mock

from . import check, constants, memory, naming, paths, test_memory_ways
from .test_open_door import ADD, RET

CALLER, CALLEE = 'f_own from "f.isra.0"', 'h_own from "h.isra.0"'
TABLE = "constants price : U16 length 4"


class NamedConstantTests(unittest.TestCase):
    """`f.isra.0` calls `h.isra.0`, which reads the table `price`. The file has a function `other`, too, which nobody calls."""

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.dir = Path(folder.name).resolve()
        self.elf = self.dir / "p.elf"
        functions = {"h.isra.0": test_memory_ways.ConstantCallTests.H_ONE, "f.isra.0": test_memory_ways.ConstantCallTests.call_stub("h.isra.0"), "f": test_memory_ways.ConstantCallTests.call_stub("h.isra.0"), "other": (ADD, RET)}
        data, self.tables, self.starts = test_memory_ways.ConstantCallTests.build_elf(functions, [("price", test_memory_ways.ConstantCallTests.PRICE)])
        self.elf.write_bytes(data)
        naming.table.cache_clear()
        self.data = data

    def command(self, module, *options):
        out, err = io.StringIO(), io.StringIO()
        with mock.patch.object(sys, "argv", ["x", *map(str, options)]), contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            try:
                code = module.main()
            except SystemExit as stop:
                return str(stop.code), out.getvalue()
        return code or 0, out.getvalue()

    # 1. `reached` and `write`: `asked` (the constants) and `book` (the names) are two things.
    def test_reached_gets_the_names_and_the_constants(self):
        name, callees, _, book = naming.take(self.data, CALLER, [CALLEE])
        seen, real = [], paths.listing.describe
        def describe(path, fn, loose=(), asked=(), **more):
            seen.append((str(fn), tuple(asked)))
            return real(path, fn, loose, asked, **more)
        with mock.patch.object(paths.listing, "describe", describe):
            order, sites, left = paths.reached(self.elf, name, callees, asked=["price"], book=book)
        self.assertEqual((order, sites, left), (["h_own"], {2: "h_own"}, {}))
        self.assertIsInstance(order[0], naming.Named)                       # Later readers choose by it.
        self.assertEqual(seen, [("f_own", ("price",)), ("h_own", ("price",))])

    def test_paths_hands_both_on(self):
        code, said = self.command(paths, "--elf", self.elf, "--function", CALLER, "--callee", CALLEE, "--constant", "price", "--out", self.dir)
        self.assertEqual(code, 0, said)
        self.assertIn('h_own is the function "h.isra.0"', said)
        again = shlex.split(said.split("Then run: ")[1])
        for option, value in (("--function", CALLER), ("--callee", CALLEE), ("--constant", "price")):
            self.assertIn((option, value), list(zip(again, again[1:])))

    # 2. The table of a called function with a name of one's own. Without its Memory.lean `same_constants` says nothing, so it must find it.
    def described(self, own, raw):
        source = test_memory_ways.ConstantCallTests.STRUCT + f"memory (box : roStruct Meter @ x0) returns U32 @ x0 {TABLE}\n"
        writer = memory.Writer(own, memory.read(source), source, memory.RULES)
        writer.bytes = {"price": (self.tables["price"], tuple(raw))}
        file = self.dir / "OpenDoor" / own / "Memory.lean"
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(writer.text(), encoding="utf-8")
        return file

    def test_the_table_of_a_called_function_with_an_own_name_is_compared(self):
        given = [constants.Constant("price", self.tables["price"], test_memory_ways.ConstantCallTests.PRICE)]
        for own in ("h_own", "other"):                                       # `other` is also the name of another function of the file.
            with self.subTest(own):
                callee = naming.parse(f'{own} from "h.isra.0"', "--callee")
                check.same_constants(self.data, [self.described(own, test_memory_ways.ConstantCallTests.PRICE)], callee, given, exact=False)
                with self.assertRaisesRegex(SystemExit, rf"OpenDoor/{own}/Memory\.lean: price has 8 bytes .* other contents"):
                    check.same_constants(self.data, [self.described(own, test_memory_ways.ConstantCallTests.BONUS)], callee, given, exact=False)
                with self.assertRaisesRegex(SystemExit, rf"OpenDoor/{own}/Memory\.lean: the callee reads price .* not among the constants"):
                    check.same_constants(self.data, [self.described(own, test_memory_ways.ConstantCallTests.PRICE)], callee, [], exact=False)

    # 3. A description can't say `from`: `memory` must not take the table, or the code, of another function that is called like that.
    def test_memory_refuses_a_called_function_with_an_own_name(self):
        for own, why in (("h_own", "calls h_own: the program has no function of this name"), ("other", "h.isra.0")):
            self.described(own, test_memory_ways.ConstantCallTests.PRICE)
            source = self.dir / "f.mem"
            source.write_text(test_memory_ways.ConstantCallTests.STRUCT + f"memory (box : roStruct Meter @ x0) returns U32 @ x0 stack 16 calls {own} {TABLE}\n")
            for more in ([], ["--example"]):
                with self.subTest(own, more=more):
                    code, said = self.command(memory, "--elf", self.elf, "--function", "f", "--memory", source, "--out", self.dir, *more)
                    self.assertIn("ERROR: ", str(code), said)
                    self.assertIn(why, str(code))
                    self.assertEqual([p.name for p in (self.dir / "OpenDoor").glob("f/*")], [])

    def test_the_bytes_are_not_read_for_an_unknown_called_function(self):
        source = test_memory_ways.ConstantCallTests.STRUCT + f"memory (box : roStruct Meter @ x0) returns U32 @ x0 stack 16 calls h_own {TABLE}\n"
        with self.assertRaisesRegex(SystemExit, "h_own"):
            memory.from_file(self.elf, "f", memory.read(source).constants, ("h_own",))


if __name__ == "__main__":
    unittest.main()
