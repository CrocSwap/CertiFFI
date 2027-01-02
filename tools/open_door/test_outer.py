# SPDX-License-Identifier: Apache-2.0
"""outer.py: variables that the loader finds by name (stderr)."""
import contextlib
import io
import json
import pathlib
import tempfile
import unittest
from unittest import mock

from . import joint, listing, outer, paths, shifted
from .test_joint_files import F, LINK, file, to_data
from .test_shifted import ADD, RET, ldr_uoff
from .test_stack_guard import GLOB_DAT, RELATIVE, SLOT

A, B, OPEN = LINK, LINK + 8, LINK + (1 << 16)
FIRST = [("__stack_chk_guard", 0x11, 8), ("__stack_chk_fail", 0x12, 0), ("strlen", 0x12, 0)]


def with_symbols(*more, places=None):
    """The program of test_joint_files with `more` symbols, numbered from 4 on, and the places [(address, number of the symbol, addend)]."""
    places = [(A, 4, 0)] if places is None else places
    return shifted.File(file(symbols=[*FIRST, *more], relocations=((SLOT, GLOB_DAT, 1, 0), *((at, GLOB_DAT, number, addend) for at, number, addend in places))))


class Place(unittest.TestCase):
    def refused(self, why, data, at=A, width=8, named=("stderr",)):
        with self.assertRaisesRegex(ValueError, why):
            outer.place(data, at, width, named)

    def test_accepted(self):
        for info in (0x11, 0x10):                               # A variable, and a symbol without a type.
            self.assertEqual(outer.place(with_symbols(("stderr", info, 8)), A, 8, ("stderr",)), "stderr")

    def test_the_name_must_be_given(self):
        self.refused("give --outer stderr", with_symbols(("stderr", 0x11, 8)), named=("stdout",))

    def test_only_the_whole_place(self):
        data = with_symbols(("stderr", 0x11, 8))
        self.refused("only the whole address of stderr", data, width=4)
        self.refused("only the whole address of stderr", data, at=A + 4, width=4)

    def test_what_stands_there(self):
        for info, why in ((0x16, "memory of a thread"), (0x1A, "picks when it starts"), (0x21, "weak symbol"), (0x20, "weak symbol")):
            self.refused(why, with_symbols(("stderr", info, 8)))
        self.refused("stack guard", with_symbols(("stderr", 0x11, 8)), at=SLOT, named=("stderr", "__stack_chk_guard"))

    def test_a_function_is_a_number(self):
        for info, weak in ((0x12, False), (0x22, True)):
            name = outer.place(with_symbols(("free", info, 0)), A, 8, ("free",))
            self.assertEqual((name, type(name), name.here, name.weak), ("free", outer.Number, False, weak))
        self.refused("give --outer free", with_symbols(("free", 0x12, 0)))
        self.refused("can still be written", with_symbols(("free", 0x12, 0), places=[(OPEN, 4, 0)]), at=OPEN, named=("free",))
        self.refused("addend", with_symbols(("free", 0x12, 0), places=[(A, 4, 8)]), named=("free",))
        with mock.patch.object(outer, "entry", lambda *_: (2, 1, True, 0x1000, 40)):          # One that this file has itself: another file can take its place, and the number is any number.
            self.assertTrue(outer.place(with_symbols(("free", 0x12, 0)), A, 8, ("free",)).here)

    def test_one_that_this_file_has(self):
        """Weak, strong or unique: its address may lead into this file, and moves with it. So it is a number, and the header can't name the variable behind it."""
        for binding in (1, outer.WEAK, 10):
            with mock.patch.object(outer, "entry", lambda *_: (1, binding, True, OPEN, 40)):
                name = outer.place(with_symbols(("shown", 0x11, 40)), A, 8, ("shown",))
                self.assertEqual((name, type(name), name.here, name.variable), ("shown", outer.Number, True, True))
                self.refused("give --outer shown", with_symbols(("shown", 0x11, 40)))
        for kind in (6, 10):
            with mock.patch.object(outer, "entry", lambda *_: (kind, 1, True, OPEN, 40)):
                self.refused("--outer doesn't support that", with_symbols(("shown", 0x11, 40)), named=("shown",))

    def test_a_number_keeps_its_mark_on_the_way_to_the_judge(self):
        """From the symbol table to `outerCode`. Without the mark the judge would take the function for a variable of another file, and a header could name memory behind its address."""
        with mock.patch.object(outer, "entry", lambda *_: (2, 1, False, OPEN, 0)):
            name = outer.place(with_symbols(("free", 0x12, 0)), A, 8, ("free",))
        text = joint.facts(None, False, {}, [], outer=outer.distances({A: name, A + 8: "stdout"}, A - 48, ("free", "stdout")))
        told = json.loads(text[text.index("{"):])
        self.assertEqual(([d for d, _ in told["outer"]], told["outerCode"]), ([48, 56], [48]))

    def test_paths_sends_to_the_joint_claim(self):
        self.assertTrue(paths.from_the_file(["free"], []))
        self.assertTrue(paths.from_the_file([], ["ADDRESS OF A FUNCTION: instruction 0"]))
        self.assertFalse(paths.from_the_file([], ["path0: from 0 to return at 3"]))
        self.assertIn("the address of a function", paths.JOINT)

    def test_what_is_said_of_its_own_variable(self):
        shown = outer.Number("shown", here=True, variable=True)
        line, = outer.lines({A: shown})
        for part in ("holds the address of the variable shown", "any number may stand there", "the loader can take one of another file in its place", "give --variable shown in place of --outer shown"):
            self.assertIn(part, line)
        told = joint.facts(None, False, {}, [], outer=[(48, shown)])
        self.assertIn('"outerCode":[48]', told)

    def test_the_entry(self):
        one = ("stderr", 0x11, 8)
        self.refused("addend", with_symbols(one, places=[(A, 4, 8)]))
        self.refused("can still be written", with_symbols(one, places=[(OPEN, 4, 0)]), at=OPEN)
        self.refused("not a multiple of 8", with_symbols(one, places=[(A + 4, 4, 0)]), at=A + 4)
        self.refused("more than once", with_symbols(one, places=[(A, 4, 0), (A, 4, 0)]))
        self.refused("more than once", with_symbols(one, places=[(A, 4, 0), (A + 4, 4, 0)]))
        self.refused("relocation of type 1027", shifted.File(file(relocations=((SLOT, GLOB_DAT, 1, 0), (A, RELATIVE, 0, SLOT)))))


class Together(unittest.TestCase):
    def refused(self, why, *args):
        with self.assertRaisesRegex(ValueError, why):
            outer.together(*args)

    def test_two_variables(self):
        outer.together({A: "stderr", B: "stdout"}, ["stderr", "stdout"])
        first, second, both = outer.lines({A: "stderr", B: "stdout"})
        self.assertIn(f"{A:#x} in the table of this file holds the address of stderr", first)
        self.assertEqual(both, "The statement assumes that stderr and stdout are different variables.")

    def test_distances(self):
        found = {B: "stdout", A: "stderr"}
        self.assertEqual(outer.distances(found, 0x1000, ["stderr", "stdout"]), [(A - 0x1000, "stderr"), (B - 0x1000, "stdout")])
        for start in (A, A + 4):
            with self.assertRaisesRegex(ValueError, "lies before the function"):
                outer.distances(found, start, ["stderr", "stdout"])

    def test_what_check_prints(self):
        said = outer.checked({A: "stderr"}, [dict(name="stderr", distance=48, described=True, beside=["fputc", "malloc"])])
        self.assertIn("written (first instruction + 48), and stderr itself, which stands at the address in it, [(first instruction + 48)].", said[1])
        self.assertIn("ASSUMED, NOT PROVED: fputc and malloc don't change stderr.", said[2])
        said = outer.checked({A: "stderr"}, [dict(name="stderr", distance=48, described=False, beside=[])])
        self.assertEqual(len(said), 2)
        self.assertIn("says nothing of what stderr holds", said[1])
        self.assertNotRegex(" ".join(said), "unchanged|as before|at the end")

    def test_what_is_said_of_a_function(self):
        free, mine, late = outer.Number("free"), outer.Number("mine", here=True), outer.Number("late", weak=True)
        one, two, three = outer.lines({A: free, B: mine, B + 8: late})
        for line in (one, two, three):
            self.assertIn("any number may stand there", line)
            self.assertNotIn("variable", line)
        self.assertIn("can take one of another file in its place", two)
        self.assertIn("the loader writes 0", three)
        self.assertNotIn("the loader writes 0", one)
        said = outer.checked({A: free}, [dict(name="free", distance=48, described=False, beside=[])])
        self.assertEqual(said[1], "The kernel has compared the place for free with the file. In the statement it is written (first instruction + 48), and what stands there is a number.")
        self.assertEqual(said[2], "ADDRESS OF free: if `allowed` or `value` leaves out one number here, it leaves out the calls in which the loader has written this number. Look at what they say of it.")
        said = outer.checked({A: mine}, [dict(name="mine", distance=48, described=False, beside=[])])
        self.assertIn("has written this number, for example one place at which Linux may load this file. Look", said[2])
        outer.together({A: free, B: free}, ["free"])            # Two places with a number in each.
        self.assertEqual(outer.numbers({A: free, B: "stderr", B + 8: free}), ["free"])
        told = joint.facts(None, False, {}, [], outer=[(48, free), (56, "stderr")])
        self.assertIn('"outer":[[48,"free"],[56,"stderr"]],"outerCode":[48]', told)

    def test_given_and_loaded(self):
        self.refused("no compared code loads the address of stdout", {A: "stderr"}, ["stderr", "stdout"])
        self.refused("given twice", {A: "stderr"}, ["stderr", "stderr"])

    def test_two_places_for_one_variable(self):
        self.refused("from 2 places", {A: "stderr", B: "stderr"}, ["stderr"])

    def test_two_names_of_one_variable(self):
        for a, b in (("environ", "__environ"), ("_environ", "environ"), ("program_invocation_name", "__progname_full"), ("__progname", "program_invocation_short_name")):
            self.refused("two names of one variable", {A: a, B: b}, [a, b])


class Commands(unittest.TestCase):
    """listing and paths with --outer. judge.lean decides whether the form is open; here it is opened by hand."""
    WORDS = (to_data(A), ldr_uoff(3, 1, 1, A & 0xfff), ldr_uoff(3, 0, 1, 0), RET)

    def run_tool(self, tool, *more, words=WORDS, opened=True, **how):
        symbols = [*FIRST, ("stderr", 0x11, 8), ("stdout", 0x11, 8)]
        data = file(words, symbols=symbols, relocations=((SLOT, GLOB_DAT, 1, 0), (A, GLOB_DAT, 4, 0), (B, GLOB_DAT, 5, 0)), **how)
        with tempfile.TemporaryDirectory() as folder:
            elf = pathlib.Path(folder, "f.so")
            elf.write_bytes(data)
            said, wrong, names = io.StringIO(), io.StringIO(), joint.opened()
            with contextlib.redirect_stdout(said), contextlib.redirect_stderr(wrong), mock.patch("sys.argv", ["tool", "--elf", str(elf), "--function", "f", "--out", folder, *more]), \
                    mock.patch.object(joint, "opened", lambda: names | {"outer"} if opened else names - {"outer"}):
                code = tool.main()
            if code:                                            # listing prints its refusal and returns 1; paths raises.
                raise SystemExit(wrong.getvalue() or said.getvalue())
            return said.getvalue()

    def refused(self, why, tool, *more, **how):
        with self.assertRaises(SystemExit) as stop:
            self.run_tool(tool, *more, **how)
        self.assertRegex(str(stop.exception), why)

    def test_accepted_and_told(self):
        for tool in (listing, paths):
            said = self.run_tool(tool, "--outer", "stderr")
            self.assertEqual(said.count(f"FROM THE LOADER: {A:#x} in the table of this file holds the address of stderr"), 1, tool.__name__)
        self.assertRegex(said, r"tools\.open_door\.check .*--outer stderr --joint")

    def test_refused(self):
        for tool in (listing, paths):
            self.refused("give --outer stderr", tool)
            self.refused("give --outer stderr", tool, "--outer", "stdout")
            self.refused("no compared code loads the address of stdout", tool, "--outer", "stderr", "--outer", "stdout")
            self.refused("--outer: this check does not support that claim yet", tool, "--outer", "stderr", opened=False)
            self.refused("no compared code loads the address of stderr", tool, "--outer", "stderr", words=(ADD, RET))

    def test_a_command_without_the_option_refuses(self):
        """`check` calls `read`, `describe` and `reached` without names. It must not let a load through that judge.lean knows nothing about."""
        data = file(self.WORDS, symbols=[*FIRST, ("stderr", 0x11, 8)], relocations=((SLOT, GLOB_DAT, 1, 0), (A, GLOB_DAT, 4, 0)))
        with tempfile.TemporaryDirectory() as folder:
            elf = pathlib.Path(folder, "f.so")
            elf.write_bytes(data)
            for call in (listing.read, listing.describe):
                with self.assertRaisesRegex(ValueError, "which is for stderr, not __stack_chk_guard"):
                    call(elf, "f")
            with self.assertRaisesRegex(SystemExit, "which is for stderr, not __stack_chk_guard"):
                paths.reached(elf, "f", (), ("__stack_chk_fail",))      # Without any other option it leaves the refusal to the next reader.

    def test_the_address_and_a_store_stay_refused(self):
        add = 0x91000000 | (A & 0xfff) << 10 | 1 << 5 | 1
        store = 0xF9000000 | (A & 0xfff) // 8 << 10 | 1 << 5 | 2
        for word in (add, store):
            self.refused("which is for stderr, not __stack_chk_guard", paths, "--outer", "stderr", words=(to_data(A), word, RET))



class Pointed(unittest.TestCase):
    """A variable of this file itself that holds the address of a struct."""
    def test_which_variables_the_judge_hears_of(self):
        from types import SimpleNamespace as V
        at = F + 4096
        ones = [V(name="a", at=at, size=8), V(name="small", at=at + 8, size=4), V(name="table", at=at + 16, size=16), V(name="before", at=F - 8, size=8)]
        self.assertEqual(outer.own_places(ones, F), [(4096, "a")])

    def test_the_lines(self):
        one = {"name": "parent_class", "distance": 69632, "beside": ["note", "free"], "behind": ["the struct that the variable parent_class points to"]}
        place, assumed, first, second, look, example = outer.pointed([one])
        self.assertIn("(first instruction + 69632), without its name, and your function only reads it.", place)
        self.assertEqual(assumed, "ASSUMED, NOT PROVED: during the whole call, also after the call through the address, none of these functions changes the variable parent_class or the struct that it points to:")
        self.assertEqual((first, second, look), ("  note", "  free", "Look at what they do: if one of them changes that, this result says nothing about the call."))
        one["beside"], one["behind"] = ["note"], one["behind"] * 2
        self.assertEqual(outer.pointed([one])[1:], ["ASSUMED, NOT PROVED: during the whole call, also after the call through the address, this function does not change the variable parent_class or one of the structs on the way to the address:", "  note",
                                                   "Look at what it does: if it changes that, this result says nothing about the call.", "The example shows a call in which the structs lie outside this file."])
        self.assertEqual(example, "The example shows a call in which the struct lies outside this file.")

    def test_without_another_function_nothing_is_assumed(self):
        self.assertFalse([line for line in outer.pointed([{"name": "p", "distance": 8, "beside": [], "behind": ["the struct that the variable p points to"]}]) if "ASSUMED" in line])


if __name__ == "__main__":
    unittest.main()
