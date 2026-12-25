# SPDX-License-Identifier: Apache-2.0
"""Tests without Lean. The texts that the command writes are checked by Lean in a run of the tool."""
import contextlib
import io
import json
from pathlib import Path
import re
import struct
import tempfile
import unittest

from ..walk_gen.safety.loader import PAGE_SIZES
from . import index, listing

ROOT = Path(__file__).resolve().parents[2]
ADD, RET, NOP = 0x8B010000, 0xD65F03C0, 0xD503201F       # add x0, x0, x1; ret; nop
PC = 0x80000000                                          # No pinned program lies there.
PAGE = PAGE_SIZES[-1]


def program(functions):
    """A static program file with these functions, one after another."""
    code = b"".join(struct.pack(f"<{len(w)}I", *w) for w in functions.values())
    names, symbols, at = b"\0", struct.pack("<IBBHQQ", 0, 0, 0, 0, 0, 0), PC
    for name, words in functions.items():
        symbols += struct.pack("<IBBHQQ", len(names), 0x12, 0, 1, at, 4 * len(words))
        names, at = names + name.encode() + b"\0", at + 4 * len(words)
    text = PAGE
    sym, strings = text + len(code), text + len(code) + len(symbols)
    sections = strings + len(names)
    head = b"\x7fELF\x02\x01\x01" + bytes(9) + struct.pack(
        "<HHIQQQIHHHHHH", 2, 183, 1, PC, 64, sections, 0, 64, 56, 1, 64, 4, 3)
    load = struct.pack("<IIQQQQQQ", 1, 5, text, PC, PC, len(code), len(code), PAGE)
    row = lambda *x: struct.pack("<IIQQQQIIQQ", *x)
    table = (row(*[0] * 10) + row(0, 1, 6, PC, text, len(code), 0, 0, 4, 0) +
             row(0, 2, 0, 0, sym, len(symbols), 3, 1, 8, 24) + row(0, 3, 0, 0, strings, len(names), 0, 0, 1, 0))
    return (head + load).ljust(text, b"\0") + code + symbols + names + table


class OpenDoorTests(unittest.TestCase):
    def describe(self, *words, name="f", others=None):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "p.elf"
            path.write_bytes(program({name: words} | (others or {})))
            return listing.describe(path, name)

    def forms(self, *words, **rest):
        report, _ = self.describe(*words, **rest)
        return {x["form"].rsplit(".", 1)[1]: x["fits"] for x in report["forms"]}

    def possible(self, *words, **rest):
        return {name for name, fits in self.forms(*words, **rest).items() if fits == "possible"}

    def test_every_claim_text_of_the_library_is_judged(self):
        folder = ROOT / "CertiFFI/Card/Entry/CallSafety"
        found = set()
        for file in ("Claim.lean", "StructClaim.lean"):
            for name, head in re.findall(r"^def (\S+)((?:(?!:=|\n\n).)*):=", (folder / file).read_text(), re.M | re.S):
                if re.search(r"\(f : Code\)", head) and head.rstrip().endswith("Prop"):
                    found.add(name)
        found -= {"Called", "ReadsBlocks.Satisfiable"}  # Parts of a claim, not one.
        self.assertEqual(found, set(self.forms(ADD, RET)))

    def test_numbers_only(self):
        self.assertEqual({"Scalar", "Exact"}, self.possible(ADD, RET))
        self.assertEqual("weaker", self.forms(ADD, RET)["Frame"])

    def test_one_load(self):                                        # ldr x0, [x0, #8]
        got = self.possible(0xF9400400, RET)
        self.assertEqual({"Tables", "ReadsBlocks"}, got)            # An array may be empty, but this always reads.

    def test_store_of_an_argument_has_no_claim_text(self):          # str x1, [x0, #8]
        self.assertEqual(set(), self.possible(0xF9000401, RET))

    def test_loaded_pointer_has_no_claim_text(self):                # ldr x0, [x0]; ldr x0, [x0]
        self.assertEqual(set(), self.possible(0xF9400000, 0xF9400000, RET))

    def test_loop_over_an_array(self):
        # cbz x1, 6; ldrb w3, [x0], #1; add x2, x2, x3; subs x1, x1, #1; b.ne 1; mov x0, x2; ret
        words = 0xB40000C1, 0x38401403, 0x8B030042, 0xF1000421, 0x54FFFFA1, 0xAA0203E0, RET
        report, text = self.describe(*words)
        self.assertEqual({"from": 4, "to": 1}, report["loop"])
        self.assertEqual({"shortest": 2, "longest": None, "without_called_functions": False}, report["steps"])
        self.assertLessEqual({"Array", "ArrayLoop"}, self.possible(*words))
        self.assertIn("count := 7", text)

    def test_stack_and_call(self):
        # stp x29, x30, [sp, #-16]!; bl g; ldp x29, x30, [sp], #16; ret
        words = 0xA9BF7BFD, 0x94000003, 0xA8C17BFD, RET
        report, text = self.describe(*words, others={"g": (ADD, RET)})
        self.assertEqual({"Calls"}, self.possible(*words, others={"g": (ADD, RET)}))
        self.assertEqual([dict(index=1, address=PC + 16, names=["g"], tail=False)], report["calls"])
        self.assertIn("if i = 0 then 16 else if i = 2 then 8 else 1", text)
        self.assertEqual(["sp"], report["accesses"][0]["address_from"])

    def test_registers_and_data(self):
        report, _ = self.describe(0xF9400400, RET)
        first = report["instructions"][0]
        self.assertEqual((["x0"], ["x0"]), (first["reads"], first["writes"]))
        self.assertEqual(dict(store=False, base="x0", offset=8, index=None, bytes=8, element=8, registers=["x0"],
                              base_moves_by=None), first["data"])

    def test_unknown_instruction_gives_no_lean_text(self):          # udf #0
        report, text = self.describe(0, RET)
        self.assertIsNone(text)
        self.assertEqual([0], [gap["index"] for gap in report["gaps"]])
        self.assertEqual([], report["forms"])

    def test_files_lie_where_lean_looks_and_no_old_text_stays(self):
        with tempfile.TemporaryDirectory() as folder:
            elf, out = Path(folder) / "p.elf", Path(folder) / "out"
            for words, code, files in (((ADD, RET), 0, ["f.json", "f.lean"]), ((0, RET), 1, ["f.json"])):
                elf.write_bytes(program({"f": words}))
                with contextlib.redirect_stdout(io.StringIO()):
                    self.assertEqual(code, listing.main(["--elf", str(elf), "--function", "f", "--out", str(out)]))
                self.assertEqual(files, sorted(x.name for x in (out / "OpenDoor").iterdir()))

    def test_nothing_found_names_the_parts(self):
        with tempfile.TemporaryDirectory() as folder:
            rows = [dict(name=n, statement="", doc=None, purpose="step", ops=o, conclusion=[c], core=False)
                    for n, o, c in (("a", ["ldp"], "Timed"), ("b", [], "ReadOK"))]
            (Path(folder) / "index.jsonl").write_text("".join(json.dumps(r) + "\n" for r in rows))
            with contextlib.redirect_stderr(io.StringIO()) as said:
                self.assertEqual(1, index.main(["find", folder, "--op", "ldp", "--concludes", "ReadOK"]))
            self.assertIn("Each part alone: --op ldp: 1, --concludes ReadOK: 1", said.getvalue())

    def test_text_depends_on_file_and_function_only(self):
        self.assertEqual(self.describe(ADD, RET), self.describe(ADD, RET))
        self.assertNotIn("/tmp", self.describe(ADD, RET)[1])

    def test_names(self):
        self.assertIn("namespace OpenDoor.«end»", self.describe(ADD, RET, name="end")[1])
        for name in ("a.b", "1f", "f$g"):
            with self.assertRaisesRegex(ValueError, "unsupported identifier"):
                self.describe(ADD, RET, name=name)

    def test_core_names_are_sorted_and_unique(self):
        names = index.core_names()
        self.assertEqual(sorted(set(names)), names)

    def test_a_missing_core_name_is_refused(self):
        with self.assertRaisesRegex(ValueError, "does not have"):
            index.sort("")

    def test_every_instruction_has_a_step_rule_to_look_for(self):
        self.assertEqual(set(index.TABLE), set().union(*index.STEP_RULES.values()))

    def test_find(self):
        entry = dict(name="CertiFFI.Card.X.stepLdp", statement="ReadOK here", doc=None, purpose="step", ops=["ldp"],
                     conclusion=["CertiFFI.Card.Walk.OpStep.Timed"], core=True)
        self.assertEqual([entry], index.find([entry], ["readok"], op="ldp", concludes="Timed", purpose="step", core=True))
        self.assertEqual([], index.find([entry], concludes="imed"))
        json.dumps(entry)


if __name__ == "__main__":
    unittest.main()
