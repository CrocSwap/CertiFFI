# SPDX-License-Identifier: Apache-2.0
"""The rare instructions of more_forms.py: their words, what the tool says about them, and the files that it writes."""
from pathlib import Path
import re
import tempfile
import unittest

from tools.open_door import alignment, check, listing, memory_vectors, more_forms, paths, vectors
from tools.open_door.test_open_door import program

ROOT = Path(__file__).resolve().parents[2]
RET = 0xD65F03C0
# word: name, bytes (0 for no access), alignment, what it reads and writes of x0 to x30 and sp (31), what the reader sees. Compared with GNU objdump.
SINGLES = {
    0xC8DFFC20: ("ldar", 8, 8, {1}, {0}, ["x0"]), 0x88DFFC3F: ("ldar", 4, 4, {1}, set(), ["xzr"]), 0x08DFFC20: ("ldarb", 1, 1, {1}, {0}, ["x0"]),
    0x48DFFFE0: ("ldarh", 2, 2, {31}, {0}, ["x0"]), 0xF8BFC020: ("ldapr", 8, 8, {1}, {0}, ["x0"]), 0xB8BFC020: ("ldapr", 4, 4, {1}, {0}, ["x0"]),
    0xC89FFC20: ("stlr", 8, 8, {0, 1}, set(), ["x0"]), 0x889FFC3F: ("stlr", 4, 4, {1}, set(), ["xzr"]), 0x089FFC20: ("stlrb", 1, 1, {0, 1}, set(), ["x0"]),
    0x489FFC20: ("stlrh", 2, 2, {0, 1}, set(), ["x0"]), 0xD5033BBF: ("dmb", 0, 1, set(), set(), []), 0xD5033FDF: ("isb", 0, 1, set(), set(), []),
    0xF9800040: ("prfmImm", 0, 1, {2}, set(), []), 0xF8A36840: ("prfmReg", 0, 1, {2, 3}, set(), []),
    0x69408440: ("ldpswOffset", 8, 4, {2}, {0, 1}, ["x0", "x1"]), 0x69C08440: ("ldpswPre", 8, 4, {2}, {0, 1, 2}, ["x0", "x1"]), 0x68C08440: ("ldpswPost", 8, 4, {2}, {0, 1, 2}, ["x0", "x1"]),
    0x38801C20: ("ldrsbPre", 1, 1, {1}, {0, 1}, ["x0"]), 0x78801C20: ("ldrshPre", 2, 2, {1}, {0, 1}, ["x0"]), 0xB8801C20: ("ldrswPre", 4, 4, {1}, {0, 1}, ["x0"]),
    0x9BA28C20: ("umsubl", 0, 1, {1, 2, 3}, {0}, ["x0"]), 0xD53BD040: ("mrs", 0, 1, set(), {0}, ["x0"]),       # mrs x0, tpidr_el0
}
# word: name, bytes, whether the pointer moves, the first and the last register
STRUCTURES = {
    0x4C407020: ("ld1", 16, False, "v0", "v0"), 0x4C40A020: ("ld1", 32, False, "v0", "v1"), 0x4C406020: ("ld1", 48, False, "v0", "v2"), 0x4C402020: ("ld1", 64, False, "v0", "v3"),
    0x0C407C20: ("ld1", 8, False, "v0", "v0"), 0x4C408020: ("ld2", 32, False, "v0", "v1"), 0x4C40403F: ("ld3", 48, False, "v31", "v1"), 0x4C400020: ("ld4", 64, False, "v0", "v3"),
    0x4D400020: ("ld1Lane", 1, False, "v0", "v0"), 0x4D408020: ("ld1Lane", 4, False, "v0", "v0"), 0x4D408420: ("ld1Lane", 8, False, "v0", "v0"),
    0x4D600020: ("ld2Lane", 2, False, "v0", "v1"), 0x4D402020: ("ld3Lane", 3, False, "v0", "v2"), 0x4D602020: ("ld4Lane", 4, False, "v0", "v3"), 0x4D606020: ("ld4Lane", 8, False, "v0", "v3"),
    0x4D40C020: ("ld1R", 1, False, "v0", "v0"), 0x0D40CC20: ("ld1R", 8, False, "v0", "v0"), 0x4D60C020: ("ld2R", 2, False, "v0", "v1"), 0x4D40E020: ("ld3R", 3, False, "v0", "v2"), 0x4D60E020: ("ld4R", 4, False, "v0", "v3"),
    0x4CDF7020: ("ld1MultiplePost", 16, True, "v0", "v0"), 0x4CDF8020: ("ld2MultiplePost", 32, True, "v0", "v1"), 0x4CDF4020: ("ld3MultiplePost", 48, True, "v0", "v2"), 0x4CDF0020: ("ld4MultiplePost", 64, True, "v0", "v3"),
    0x4DDF0020: ("ld1LanePost", 1, True, "v0", "v0"), 0x4DFF0020: ("ld2LanePost", 2, True, "v0", "v1"), 0x4DDF2020: ("ld3LanePost", 3, True, "v0", "v2"), 0x4DFF2020: ("ld4LanePost", 4, True, "v0", "v3"),
    0x4DDFC020: ("ld1RPost", 1, True, "v0", "v0"), 0x4DFFC020: ("ld2RPost", 2, True, "v0", "v1"), 0x4DDFE020: ("ld3RPost", 3, True, "v0", "v2"), 0x4DFFE020: ("ld4RPost", 4, True, "v0", "v3"),
    0x4C007020: ("st1", 16, False, "v0", "v0"), 0x4C008020: ("st2", 32, False, "v0", "v1"), 0x4C004020: ("st3", 48, False, "v0", "v2"), 0x4C000020: ("st4", 64, False, "v0", "v3"),
    0x4D000020: ("st1Lane", 1, False, "v0", "v0"), 0x4D200020: ("st2Lane", 2, False, "v0", "v1"), 0x4D002020: ("st3Lane", 3, False, "v0", "v2"), 0x4D202020: ("st4Lane", 4, False, "v0", "v3"),
    0x4C9F7020: ("st1MultiplePost", 16, True, "v0", "v0"), 0x4C9F8020: ("st2MultiplePost", 32, True, "v0", "v1"), 0x4C9F4020: ("st3MultiplePost", 48, True, "v0", "v2"), 0x4C9F0020: ("st4MultiplePost", 64, True, "v0", "v3"),
    0x4D9F0020: ("st1LanePost", 1, True, "v0", "v0"), 0x4DBF0020: ("st2LanePost", 2, True, "v0", "v1"), 0x4D9F2020: ("st3LanePost", 3, True, "v0", "v2"), 0x4DBF2020: ("st4LanePost", 4, True, "v0", "v3"),
}
# Reserved words, words whose result the architecture leaves open, and neighbours that are other instructions.
NAMELESS = {
    0x4C40C020: "a reserved opcode", 0x0C408C20: "ld2 with .1d", 0x4C608020: "bit 21 set", 0x4D404420: "a halfword with an odd size", 0x4D409420: "a doubleword with s = 1",
    0x4D408820: "a word with size 2", 0x4D40D020: "ld1r with s = 1", 0x4D00C020: "a store that repeats", 0xC85FFC20: "ldaxr", 0xC8007C20: "stxr", 0xC8DF7C20: "ldlar", 0xD5033B9F: "dsb",
    0xF8A3685F: "rprfm", 0xD53BD060: "mrs x0, tpidrro_el0", 0xD53B4200: "mrs x0, nzcv", 0xD53BD05F: "mrs xzr, tpidr_el0", 0x69400441: "ldpsw with x1 twice", 0x69C08400: "ldpsw that moves x0 and loads it", 0x38801C00: "ldrsb that moves x0 and loads it", 0x69C087E0: "ldpsw that moves sp",
}


def rows(*words):
    return listing.rows_of("f", words)[0]


class MoreForms(unittest.TestCase):
    def written(self, *words, cuts=()):
        with tempfile.TemporaryDirectory() as folder:
            elf = Path(folder) / "f.elf"
            elf.write_bytes(program({"f": words}))
            lines, target = paths.write(elf, "f", cuts, folder)
            return lines, target.read_text()

    def described(self, *words):
        with tempfile.TemporaryDirectory() as folder:
            elf = Path(folder) / "f.elf"
            elf.write_bytes(program({"f": words}))
            return listing.describe(elf, "f")

    def test_every_form_has_a_word_here(self):
        self.assertEqual(19, len(more_forms.SINGLES))
        self.assertEqual(40, len(more_forms.STRUCTURES))
        self.assertEqual({*more_forms.SINGLES, *more_forms.STRUCTURES}, {found[0] for found in [*SINGLES.values(), *STRUCTURES.values()]})

    def test_single_ones(self):
        for word, (name, size, align, reads, writes, seen) in SINGLES.items():
            with self.subTest(name=name, word=hex(word)):
                row, = rows(word)
                mem, entry = vectors.memory(row), vectors.entry_of(row)
                self.assertEqual((True, False, name, align, seen), (vectors.is_single(row), vectors.is_vector(row), row.form, vectors.width(row), vectors.registers(row)))
                self.assertEqual((reads, writes, False, False), (entry.reads(row, mem), entry.writes(row, mem), entry.flags_in, entry.flags_out))
                self.assertEqual(size, mem[1] * len(mem[2]) if mem else 0)
                self.assertEqual(name.startswith("st"), vectors.is_store(row))
                self.assertIn(f".{name} ⟨" if name == "mrs" else f".more (.{name} ⟨", vectors.operand(row))

    def test_the_offset_and_the_moved_pointer(self):
        at = lambda word: vectors.memory(*rows(word))[3:]
        self.assertEqual([(4, None), (4, 4), (0, 4), (-8, -8), (1, 1), (-1, -1), (0, None)],
                         [at(w) for w in (0x69408440, 0x69C08440, 0x68C08440, 0x69FF0440, 0x38801C20, 0x389FFC20, 0xC8DFFC20)])
        self.assertEqual([None, 16, None], [at(w)[1] for w in (0x4C407020, 0x4CDF7020, 0x4CC27020)])           # ld1 {v0.16b}, [x1], x2: not a fixed step

    def test_structures(self):
        for word, (name, size, moves, first, last) in STRUCTURES.items():
            with self.subTest(name=name, word=hex(word)):
                row, = rows(word)
                mem, entry, seen = vectors.memory(row), vectors.entry_of(row), vectors.registers(row)
                self.assertEqual((True, False, name, 1, size, first, last), (vectors.is_vector(row), vectors.is_single(row), row.form, vectors.width(row), mem[1], seen[0], seen[-1]))
                self.assertEqual(({1}, {1} if moves else set(), name.startswith("st")), (entry.reads(row, mem), entry.writes(row, mem), vectors.is_store(row)))
        self.assertEqual({1, 2}, vectors.Entry.reads(row := rows(0x4CC27020)[0], vectors.memory(row)))

    def test_the_elements(self):
        # The size of an element (0 to 3) and its number, None for one that is repeated.
        for word, want in {0x4D401C20: (0, 15), 0x0D401C20: (0, 7), 0x4D405820: (1, 7), 0x4D409020: (2, 3), 0x4D408420: (3, 1), 0x0D40C420: (1, None)}.items():
            row, = rows(word)
            self.assertEqual(want, more_forms.element(row.fields), hex(word))

    def test_nameless(self):
        for word, what in NAMELESS.items():
            self.assertEqual([None], rows(word), what)
        for name in more_forms.SINGLES:             # The tool for certificates doesn't know them, and no form of vectors.py has the same word.
            word = more_forms.SINGLES[name][0]
            self.assertNotIn("vector", type(rows(word)[0]).__name__.lower(), name)

    def test_the_library_has_the_names(self):
        library = ROOT / "CertiFFI/Card/Entry/CallSafety"
        words = (ROOT / "CertiFFI/Card/Walk/Listing.lean").read_text()
        records = "".join((library / f"{f}.lean").read_text() for f in ("RecordHint", "RecordSigned", "RecordOrdered", "RecordStructure"))
        for name in (*more_forms.SINGLES, *more_forms.STRUCTURES):
            self.assertRegex(words, rf"(?m)^\s*\| {name}\b", name)
            if name != "mrs":                   # Its step stands in ThreadSteps.lean and takes no record from these files.
                self.assertRegex(records, rf"(?m)^theorem {name} ", name)
        used = "".join(vectors.step(0, *rows(word)) for word in (*SINGLES, *STRUCTURES))
        thread = (library / "ThreadSteps.lean").read_text()
        for name in ("stepThread", "threadSite"):
            self.assertIn(f"Claim.Joint.{name} ", used)
            self.assertRegex(thread, rf"(?m)^theorem {name}\b", name)
        for file, lead in (("SingleSteps", "SingleSteps"), ("StructureSteps", "MoreSteps")):
            text = (library / f"{file}.lean").read_text()
            for name in set(re.findall(rf"\b{lead}\.(\w+)", used)) - {*more_forms.SINGLES, *more_forms.STRUCTURES}:
                self.assertRegex(text, rf"(?m)^(theorem|def) {name}\b", name)

    def test_paths_for_a_function_with_ordinary_registers_only(self):
        lines, text = self.written(0xF8008401, 0x889FFC01, 0xD5033BBF, RET)                                    # str x1, [x0], #8; stlr w1, [x0]; dmb ish; ret
        self.assertEqual(["path0: from 0 to the single instruction 1, instructions 0; no branch", "single1: from 1 to 2, instruction 1 (stlr x1)", "single2: from 2 to 3, instruction 2 (dmb)"], lines)
        self.assertIn("public import CertiFFI.Card.Entry.CallSafety.SingleSteps\n", text)
        for no in ("SimdSteps", "SimdRecord", "theorem keeps"):         # It needs no right to run vector instructions.
            self.assertNotIn(no, text)
        self.assertIn("\n  | 1 => .more (.stlr ⟨0, 0, 1⟩)\n", text)
        self.assertIn("(span : SpanAt P (baseOf t.g t.sp 0) 4 4)\n    (perm : WriteNormalOK E s (baseOf t.g t.sp 0) 4)", text)

    def test_paths_for_both_kinds(self):
        _, text = self.written(0xC8DFFC20, 0x4C407020, RET)
        for part in ("SimdSteps", "SingleSteps", "StructureSteps"):
            self.assertEqual(1, text.count(f"public import CertiFFI.Card.Entry.CallSafety.{part}\n"))
        self.assertEqual(1, text.count("theorem keeps :"))
        self.assertIn("namespace single0\n", text)
        self.assertIn("namespace vector1\n", text)

    def test_the_listing(self):
        report, text = self.described(0xC8DFFC20, 0x69408440, 0xD5033BBF, RET)
        self.assertEqual([], report["gaps"])
        self.assertIn("if i = 0 then 8 else if i = 1 then 4 else 1", text)
        self.assertEqual({"store": False, "base": "x1", "offset": 0, "index": None, "bytes": 8, "element": 8, "registers": ["x0"], "base_moves_by": None}, report["instructions"][0]["data"])
        fits = lambda *words: {f["form"].split("Claim.")[1]: f["fits"] for f in self.described(*words)[0]["forms"]}
        self.assertNotEqual("no", fits(0xC8DFFC00, RET)["Memory.Works"])
        self.assertEqual("no", fits(0x4C407020, RET)["Memory.Works"])
        self.assertNotIn("Memory.WorksVector", fits(0xC8DFFC00, RET))
        with self.assertRaisesRegex(ValueError, "--any-address 0"):
            listing.any_address(rows(0xC8DFFC20), [0])

    def test_two_accesses_that_ask_for_different_addresses(self):
        line, = alignment.warnings(rows(0xC8DFFC20, 0x39400422, 0x79400C23, 0x78401023, RET), (), listing.ANY_ADDRESS) or [""]       # x1 a multiple of 8, and ldurh at x1 + 1
        self.assertIn("instruction 0 needs x1 to be a multiple of 8", line)

    def test_what_check_says(self):
        said = lambda *words: more_forms.sentences(row.form for row in rows(*words) if vectors.is_single(row))
        self.assertEqual([more_forms.ORDER, more_forms.HINT], said(0xF9800040, 0xC8DFFC20, 0xD5033BBF))
        for word, (name, *_) in SINGLES.items():
            self.assertEqual([more_forms.HINT] if name.startswith("prfm") else [more_forms.ORDER] if name[:4] in ("ldar", "ldap", "stlr") or name in ("dmb", "isb") else [], said(word), name)
        self.assertEqual([], check.order_lines({"f": (0x94000002, RET)}))
        self.assertEqual(["ABOUT THE INSTRUCTIONS OF g. Say this in your answer, too:", f"- {more_forms.HINT}"], check.order_lines({"f": (0x94000002, RET), "g": (0xF9800040, RET)}))
        for file in ("check", "joint"):                 # Both print a verdict.
            self.assertRegex((ROOT / f"tools/open_door/{file}.py").read_text(), r"print\(\"\\n\"\.join\((check\.)?order_lines\(")

    def test_a_long_function(self):
        """From 129 instructions on, both files find each one through the same tree of tests."""
        apart = [w for w, found in {**SINGLES, **STRUCTURES}.items() if 31 not in (found[3] if w in SINGLES else ())]
        for count in (128, 129, 400):
            words = [*apart, *[0x91000400] * (count - len(apart) - 1), RET]
            _, text = self.written(*words)
            found = rows(*words)
            code = listing.lean("f", 0x1000, words, found, "0" * 64)
            chosen = code.split("def width (i : Nat) : Nat :=")[1].split("\n\n")[0].strip()
            self.assertNotIn("opsArr", text)
            for i, row in enumerate(found):
                if vectors.is_apart(row):
                    self.assertIn(f"\nnamespace {paths.kind(row)}{i}\n", text)
                    self.assertEqual(vectors.width(row), at(chosen, i), row.form)
            if len(words) > 128:
                for part in ("ops", "listing", "width"):
                    self.assertEqual(*(re.search(rf"^def {part} .*(?:\n  .*)*", t, re.M)[0] for t in (code, text)))

    def test_the_agreed_words(self):            # Decided as they stand. A change needs a new decision.
        page = (ROOT / "docs/by-hand/single-steps.md").read_text()
        self.assertIn(more_forms.ORDER, page)
        self.assertIn(more_forms.HINT, page)
        self.assertIn("the block counts as touched as a whole. Nothing says that the access happens in one piece.", (ROOT / "docs/by-hand/vector-registers.md").read_text())
        self.assertIn(more_forms.ORDER, (ROOT / "docs/by-hand/examples/publish/letter.md").read_text())

    def test_the_command_memory_refuses_them(self):
        for words, why in (((0xC8DFFC22, 0x3DC00020, RET), "this instruction isn't supported here yet"), ((0x4C407020, RET), "loads or stores by elements")):
            with self.assertRaisesRegex(memory_vectors.Gap, why):
                memory_vectors.refuse(rows(*words), Plain(), "f")

    def test_the_example(self):
        self.assertEqual("publish", paths.closest(rows(0xF8008401, 0x52800021, 0x889FFC01, RET)))
        self.assertNotEqual("publish", paths.closest(rows(0xF9800040, 0xF9400000, RET)))


def at(text, i):
    """What Lean's `if i < 3 then (A) else (B)`, or a chain with `i = 3`, gives for the number i."""
    words = re.findall(r"if i [<=] \d+ then|else|\d+|[()]", text)

    def read():
        word = words.pop(0)
        if word == "(":
            value = read()
            words.pop(0)
            return value
        if not word.startswith("if"):
            return int(word)
        yes, _, no = read(), words.pop(0), read()
        n = int(word.split()[3])
        return yes if (i < n if "<" in word else i == n) else no
    return read()


class Plain:
    """A description of a function in which nothing stands in the way of vector registers."""
    calls = assumes = constants = signed = anywhere = stack = position = indexed = None
    structs = arrays = ()


if __name__ == "__main__":
    unittest.main()
