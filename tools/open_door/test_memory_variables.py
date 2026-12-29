# SPDX-License-Identifier: Apache-2.0
"""Tests for program variables in `memory` and `check`, without gcc and Lean."""
import pathlib
import tempfile
import unittest

from tools.open_door import check, memory, memory_example, memory_variables, variables
from tools.open_door.test_variables import build_elf

STT_FUNC = 2


def make_elf(symbols=(), **kw):
    """Build a synthetic static AArch64 ELF64 with a minimal function `f` (one `ret`) at 0x60401000."""
    syms = [("f", STT_FUNC, 1, 0x60401000, 4), *symbols]
    return build_elf(symbols=syms, **kw)


def parse(source):
    return memory.read(source)


def check_from_file(source, elf_bytes, const_bytes=None):
    m = parse(source)
    with tempfile.TemporaryDirectory() as d:
        elf = pathlib.Path(d) / "prog.elf"
        elf.write_bytes(elf_bytes)
        return memory_variables.from_file(elf, "f", m, const_bytes or {})


class ReaderTests(unittest.TestCase):
    def refused_parse(self, source, *words):
        with self.assertRaises(SystemExit) as cm:
            parse(source)
        msg = str(cm.exception)
        for w in words:
            self.assertIn(w, msg)

    def refused_elf(self, source, elf_bytes, *words, const_bytes=None):
        with self.assertRaises(SystemExit) as cm:
            check_from_file(source, elf_bytes, const_bytes=const_bytes)
        msg = str(cm.exception)
        for w in words:
            self.assertIn(w, msg)

    def test_parse_all_forms(self):
        src = (
            "struct Pair size 16 align 8 [a : U64 @ 0, b : U32 @ 8]\n"
            "memory (x : U32 @ x0) returns U64 @ x0 variables "
            "rw count : U64, rw last : U32, ro limit : I32, rw st : Pair, "
            "rw table : U32 length 8, rw n = count.0 : U64, ro m2 = dup@0x60494240 : U16"
        )
        m = parse(src)
        self.assertEqual([t.name for t in m.variables], ["count", "last", "limit", "st", "table", "n", "m2"])
        count, last, limit, st, table, n, m2 = m.variables
        self.assertTrue(count.var and count.writes and count.var_scalar and count.size == 8 and count.var_symbol == "count")
        self.assertTrue(last.writes and last.var_scalar and last.size == 4)
        self.assertTrue(not limit.writes and limit.var_scalar and limit.size == 4)
        self.assertTrue(st.writes and st.struct.name == "Pair" and not st.var_scalar)
        self.assertTrue(table.writes and not table.var_scalar and table.struct is None and table.size == 4 and table.length == (8,))
        self.assertEqual((n.var_symbol, n.var_addr), ("count.0", None))
        self.assertEqual((m2.var_symbol, m2.var_addr, m2.writes), ("dup", 0x60494240, False))

    def test_no_arguments_at_all(self):
        m = parse("memory returns U64 @ x0 variables ro count : U64")
        self.assertEqual((m.structs, m.arrays, m.numbers), ([], [], []))
        self.assertEqual(len(m.variables), 1)
        self.assertEqual(m.variables[0].name, "count")

    def test_with_constants_and_requires_and_stack(self):
        src = (
            "memory (kind : U32 @ x0) returns U32 @ x0 stack 16 "
            "constants price : U16 length 4 "
            "variables rw seen : U64 requires m.seen < 100#64"
        )
        m = parse(src)
        self.assertEqual(m.stack, 16)
        self.assertEqual([c.name for c in m.constants], ["price"])
        self.assertEqual([v.name for v in m.variables], ["seen"])
        self.assertIn("m.seen", m.requires)

    def test_refuse_unknown_type(self):
        self.refused_parse("memory returns U64 @ x0 variables rw x : Foo", "unknown type", "Foo")
        self.refused_parse("memory returns U64 @ x0 variables rw x : U128", "unknown type", "U128")
        self.refused_parse("memory returns U64 @ x0 variables rw x : Foo length 4", "unknown type", "Foo")
        self.refused_parse(
            "struct Pair size 16 align 8 [a : U64 @ 0, b : U32 @ 8]\n"
            "memory returns U64 @ x0 variables rw x : Pair length 4",
            "array of struct Pair is not supported",
        )
        self.refused_parse("memory returns U64 @ x0 variables rw x : U32 length 0", "positive integer")

    def test_refuse_duplicate_names(self):
        self.refused_parse("memory returns U64 @ x0 variables rw count : U64, ro count : U64", "named twice")
        self.refused_parse("memory returns U64 @ x0 variables rw a = count : U64, rw b = count : U64", "named twice")
        self.refused_parse("memory (x : U32 @ x0) returns U64 @ x0 variables rw x : U64", "taken")
        self.refused_parse(
            "memory (kind : U32 @ x0) returns U32 @ x0 constants price : U16 length 4 variables ro price : U16 length 4",
            "taken",
        )

    def test_refuse_incompatible_features(self):
        self.refused_parse(
            "memory (x : U32 @ x0) returns U64 @ x0 stack 32 calls helper variables rw count : U64",
            "`variables` together with `calls`",
        )
        self.refused_parse(
            "memory (x : U32 @ x0) returns U64 @ x0 stack 32 assumes helper variables rw count : U64",
            "`variables` together with `assumes`",
        )
        self.refused_parse(
            "struct Box size 8 align 8 [p : U64 @ 0]\n"
            "memory (b : rwStruct Box @ x0) (d : rwArray U64 @ x1 length 4) returns void position b.p in d variables rw count : U64",
            "`variables` together with `position`",
        )
        with self.assertRaises(SystemExit) as cm:
            w = memory.Writer("f", parse("memory returns void variables ro count : U64"), "memory returns void variables ro count : U64", memory.RULES)
            w.var_places = {"count": ("count", 0x60494200, 8, False)}
            w.text()
        self.assertIn("nothing to prove", str(cm.exception))

    def test_refuse_bad_syntax(self):
        self.refused_parse("memory returns U64 @ x0 variables count : U64", "cannot read")
        self.refused_parse("memory returns U64 @ x0 variables ", "after the arguments")
        self.refused_parse("memory returns U64 @ x0 variables rw count : U64, ", "empty entry")
        self.refused_parse("memory returns U64 @ x0 variables requires True", "after the arguments")

    def test_elf_valid_and_wrong_size(self):
        elf = make_elf(symbols=[
            ("count", variables.STT_OBJECT, 6, 0x60494200, 8),
            ("last", variables.STT_OBJECT, 6, 0x60494208, 4),
        ])
        places = check_from_file("memory (x : U32 @ x0) returns U64 @ x0 variables rw count : U64, rw last : U32", elf)
        self.assertEqual(places["count"], ("count", 0x60494200, 8, True))
        self.assertEqual(places["last"], ("last", 0x60494208, 4, True))
        # Wrong size: 4 bytes in ELF, U64 (8 bytes) in description
        self.refused_elf(
            "memory (x : U32 @ x0) returns U64 @ x0 variables rw count : U64, rw last : U64",
            elf,
            "4 bytes in the program file",
            "8 bytes",
        )

    def test_elf_refuse_tls(self):
        elf_stt = make_elf(symbols=[("err", variables.STT_TLS, 7, 0x60494200, 4)])
        self.refused_elf("memory returns U32 @ x0 variables rw err : U32", elf_stt, "thread-local")
        elf_sec = make_elf(symbols=[("err2", variables.STT_OBJECT, 7, 0x60494200, 4)])
        self.refused_elf("memory returns U32 @ x0 variables rw err2 : U32", elf_sec, "thread-local")

    def test_elf_refuse_overlap_with_constant_table(self):
        elf = make_elf(symbols=[("price", variables.STT_OBJECT, 2, 0x60412000, 8)])
        const_bytes = {"tbl": (0x60412000, bytes(8))}
        self.refused_elf(
            "memory (kind : U32 @ x0) returns U16 @ x0 constants tbl = 0x60412000 : U16 length 4 variables ro pr = price : U16 length 4",
            elf,
            "overlaps constant tbl",
            const_bytes=const_bytes,
        )

    def test_elf_refuse_pie_et_dyn(self):
        elf = make_elf(e_type=3, symbols=[("count", variables.STT_OBJECT, 6, 0x60494200, 8)])
        self.refused_elf("memory returns U64 @ x0 variables rw count : U64", elf, "ET_DYN")

    def test_elf_refuse_rw_in_rodata(self):
        elf = make_elf(symbols=[("val", variables.STT_OBJECT, 2, 0x60412000, 4)])
        self.refused_elf("memory returns U32 @ x0 variables rw val : U32", elf, ".rodata", "read-only")
        # But ro in .rodata is accepted:
        places = check_from_file("memory returns U32 @ x0 variables ro val : U32", elf)
        self.assertEqual(places["val"], ("val", 0x60412000, 4, False))

    def test_elf_refuse_duplicate_symbol_via_address(self):
        elf = make_elf(symbols=[("count", variables.STT_OBJECT, 6, 0x60494200, 8)])
        self.refused_elf(
            "memory returns U64 @ x0 variables rw a = count : U64, rw b = count@0x60494200 : U64",
            elf,
            "named twice",
        )

    def test_elf_disambiguate_duplicate_symbol_in_file(self):
        elf = make_elf(symbols=[
            ("count", variables.STT_OBJECT, 6, 0x60494200, 8),
            ("count", variables.STT_OBJECT, 6, 0x60494210, 8),
        ])
        self.refused_elf("memory returns U64 @ x0 variables rw count : U64", elf, "2 symbols named count")
        places = check_from_file("memory returns U64 @ x0 variables rw n = count@0x60494210 : U64", elf)
        self.assertEqual(places["n"], ("count", 0x60494210, 8, True))


class EmissionAndCheckTests(unittest.TestCase):
    def _write_memory_text(self, name, source, var_places, const_bytes=None):
        m = memory.read(source)
        w = memory.Writer(name, m, source, memory.RULES)
        w.var_places = var_places
        w.bytes = const_bytes or {}
        return w, w.text()

    def test_emit_memory_and_compared_roundtrip(self):
        src = "memory (x : U32 @ x0) returns U64 @ x0 variables rw count : U64, rw last : U32"
        w, text = self._write_memory_text("tick", src, {
            "count": ("count", 0x60494200, 8, True),
            "last": ("last", 0x60494208, 4, True),
        })
        self.assertIn("WorksVars false 0#64 [] [count_, last_]", text)
        self.assertIn('def count_ : Variable := ⟨"count", 0x60494200, 8, [⟨0, 8, 1, []⟩], true⟩', text)
        self.assertIn('def last_ : Variable := ⟨"last", 0x60494208, 4, [⟨0, 4, 1, []⟩], true⟩', text)
        self.assertNotIn("sorry", text)
        # compared accepts unaltered text:
        lines, _ = memory.compared("tick", text)
        self.assertTrue(lines)
        # hand-editing head (e.g. changing true to false or editing Claim) is refused by compared:
        for edited in [
            text.replace("true⟩", "false⟩", 1),
            text.replace("def allowed", "def allowed -- edited"),
            text.replace("8, [⟨0, 8, 1, []⟩]", "16, [⟨0, 8, 1, []⟩]"),
        ]:
            with self.assertRaises(SystemExit) as cm:
                memory.compared("tick", edited)
            self.assertIn("not what `memory` writes", str(cm.exception))

    def test_same_variables_checks(self):
        elf = make_elf(symbols=[
            ("count", variables.STT_OBJECT, 6, 0x60494200, 8),
            ("last", variables.STT_OBJECT, 6, 0x60494208, 4),
        ])
        src = "memory (x : U32 @ x0) returns U64 @ x0 variables rw count : U64, rw last : U32"
        _, text = self._write_memory_text("tick", src, {
            "count": ("count", 0x60494200, 8, True),
            "last": ("last", 0x60494208, 4, True),
        })
        with tempfile.TemporaryDirectory() as d:
            p = pathlib.Path(d) / "OpenDoor" / "tick" / "Memory.lean"
            p.parent.mkdir(parents=True)
            p.write_text(text, encoding="utf-8")
            found_ok = variables.read(elf, [("count", None, None), ("last", None, None)])
            # Exact match succeeds:
            memory_variables.same_variables(elf, [p], "tick", found_ok)
            # Without --variable: refused
            with self.assertRaises(SystemExit) as cm:
                memory_variables.same_variables(elf, [p], "tick", [])
            self.assertIn("--variable gives 0", str(cm.exception))
            # One variable too few: refused
            with self.assertRaises(SystemExit) as cm:
                memory_variables.same_variables(elf, [p], "tick", found_ok[:1])
            self.assertIn("--variable gives 1", str(cm.exception))
            # Wrong order: refused
            with self.assertRaises(SystemExit) as cm:
                memory_variables.same_variables(elf, [p], "tick", [found_ok[1], found_ok[0]])
            self.assertIn("same order", str(cm.exception))
            # Address tampered in Memory.lean: refused
            p.write_text(text.replace("0x60494200", "0x60494240"), encoding="utf-8")
            with self.assertRaises(SystemExit) as cm:
                memory_variables.same_variables(elf, [p], "tick", found_ok)
            self.assertIn("0x60494240", str(cm.exception))

    def test_same_variables_reads_the_description(self):
        # The description says something else than the statement. `compared` refuses that before; here each check of `same_variables` stands alone.
        elf = make_elf(symbols=[("count", variables.STT_OBJECT, 6, 0x60494200, 8), ("other", variables.STT_OBJECT, 6, 0x60494210, 8)])
        src = "memory returns U64 @ x0 variables rw count : U64"
        _, text = self._write_memory_text("tick", src, {"count": ("count", 0x60494200, 8, True)})
        with tempfile.TemporaryDirectory() as d:
            p = pathlib.Path(d) / "OpenDoor" / "tick" / "Memory.lean"
            p.parent.mkdir(parents=True)
            found = variables.read(elf, [("count", None, None)])
            for said, why in [
                ("rw count = other : U64", "the statement uses count"),
                ("rw count@0x60494210 : U64", "the description says that count stands at 0x60494210"),
                ("ro count : U64", "is ro, and the statement uses true"),
                ("rw count : U32", "gives 4 bytes"),
            ]:
                p.write_text(text.replace("rw count : U64", said, 1), encoding="utf-8")
                with self.subTest(said=said), self.assertRaisesRegex(SystemExit, why):
                    memory_variables.same_variables(elf, [p], "tick", found)
            p.write_text(" " + text, encoding="utf-8")
            with self.assertRaisesRegex(SystemExit, "does not begin with a description"):
                memory_variables.same_variables(elf, [p], "tick", found)

    def test_refuses_a_place_or_a_type_that_is_none(self):
        for src in ("memory returns U64 @ x0 variables rw count@010 : U64", "memory returns U64 @ x0 variables rw a : U32 length \u0663",
                    "memory (x : U33 @ x0) returns U64 @ x0 variables rw count : U64", "memory returns U65 @ x0 variables rw count : U64"):
            with self.subTest(src=src), self.assertRaises(SystemExit):
                memory.read(src)

    def test_emit_example_dispatches_for_variables(self):
        src = "memory returns U64 @ x0 variables ro count : U64"
        w, _ = self._write_memory_text("get", src, {"count": ("count", 0x60494200, 8, False)})

        class FakeFn:
            pc = 0x60401000
            words = [0xD65F03C0]

        ex = memory_example.write(w, FakeFn(), {})
        self.assertIn("CertifiedVars false 0#64 [] [count_]", ex)
        self.assertIn("SatisfiableVars false 0#64 [] [count_]", ex)
        self.assertIn("theorem Example.runs", ex)
        self.assertNotIn("sorry", ex)


if __name__ == "__main__":
    unittest.main()
