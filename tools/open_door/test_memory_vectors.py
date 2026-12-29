# SPDX-License-Identifier: Apache-2.0
"""`memory --elf` for functions in which vector registers only carry bytes: what is written, and each refusal."""
import pathlib
import subprocess
import sys
import tempfile
import unittest

from tools.open_door import memory, memory_vectors, vectors
from tools.open_door.test_memory import RET, laid

FOUR = "struct Four size 32 align 8 [a : U64 @ 0, b : U64 @ 8, c : U64 @ 16, d : U64 @ 24]\n"
COPY = FOUR + "memory (to : rwStruct Four @ x0) (src : roStruct Four @ x1) returns void"
SLOTS = "struct Slots size 16 align 16 [ninth : U64 @ 0, tenth : U64 @ 8]\n" + FOUR + "memory (args : roStruct Slots @ sp) (to : rwStruct Four @ x0) (src : roStruct Four @ x1) returns void"
PICKED = FOUR + "memory (tab : roArray U64 @ x1 length 3) (idx : U64 @ x2) (cell : roStruct Four @ tab[idx]) returns U64 @ x0 requires idx.toNat < 3"
LDR_Q0, STR_Q0 = 0x3DC00020, 0x3D800000          # ldr q0, [x1]; str q0, [x0]
LDP_Q, STP_Q = 0xAD400420, 0xAD000400           # ldp q0, q1, [x1]; stp q0, q1, [x0]
LDR_D0, STR_D0 = 0xFD400020, 0xFD000000
LDP_S, STP_S = 0x2D400420, 0x2D000400
MOVI_0, STP_Q00 = 0x4F000400, 0xAD000000


def written(words, source=COPY, cuts=(), example=False):
    with tempfile.TemporaryDirectory() as d:
        elf = pathlib.Path(d) / "elf"
        elf.write_bytes(laid({"f": tuple(words)}))
        m = memory.read(source)
        w = memory.Writer("f", m, source, memory.RULES)
        w.vector = True
        return w.text(memory_vectors.maker(elf, "f", list(cuts)))


def theorem(text, name):
    return text.split(f"theorem {name} ")[1].split(" := by\n")[0]


class MemoryVectorTests(unittest.TestCase):
    def refused(self, words, reason, source=COPY):
        with self.assertRaises((memory_vectors.Gap, SystemExit)) as stop:
            written(words, source)
        self.assertIn(reason, str(stop.exception))

    def test_copy_of_four_fields(self):
        text = written((LDP_Q, STP_Q, RET))
        self.assertIn("  WorksVector code [] blocks arrays [] [] false 18 (.void) [] allowed", text)
        self.assertNotIn("  Works code", text)
        self.assertIn("the library's `WorksVector`, because the function uses vector registers.", text.split("import")[0])
        self.assertIn("(next : From1 plan E s m0 r m (Bits.pair m.src.a m.src.b : BitVec 128) (Bits.pair m.src.c m.src.d : BitVec 128))", theorem(text, "vec0"))
        self.assertIn("m with to := { m.to with a := q0.extractLsb' 0 64, b := q0.extractLsb' 64 64, c := q1.extractLsb' 0 64, d := q1.extractLsb' 64 64 } }", theorem(text, "vec1"))
        self.assertTrue(theorem(text, "vec1").endswith("From1 plan E s m0 r m q0 q1"))
        self.assertIn("(Simd.Enabled w ∧ Simd.Frame (Simd.bank s) (Simd.bank w))", text)
        self.assertNotIn("Recorded plan", text)
        memory.compared("f", text)

    def test_the_second_register_of_a_load_does_not_hide_the_first(self):
        text = written((LDP_Q, STP_Q, RET))
        self.assertIn("have hq0' : Simd.read (Simd.bank u') 0 = (Bits.pair m.src.a m.src.b : BitVec 128) := by rw [bank', Simd.read_other _ (by decide), Simd.read_put]", text)
        self.assertIn("have hq1' : Simd.read (Simd.bank u') 1 = (Bits.pair m.src.c m.src.d : BitVec 128) := by rw [bank', Simd.read_put]", text)

    def test_a_short_load_clears_the_rest(self):
        """ldr d0, then str q0: the upper 8 bytes are 0, not what the register held before."""
        text = written((LDR_D0, STR_Q0, RET))
        self.assertIn("(next : From1 plan E s m0 r m (Bits.pair m.src.a 0#64 : BitVec 128))", theorem(text, "vec0"))
        self.assertIn("a := q0.extractLsb' 0 64, b := q0.extractLsb' 64 64 }", theorem(text, "vec1"))

    def test_a_short_store_leaves_the_rest(self):
        text = written((LDR_Q0, STR_D0, RET))
        self.assertIn("{ m with to := { m.to with a := q0.extractLsb' 0 64 } }", theorem(text, "vec1"))
        self.assertIn("(Bits.again _ (by decide)) (Updated.miss", text)

    def test_four_fields_in_one_register(self):
        small = ("struct Four size 16 align 4 [a : U32 @ 0, b : U32 @ 4, c : U32 @ 8, d : U32 @ 12]\n"
                 "memory (to : rwStruct Four @ x0) (src : roStruct Four @ x1) returns void")
        text = written((LDR_Q0, STR_Q0, RET), small)
        self.assertIn("(Bits.pair (Bits.pair (Bits.pair m.src.a m.src.b : BitVec 64) m.src.c : BitVec 96) m.src.d : BitVec 128)", theorem(text, "vec0"))
        self.assertIn("a := q0.extractLsb' 0 32, b := q0.extractLsb' 32 32, c := q0.extractLsb' 64 32, d := q0.extractLsb' 96 32", theorem(text, "vec1"))
        text = written((LDP_S, STP_S, RET), small)
        self.assertIn("m with to := { m.to with a := q0.extractLsb' 0 32, b := q1.extractLsb' 0 32 } }", theorem(text, "vec1"))

    def test_a_constant(self):
        text = written((MOVI_0, STP_Q00, RET), FOUR + "memory (q : rwStruct Four @ x0) returns void")
        self.assertIn("(next : From1 plan E s m0 r m 0x0#128)", theorem(text, "vec0"))
        self.assertIn("a := q0.extractLsb' 0 64, b := q0.extractLsb' 64 64, c := q0.extractLsb' 0 64, d := q0.extractLsb' 64 64", theorem(text, "vec1"))

    def test_ordinary_instructions_between(self):
        """add x1, x1, #16; ldur q0, [x1, #-16]; ldr x3, [x1]; str x3, [x0, #16]; str q0, [x0]; ret"""
        text = written((0x91004021, 0x3CDF0020, 0xF9400023, 0xF9000803, STR_Q0, RET))
        self.assertIn("(next : From1 plan E s m0 r m)", theorem(text, "way0"))
        self.assertIn("From2 plan E s m0 r m q0", theorem(text, "way1"))
        self.assertIn("m with to := { m.to with c := m.src.c } } q0)", theorem(text, "way1"))
        self.assertIn("t.g[1] = (srcBlock.base s + 16#64)", text)
        self.assertIn("have hq0' : Simd.read (Simd.bank u') 0 = q0 := by rw [same']; exact hq0", text)

    def test_a_result_in_an_ordinary_register(self):
        """ldr q0, [x1]; str q0, [x0]; ret: x0 is returned as it came."""
        text = written((LDR_Q0, STR_Q0, RET), COPY.replace("returns void", "(to_at : U64 @ x0) returns U64 @ x0"))
        self.assertIn("reg 64 out.g 0 = r.1", text)
        self.assertIn("From2 plan E s m0 r m", theorem(text, "way0"))
        self.assertIn("(result : r = ((toBlock.base s), ", theorem(text, "way0"))

    def test_the_fields_of_an_access(self):
        fields = [("a", 8, 0), ("b", 4, 8), ("c", 4, 16)]
        self.assertEqual(memory_vectors.hit(fields, 0, 8, 1), [[("a", 8, 0)]])
        self.assertEqual(memory_vectors.hit([("a", 8, 0), ("b", 8, 8)], 0, 8, 2), [[("a", 8, 0)], [("b", 8, 8)]])
        for offset, size, count, reason in ((0, 16, 1, "the bytes 12 to 15 belong to no field"), (0, 4, 1, "only a part of the field a"), (4, 8, 1, "only a part of the field a"),
                                            (12, 8, 1, "the bytes 12 to 15 belong to no field"), (16, 8, 1, "the bytes 20 to 23 belong to no field"), (24, 8, 1, "the bytes 24 to 31"),
                                            (-8, 8, 1, "the bytes -8 to -1")):
            with self.assertRaisesRegex(ValueError, reason):
                memory_vectors.hit(fields, offset, size, count)

    def test_refusals(self):
        self.refused((STR_D0, RET), "word 0 str d0 [memory]: it stores v0, and the function has not written v0")
        self.refused((LDR_Q0, STP_Q, RET), "it stores v1, and the function has not written v1")
        self.refused((0x3DC00028, 0x3D800008, RET), "word 0 ldr q8 [memory]: it writes v8. The lower half of v8 to v15 belongs to the caller")
        self.refused((LDP_Q, 0x4EA18400, STP_Q, RET), "word 1 add v0.4s, v0.4s, v1.4s [memory]: this vector instruction calculates")
        self.refused((LDR_Q0, 0x3D800020, RET), "it writes into `src`, which the description gives as read-only")
        self.refused((0x3DC01020, STR_Q0, RET), "in struct Four the bytes 64 to 79 belong to no field")
        self.refused((0x3CC04020, STR_Q0, RET), "holds only a part of the field a")
        self.refused((LDR_Q0, STR_Q0, RET), "ldr q0 [memory]: `src` may be NULL", COPY.replace("roStruct Four @ x1", "roStruct Four @ x1 or null"))
        self.refused((LDR_Q0, STR_Q0, RET), "the function reads x1, but the memory line has no argument there", FOUR + "memory (to : rwStruct Four @ x0) returns void")
        self.refused((0x3DC00020, STR_Q0, RET), "for the elements of an array is not supported yet", FOUR + "memory (to : rwStruct Four @ x0) (a : roArray U64 @ x1 length 4) returns void")

    def test_refused_kinds_of_function(self):
        for more, what in ((" stack 16", "`stack`"), (" signed", "`signed`"), (" anywhere", "`anywhere`")):
            self.refused((LDR_Q0, STR_Q0, RET), "Not supported together with that yet: ", COPY + more)
            self.assertIn(what, memory_vectors.unsupported(memory.read(COPY + more)))
        for text, what in ((SLOTS, "arguments nine and later"), (PICKED, "a pointer picked from a table")):
            self.assertIn(what, memory_vectors.unsupported(memory.read(text)))
            self.refused((LDR_Q0, STR_Q0, RET), "Not supported together with that yet: " + what, text)
        self.refused((LDR_Q0, STR_Q0, RET), "outStruct and outArray", COPY.replace("(to : rwStruct", "(to : outStruct"))

    def test_a_register_must_be_written_on_every_way(self):
        """cbz x1, 2; ldr q0, [x1]; str q0, [x0]; ret"""
        self.refused((0xB4000041, LDR_Q0, STR_Q0, RET), "it stores v0, and the function has not written v0 on every way to here")

    def test_the_command(self):
        with tempfile.TemporaryDirectory() as folder:
            folder = pathlib.Path(folder)
            (folder / "m").write_text(COPY)
            (folder / "elf").write_bytes(laid({"f": (LDP_Q, STP_Q, RET)}))
            for more in ((), ("--example",)):
                done = subprocess.run([sys.executable, "-B", "-m", "tools.open_door.memory", "--elf", str(folder / "elf"), "--function", "f", "--memory", str(folder / "m"),
                                       "--out", str(folder / "out"), *more], cwd=pathlib.Path(__file__).resolve().parents[2], text=True, capture_output=True)
                self.assertEqual(done.returncode, 0, done.stderr)
                self.assertIn("theorem result : WorksVector code", done.stdout)
            self.assertNotIn("Traceback", done.stderr)
            example = (folder / "out/OpenDoor/f/Example.lean").read_text()
        for word in ("theorem Example.enabled : Simd.Enabled start", "CertifiedVector code", "SatisfiableVector code", "Simd.Enabled s → E.ret.toNat < 2^55"):
            self.assertIn(word, example)

    def test_a_caller_of_such_a_function_is_refused(self):
        with tempfile.TemporaryDirectory() as folder:
            elf = pathlib.Path(folder) / "elf"
            elf.write_bytes(laid({"f": (LDR_Q0, STR_Q0, RET), "g": (RET,)}))
            memory.no_vectors(elf, ["g"])
            with self.assertRaises(SystemExit) as stop:
                memory.no_vectors(elf, ["g", "f"])
        self.assertIn("calls f: it uses vector registers, first at instruction 0", str(stop.exception))

    def test_another_claim_in_the_file_is_noticed(self):
        """`check` compares the file with what the command writes. `Works` in the place of `WorksVector` is another file."""
        text = written((LDP_Q, STP_Q, RET))
        for old, new in (("  WorksVector code [] blocks", "  Works code [] blocks"), ("size 32 align 8", "size 40 align 8")):
            with self.assertRaises(SystemExit):
                memory.compared("f", text.replace(old, new))
        self.assertIn("WorksVector code", memory.compared("f", text)[1])


if __name__ == "__main__":
    unittest.main()
