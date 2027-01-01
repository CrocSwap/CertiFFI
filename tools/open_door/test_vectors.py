# SPDX-License-Identifier: Apache-2.0
"""Vector registers in the tools for proofs by hand. Python only, no Lean."""
import contextlib
import io
from pathlib import Path
import re
import tempfile
import unittest
from unittest import mock

from tools.open_door import check, listing, paths, vector_forms, vectors
from tools.open_door.test_open_door import program
from tools.walk_gen.encodings import decode

ROOT = Path(__file__).resolve().parents[2]
RET, ADD = 0xD65F03C0, 0x8B010000
# word: form, registers, base, offset, bytes; compared with GNU objdump
KNOWN = {
    0xAD400420: ("ldpV", ["q0", "q1"], 1, 0, 32),            # ldp q0, q1, [x1]
    0xAD000400: ("stpV", ["q0", "q1"], 0, 0, 32),            # stp q0, q1, [x0]
    0x6D7F27E8: ("ldpV", ["d8", "d9"], 31, -16, 16),         # ldp d8, d9, [sp, #-16]
    0x3DC00020: ("ldrU", ["q0"], 1, 0, 16),                  # ldr q0, [x1]
    0x3D800000: ("strU", ["q0"], 0, 0, 16),                  # str q0, [x0]
    0xFD400420: ("ldrU", ["d0"], 1, 8, 8),                   # ldr d0, [x1, #8]
    0x3D400420: ("ldrU", ["b0"], 1, 1, 1),                   # ldr b0, [x1, #1]
    0x3CDF0020: ("ldur", ["q0"], 1, -16, 16),                # ldur q0, [x1, #-16]
    0xBC001000: ("stur", ["s0"], 0, 1, 4),                   # stur s0, [x0, #1]
}
# The same for those that move the base: the last number is by how much, the offset is that of the access.
MOVED = {
    0x3CC10420: ("ldrPost", ["q0"], 1, 0, 16, 16),           # ldr q0, [x1], #16
    0x3C9F0420: ("strPost", ["q0"], 1, 0, 16, -16),          # str q0, [x1], #-16
    0xFC408C20: ("ldrPre", ["d0"], 1, 8, 8, 8),              # ldr d0, [x1, #8]!
    0xFC1F0FE8: ("strPre", ["d8"], 31, -16, 8, -16),         # str d8, [sp, #-16]!
    0xACC10420: ("ldpPost", ["q0", "q1"], 1, 0, 32, 32),     # ldp q0, q1, [x1], #32
    0xACBF0400: ("stpPost", ["q0", "q1"], 0, 0, 32, -32),    # stp q0, q1, [x0], #-32
    0xADC10420: ("ldpPre", ["q0", "q1"], 1, 32, 32, 32),     # ldp q0, q1, [x1, #32]!
    0x6DBF27E8: ("stpPre", ["d8", "d9"], 31, -16, 16, -16),  # stp d8, d9, [sp, #-16]!
}
INDEXED = {
    0x3CE26820: ("ldrReg", ["q0"], 1, 2, 16),                # ldr q0, [x1, x2]
    0xBC667A20: ("ldrReg", ["s0"], 17, 6, 4),                # ldr s0, [x17, x6, lsl #2]
    0x3CB24920: ("strReg", ["q0"], 9, 18, 16),               # str q0, [x9, w18, uxtw]
}
# Forms on registers only: a word, the step, what stands before the place of the instruction, and how many checks follow. Lean has compiled these calls.
CALLS = """
    0x4e205820 cnt ⟨1, 0, 1, 0⟩ 3
    0x6ea04820 clz ⟨1, 2, 1, 0⟩ 3
    0x6ea02820 uaddlp ⟨1, 2, 1, 0⟩ 3
    0x4ea0b820 absVec ⟨1, 2, 1, 0⟩ 3
    0x4eb0a820 smaxv ⟨1, 2, 1, 0⟩ 3
    0x4eb1a820 sminv ⟨1, 2, 1, 0⟩ 3
    0x6eb03820 uaddlv ⟨1, 2, 1, 0⟩ 3
    0x4eb03820 saddlv ⟨1, 2, 1, 0⟩ 3
    0x6ea24420 ushl ⟨1, 2, 2, 1, 0⟩ 3
    0x4ea24420 sshl ⟨1, 2, 2, 1, 0⟩ 3
    0x4ea29c20 mulVec ⟨1, 2, 2, 1, 0⟩ 3
    0x4ea29420 mla ⟨1, 2, 2, 1, 0⟩ 3
    0x6ea29420 mls ⟨1, 2, 2, 1, 0⟩ 3
    0x6ea2c020 umull ⟨1, 2, 2, 1, 0⟩ 3
    0x4ea2c020 smull ⟨1, 2, 2, 1, 0⟩ 3
    0x6ea28020 umlal ⟨1, 2, 2, 1, 0⟩ 3
    0x4ea28020 smlal ⟨1, 2, 2, 1, 0⟩ 3
    0x6ea2a420 umaxp ⟨1, 2, 2, 1, 0⟩ 3
    0x6ea2ac20 uminp ⟨1, 2, 2, 1, 0⟩ 3
    0x4ea2a420 smaxp ⟨1, 2, 2, 1, 0⟩ 3
    0x4ea2ac20 sminp ⟨1, 2, 2, 1, 0⟩ 3
    0x4fa28820 mulElt ⟨1, 2, 1, 0, 2, 1, 1, 0⟩ 3
    0x6fa20820 mlaElt ⟨1, 2, 1, 0, 2, 1, 1, 0⟩ 3
    0x6fa24820 mlsElt ⟨1, 2, 1, 0, 2, 1, 1, 0⟩ 3
    0x6fa2a820 umullElt ⟨1, 2, 1, 0, 2, 1, 1, 0⟩ 3
    0x4fa2a820 smullElt ⟨1, 2, 1, 0, 2, 1, 1, 0⟩ 3
    0x6fa22820 umlalElt ⟨1, 2, 1, 0, 2, 1, 1, 0⟩ 3
    0x4fa22820 smlalElt ⟨1, 2, 1, 0, 2, 1, 1, 0⟩ 3
    0x5ee0b820 absD ⟨3, 1, 0⟩ 3
    0x7ee24420 ushlD ⟨3, 2, 1, 0⟩ 3
    0x5ee24420 sshlD ⟨3, 2, 1, 0⟩ 3
    0x0e212820 xtn ⟨0, 0, 1, 0⟩ 3
    0x0e221020 saddw ⟨0, 0, 2, 1, 0⟩ 3
    0x1e604020 fmov .double 0 1 2
    0x1e6e1000 fmovImm .double 112 0 2
    0x2e220020 uaddl ⟨0, 0, 2, 1, 0⟩ 3
    0x2f0aa420 ushll ⟨0, 1, 2, 1, 0⟩ CHECK 3
    0x4e032c00 smov ⟨1, 3, 0, 0⟩ 3
    0x4e0363e0 tbl ⟨1, 3, 3, 31, 0⟩ 2
    0x4e080c20 dupGeneral ⟨1, 8, 1, 0⟩ 3
    0x4e180400 dupVector ⟨1, 24, 0, 0⟩ 3
    0x4e181c20 insGeneral ⟨24, 1, 0⟩ 3
    0x4e183c00 umov ⟨1, 24, 0, 0⟩ 3
    0x4e201800 rev16 ⟨1, 0, 0, 0⟩ 3
    0x4e211c40 and ⟨1, 1, 2, 0⟩ 2
    0x4e220020 saddl ⟨1, 0, 2, 1, 0⟩ 3
    0x4e611c40 bicReg ⟨1, 1, 2, 0⟩ 2
    0x4e801800 uzp1 ⟨1, 2, 0, 0, 0⟩ 3
    0x4e802800 trn1 ⟨1, 2, 0, 0, 0⟩ 3
    0x4e803800 zip1 ⟨1, 2, 0, 0, 0⟩ 3
    0x4e805800 uzp2 ⟨1, 2, 0, 0, 0⟩ 3
    0x4e806800 trn2 ⟨1, 2, 0, 0, 0⟩ 3
    0x4e807800 zip2 ⟨1, 2, 0, 0, 0⟩ 3
    0x4ea00800 rev64 ⟨1, 2, 0, 0⟩ 3
    0x4ea08800 cmgtZero ⟨1, 2, 0, 0⟩ 3
    0x4ea09800 cmeqZero ⟨1, 2, 0, 0⟩ 3
    0x4ea0a800 cmltZero ⟨1, 2, 0, 0⟩ 3
    0x4ea0bc00 addp ⟨1, 2, 0, 0, 0⟩ 3
    0x4ea11c40 orrReg ⟨1, 1, 2, 0⟩ 2
    0x4ea13400 cmgtReg ⟨1, 2, 1, 0, 0⟩ 3
    0x4ea13c00 cmgeReg ⟨1, 2, 1, 0, 0⟩ 3
    0x4ea16400 smaxVector ⟨1, 2, 1, 0, 0⟩ 3
    0x4ea16c00 sminVector ⟨1, 2, 1, 0, 0⟩ 3
    0x4ea18c00 cmtst ⟨1, 2, 1, 0, 0⟩ 3
    0x4eb1b820 addv ⟨1, 2, 1, 0⟩ 3
    0x4ee11c40 orn ⟨1, 1, 2, 0⟩ 2
    0x4f001420 orrImm ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0⟩ CHECK 2
    0x4f0aa420 sshll ⟨1, 1, 2, 1, 0⟩ CHECK 3
    0x4f0d8420 shrn ⟨1, 1, 5, 1, 0⟩ CHECK 3
    0x4f235400 shlVector ⟨1, 4, 3, 0, 0⟩ CHECK 3
    0x4f3d1420 ssraVector ⟨1, 7, 5, 1, 0⟩ CHECK 3
    0x4f3f0400 sshrVector ⟨1, 7, 7, 0, 0⟩ CHECK 3
    0x5e180400 dupScalar ⟨24, 0, 0⟩ 3
    0x5ee08800 cmgtZeroScalar ⟨3, 0, 0⟩ 3
    0x5ee09800 cmeqZeroScalar ⟨3, 0, 0⟩ 3
    0x5ee0a800 cmltZeroScalar ⟨3, 0, 0⟩ 3
    0x5ee13400 cmgtRegScalar ⟨3, 1, 0, 0⟩ 3
    0x5ee13c00 cmgeRegScalar ⟨3, 1, 0, 0⟩ 3
    0x5ee18c00 cmtstScalar ⟨3, 1, 0, 0⟩ 3
    0x5ef1b820 addpD ⟨3, 1, 0⟩ 3
    0x5f435420 shlScalar ⟨8, 3, 1, 0⟩ 3
    0x5f7d0420 sshrScalar ⟨15, 5, 1, 0⟩ 3
    0x5f7d1420 ssraScalar ⟨15, 5, 1, 0⟩ 3
    0x6e002000 ext ⟨1, 0, 4, 0, 0⟩ 3
    0x6e131c00 insVector ⟨19, 3, 0, 0⟩ 3
    0x6e205840 not ⟨1, 2, 0⟩ 2
    0x6e211c00 eor ⟨1, 1, 0, 0⟩ 2
    0x6e221020 uaddw ⟨1, 0, 2, 1, 0⟩ 3
    0x6e600800 rev32 ⟨1, 1, 0, 0⟩ 3
    0x6e611c40 bsl ⟨1, 1, 2, 0⟩ 2
    0x6ea08800 cmgeZero ⟨1, 2, 0, 0⟩ 3
    0x6ea09800 cmleZero ⟨1, 2, 0, 0⟩ 3
    0x6ea0b800 neg ⟨1, 2, 0, 0⟩ 3
    0x6ea11c40 bit ⟨1, 1, 2, 0⟩ 2
    0x6ea13400 cmhi ⟨1, 2, 1, 0, 0⟩ 3
    0x6ea13c00 cmhs ⟨1, 2, 1, 0, 0⟩ 3
    0x6ea16400 umaxVector ⟨1, 2, 1, 0, 0⟩ 3
    0x6ea16c00 uminVector ⟨1, 2, 1, 0, 0⟩ 3
    0x6ea18400 sub ⟨1, 2, 1, 0, 0⟩ 3
    0x6ea18c00 cmeqReg ⟨1, 2, 1, 0, 0⟩ 3
    0x6eb0a800 umaxv ⟨1, 2, 0, 0⟩ 3
    0x6eb1a800 uminv ⟨1, 2, 0, 0⟩ 3
    0x6ee11c40 bif ⟨1, 1, 2, 0⟩ 2
    0x6f000421 mvni ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1⟩ CHECK 2
    0x6f001420 bicImm ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0⟩ 2
    0x6f00d420 mvniMsl ⟨1, 0, 0, 0, 6, 0, 0, 0, 0, 1, 0⟩ 2
    0x6f3d1420 usraVector ⟨1, 7, 5, 1, 0⟩ CHECK 3
    0x6f3f0400 ushrVector ⟨1, 7, 7, 0, 0⟩ CHECK 3
    0x7ee08800 cmgeZeroScalar ⟨3, 0, 0⟩ 3
    0x7ee09800 cmleZeroScalar ⟨3, 0, 0⟩ 3
    0x7ee0b820 negD ⟨3, 1, 0⟩ 3
    0x7ee13400 cmhiScalar ⟨3, 1, 0, 0⟩ 3
    0x7ee13c00 cmhsScalar ⟨3, 1, 0, 0⟩ 3
    0x7ee18c00 cmeqRegScalar ⟨3, 1, 0, 0⟩ 3
    0x7ee28420 subD ⟨3, 2, 1, 0⟩ 3
    0x7f7d0420 ushrScalar ⟨15, 5, 1, 0⟩ 3
    0x7f7d1420 usraScalar ⟨15, 5, 1, 0⟩ 3
    0x9e660000 fmovGen .double false 0 0 2
"""
# MOVI: register, the lower 128 bits afterwards; compared with GNU objdump
CONSTANTS = {
    0x4F000400: (0, 0),                                                     # movi v0.4s, #0x0
    0x4F00643F: (31, 0x01000000010000000100000001000000),                   # movi v31.4s, #0x1, lsl #24
    0x0F00A421: (1, 0x0100010001000100),                                    # movi v1.4h, #0x1, lsl #8
    0x4F00D422: (2, 0x0001FFFF0001FFFF0001FFFF0001FFFF),                    # movi v2.4s, #0x1, msl #16
    0x4F07E7E3: (3, 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF),                    # movi v3.16b, #0xff
    0x2F00E424: (4, 0xFF),                                                  # movi d4, #0xff
}
# Near neighbours that must stay without a name: the other instructions with the fixed bits of MOVI, reserved sizes, LDP into one register twice, write-back, register offset, arithmetic.
OTHERS = {0x4E22D420: "fadd v0.4s, v1.4s, v2.4s", 0x4C40C020: "a reserved word beside ld1", 0x0EE18400: "reserved ADD 1d", 0x5EE18400: "add d0, d0, d1",
          0x7DC00020: "size 1 with the high bit", 0xED400420: "opc 3", 0xAD400020: "ldp q0, q0", 0xACC10020: "ldp q0, q0, [x1], #32",
          0x3CE20820: "reserved option", 0x2F00F400: "reserved constant", 0x1EE60020: "fmov w0, h1", 0x1EE04020: "fmov h0, h1", 0x0F03FE00: "fmov v0.4h, #1.0",
          0x2EE18400: "reserved SUB 1d", 0x7EA28420: "scalar SUB of 32 bits", 0x4EF1B820: "ADDV of 64 bits", 0x0EB1B820: "ADDV 2s", 0x2E004000: "EXT 8b from byte 8",
          0x0F435420: "SHL 1d", 0x5F235420: "scalar SHL of 32 bits", 0x0EE12820: "XTN from 128 bits", 0x0E080C20: "DUP 1d", 0x4E000C20: "DUP without a size",
          0x0E183C00: "UMOV w from D", 0x4E003000: "TBX's neighbour", 0x4E605820: "CNT of 16 bits", 0x6EE04820: "CLZ of 64 bits", 0x4EE29C20: "MUL of 64 bits", 0x0EE24420: "SSHL 1d",
          0x4F028020: "MUL by an element of 8 bits", 0x0EB03820: "SADDLV 2s", 0x2E214820: "UQXTN: it changes FPSR", 0x5E204420: "scalar SSHL of 8 bits"}


def described(*words):
    with tempfile.TemporaryDirectory() as folder:
        elf = Path(folder) / "p.elf"
        elf.write_bytes(program({"f": words}))
        return listing.describe(elf, "f")


class VectorTests(unittest.TestCase):
    def test_the_six_forms(self):
        for word, (form, names, base, offset, size) in KNOWN.items():
            row = vectors.decode(3, word)
            self.assertEqual((form, names, (base, size, (31,), offset, None), (4,)),
                             (row.form, vectors.registers(row), vectors.memory(row), row.targets), hex(word))
        self.assertEqual({k[0] for k in [*KNOWN.values(), *MOVED.values(), *INDEXED.values()]}, set(vectors.FORMS))

    def test_the_forms_that_move_the_base(self):
        for word, (form, names, base, offset, size, by) in MOVED.items():
            row = vectors.decode(3, word)
            self.assertEqual((form, names, (base, size, (31,), offset, by)), (row.form, vectors.registers(row), vectors.memory(row)), hex(word))
            self.assertEqual((form.startswith("st"), {base}, {base}), (vectors.is_store(row), *(f(row, vectors.memory(row)) for f in (vectors.Entry.reads, vectors.Entry.writes))))
            step = vectors.step(3, row)
            self.assertIn(f"  SimdRecord.{form[:3]}V{form[3:]} (sz := ", step)
            self.assertIn(f"(off := BitVec.ofInt 64 ({by}))", step)
            self.assertIn(f") true {base} (Simd.address x {base} + BitVec.ofInt 64 ({by})))) :=", step)
            self.assertEqual(form.endswith("Pre"), f"(span : SpanAt P (Simd.address x {base} + BitVec" in step)
        effects = described(0x3CC10420, RET)[0]["instructions"][0]
        self.assertEqual((["x1"], ["x1"], 16, 0), (effects["reads"], effects["writes"], effects["data"]["base_moves_by"], effects["data"]["offset"]))

    def test_a_register_as_offset(self):
        for word, (form, names, base, index, size) in INDEXED.items():
            row = vectors.decode(3, word)
            self.assertEqual((form, names, (base, size, (31,), None, None), {base, index}, set()),
                             (row.form, vectors.registers(row), vectors.memory(row), vectors.Entry.reads(row, vectors.memory(row)), vectors.Entry.writes(row, vectors.memory(row))))
        report, text = described(0xBC667A20, 0x3CB24920, RET)
        self.assertIn("| 0 => .vec (.ldrReg ⟨2, 0, 6, 3, 1, 17, 0⟩)\n  | 1 => .strVReg ⟨0, 1, 18, 2, 0, 9, 0⟩\n", text)
        self.assertEqual(("x6", None), (report["instructions"][0]["data"]["index"], report["instructions"][0]["data"]["offset"]))
        self.assertIn("Simd.ldrIndex x ⟨2, 0, 6, 3, 1, 17, 0⟩ .single", vectors.step(0, vectors.decode(0, 0xBC667A20)))

    def test_the_forms_on_registers_only(self):
        met = set()
        for line in CALLS.strip().splitlines():
            word, name, rest = line.split(None, 2)
            before, checks = rest.replace("CHECK", "(by decide +kernel)").rsplit(" ", 1)
            row = vectors.decode(3, int(word, 16))
            self.assertEqual(name, row.form, word)
            met.add(name)
            after, mine, proofs = vector_forms.call(row.form, row.fields)
            self.assertEqual((before, int(checks)), (mine, proofs.count("(by decide +kernel)")), word)
            self.assertEqual((None, False, f".plain {word}#32"), (vectors.memory(row), vectors.is_store(row), vectors.operand(row)))
            self.assertIn(f"(Simd.atSnap s ({after}))", vectors.step(3, row))
            with self.assertRaises(ValueError):          # The tool for certificates still refuses it.
                decode("f", 0, int(word, 16))
        self.assertEqual({*vector_forms.FORMS, *vector_forms.MOVES, "mvni", "mvniMsl", "orrImm", "bicImm"}, met)
        self.assertEqual(["fmovS", "fmovD"], [vectors.decode(0, w).form for w in (0x4F03F600, 0x6F03F600)])

    def test_general_registers(self):
        for word, reads, writes, names in ((0x4E080C20, {1}, set(), ["v0", "x1"]), (0x4E183C02, set(), {2}, ["x2", "v0"]), (0x9E660005, set(), {5}, ["x5", "v0"]),
                                           (0x9E670085, {4}, set(), ["v5", "x4"]), (0x4E183C1F, set(), set(), ["xzr", "v0"]),
                                           (0x4FB28820, set(), set(), ["v0", "v1", "v18"]), (0x4F728820, set(), set(), ["v0", "v1", "v2"]), (0x6EA18C40, set(), set(), ["v0", "v2", "v1"])):
            row = vectors.decode(0, word)
            self.assertEqual((reads, writes, names), (vectors.Entry.reads(row, None), vectors.Entry.writes(row, None), vectors.registers(row)), hex(word))
        self.assertEqual(["x2"], described(0x4E183C02, RET)[0]["instructions"][0]["writes"])

    def test_each_file_is_imported_once(self):
        text = self.written(0x6EA18C40, 0x4EA18C40, 0x3CC10420, 0xBC667A20, 0x4F000400, RET)[1]
        for name, times in (("SimdAdd", 1), ("SimdMoves", 1), ("SimdSteps", 1), ("StepCompare", 0), ("StepMoved", 0), ("StepIndexed", 0)):
            self.assertEqual(times, text.count(f"import CertiFFI.Card.Entry.CallSafety.{name}\n"), name)
        for word in (0x3CC10420, 0x3CE26820, 0x4F000400):       # a move of the pointer, a register as offset, MOVI
            self.assertEqual(word != 0x4F000400, "SimdAdd" in self.written(word, RET)[1], hex(word))
        through = (ROOT / "CertiFFI/Card/Entry/CallSafety/SimdAdd.lean").read_text()
        for form in (*vector_forms.FORMS, *vector_forms.MOVES, "mvni", "mvniMsl", "orrImm", "bicImm", "fmovS", "fmovD"):
            self.assertIn(f"public import CertiFFI.Card.Entry.CallSafety.{vector_forms.file(form)}\n", through)
        for name in ("StepMoved", "StepIndexed"):
            self.assertIn(f"public import CertiFFI.Card.Entry.CallSafety.{name}\n", through)

    def test_a_constant(self):
        for word, (register, value) in CONSTANTS.items():
            row = vectors.decode(3, word)
            self.assertEqual(("movi", [f"v{register}"], None, False, (4,), value),
                             (row.form, vectors.registers(row), vectors.memory(row), vectors.is_store(row), row.targets, vectors.constant(row.fields)), hex(word))
            with self.assertRaises(ValueError):          # The tool for certificates still refuses it.
                decode("f", 0, word)
        self.assertRegex((ROOT / "CertiFFI/Card/Entry/CallSafety/SimdMoves.lean").read_text(), r"(?m)^theorem movi ")
        report, text = described(0x4F000400, 0x3D800000, RET)
        self.assertIn("| 0 => .plain 0x4f000400#32\n", text)
        self.assertEqual([([], [], None), ("q0", 16)], [tuple(report["instructions"][0][k] for k in ("reads", "writes", "data")),
                         (report["instructions"][1]["data"]["registers"][0], report["instructions"][1]["data"]["bytes"])])
        self.assertEqual(["Memory.WorksVector"], [f["form"].split("Claim.")[1] for f in report["forms"] if f["fits"] != "no"])
        lines, text = self.written(ADD, 0x4F000400, 0x3D800000, RET)
        self.assertEqual("vector1: from 1 to 2, instruction 1 (movi v0)", lines[1])
        self.assertIn("(Simd.withLoad x 0 (0x0#128))) :=\n  SimdRecord.movi ⟨1, 0, ", text)
        self.assertEqual(1, text.count("import CertiFFI.Card.Entry.CallSafety.SimdMoves\n"))
        self.assertNotIn("SimdMoves", self.written(0x3DC00020, 0x3D800000, RET)[1])

    def test_vector_add(self):
        for q, size, arrangement in ((0, 0, "8b"), (1, 0, "16b"), (0, 1, "4h"), (1, 1, "8h"),
                                     (0, 2, "2s"), (1, 2, "4s"), (1, 3, "2d")):
            with self.subTest(arrangement=arrangement):
                word = 0x0E208400 | q << 30 | size << 22 | 31 << 16 | 7 << 5 | 13
                row = vectors.decode(2, word)
                self.assertEqual(("add", (q, size, 31, 7, 13), (3,)), (row.form, row.fields, row.targets))
                self.assertEqual([f"v{r}.{arrangement}" for r in (13, 7, 31)], vectors.registers(row))
                self.assertIsNone(vectors.memory(row))
                self.assertFalse(vectors.is_constant(row))
                self.assertFalse(vectors.is_store(row))
                self.assertEqual(f".plain 0x{word:08x}#32", vectors.operand(row))
                self.assertIn(f"SimdRecord.add ⟨{q}, {size}, 31, 7, 13⟩", vectors.step(2, row))
                self.assertIn("Simd.withLoad x 13 ", vectors.step(2, row))
                with self.assertRaises(ValueError):
                    decode("f", 2, word)

    def test_next4(self):
        words = (0x3DC00000, 0x4F000421, 0x4EA18400, 0x3D800000, RET)
        report, text = described(*words)
        self.assertIn("| 2 => .plain 0x4ea18400#32", text)
        self.assertEqual(([], [], None), tuple(report["instructions"][2][k] for k in ("reads", "writes", "data")))
        step = vectors.step(2, vectors.decode(2, words[2]))
        self.assertIn("Simd.withLoad x 0 (IsaWitness.Release.Export.TwoRunSimdSteps.addV x.v ⟨1, 2, 1, 0, 0⟩)", step)
        self.assertIn("SimdRecord.add ⟨1, 2, 1, 0, 0⟩", step)
        self.assertIn(step.strip(), self.written(*words)[1])
        self.assertEqual(1, self.written(*words)[1].count("import CertiFFI.Card.Entry.CallSafety.SimdAdd\n"))
        self.assertNotIn("SimdAdd", self.written(0x3DC00020, 0x3D800000, RET)[1])

    def test_everything_else_has_no_name(self):
        for word, what in OTHERS.items():
            self.assertIsNone(vectors.decode(0, word), what)
            self.assertIsNone(described(word, RET)[1], what)

    def test_no_word_is_both_an_ordinary_and_a_vector_instruction(self):
        for word in KNOWN:
            with self.assertRaises(ValueError):          # Also: the tool for certificates still refuses them.
                decode("f", 0, word)
        for word in (0xF9400020, 0xA9400420, 0xF8410020, ADD, RET):
            self.assertIsNone(vectors.decode(0, word))

    def test_the_library_has_the_names(self):
        text = (ROOT / "CertiFFI/Card/Walk/Listing.lean").read_text() + (ROOT / "CertiFFI/Card/Walk/VecOp.lean").read_text()
        library = ROOT / "CertiFFI/Card/Entry/CallSafety"
        theorems = "".join((library / f"{name}.lean").read_text() for name in ("SimdSteps", "StepMoved", "StepIndexed"))
        for form, (*_, made) in vectors.FORMS.items():
            self.assertRegex(text, rf"(?m)^  \| {re.search(r'[.]([a-zA-Z]+) {}', made)[1]} :")
            self.assertRegex(theorems, rf"(?m)^theorem {vectors.STEPS[form]} ")
        for form in (*vector_forms.FORMS, *vector_forms.MOVES, "mvni", "mvniMsl", "orrImm", "bicImm", "fmovS", "fmovD"):
            self.assertRegex((library / f"{vector_forms.file(form)}.lean").read_text(), rf"(?m)^theorem «?{form}»? ")

    def test_listing(self):
        report, text = described(0xAD400420, 0xAD000400, RET)
        self.assertIn("| 0 => .ldpV ⟨2, 0, 1, 1, 0⟩\n  | 1 => .stpV ⟨2, 0, 1, 0, 0⟩\n", text)
        self.assertIn("def width (_ : Nat) : Nat := 1\n", text)               # Claim.align gives 1 for a vector register.
        self.assertIn("| 0 => .vec (.ldrU ⟨0, 1, 0, 1, 0⟩)", described(0x3DC00020, 0x3D800000, RET)[1])
        self.assertEqual({"store": False, "base": "x1", "offset": 0, "index": None, "bytes": 32, "element": 16, "registers": ["q0", "q1"], "base_moves_by": None},
                         report["instructions"][0]["data"])
        self.assertEqual([], report["instructions"][0]["writes"])             # No ordinary register.

    def test_only_the_claim_for_vector_registers_fits(self):
        forms = {f["form"].split("Claim.")[1]: f for f in described(0xAD400420, 0xAD000400, RET)[0]["forms"]}
        self.assertEqual(["Memory.WorksVector"], [n for n, f in forms.items() if f["fits"] != "no"])
        self.assertIn("instruction 0 uses one", forms["Memory.Works"]["why"][0])
        said = " ".join(forms["Memory.WorksVector"]["must_check"])
        for part in ("may run vector instructions", "double, float, a vector or a struct made of these", "a caller of the function needs this claim text"):
            self.assertIn(part, said)
        self.assertNotIn("Memory.WorksVector", {f["form"].split("Claim.")[1] for f in described(ADD, RET)[0]["forms"]})

    def test_a_function_that_only_calculates_in_them(self):
        forms = {f["form"].split("Claim.")[1]: f["fits"] for f in described(0x9E670000, 0x2E214800, 0x9E660000, RET)[0]["forms"] or []}      # with UQXTN, which has no name
        self.assertNotEqual("possible", forms.get("Memory.WorksVector"))
        forms = {f["form"].split("Claim.")[1]: f["fits"] for f in described(0x9E670000, 0x0E31B800, 0x9E660000, RET)[0]["forms"]}            # fmov d0, x0; addv b0, v0.8b; fmov x0, d0
        self.assertEqual(["Memory.WorksVector"], [n for n, fits in forms.items() if fits != "no"])
        self.assertEqual("possible", forms["Memory.WorksVector"])

    def written(self, *words):
        with tempfile.TemporaryDirectory() as folder:
            elf = Path(folder) / "p.elf"
            elf.write_bytes(program({"f": words}))
            lines, target = paths.write(elf, "f", [], folder)
            return lines, target.read_text()

    def test_paths_writes_one_step_for_each(self):
        lines, text = self.written(*KNOWN, RET)
        self.assertEqual([f"vector{i}" for i in range(len(KNOWN))], [line.split(":")[0] for line in lines])      # No way with only the return.
        for i, (word, (form, *_)) in enumerate(KNOWN.items()):
            row = vectors.decode(i, word)
            self.assertIn(f"\n  | {i} => {vectors.operand(row)}\n", text)
            self.assertEqual(1, text.count(f"\nnamespace vector{i}\n"))
            self.assertIn(f"  SimdRecord.{form} (sz := ", vectors.step(i, row))
        self.assertNotIn(".vector ", text)
        self.assertEqual(1, text.count("theorem keeps :"))
        self.assertIn("(stack : stackOK x.core.sp 31)", vectors.step(0, vectors.decode(0, 0x6D7F27E8)))
        self.assertNotIn("stack :", vectors.step(0, vectors.decode(0, 0xAD400420)))

    def test_a_function_that_signs(self):
        """PACIASP is none of the words that `keepsVectors` accepts. So the theorem of an ordinary function would be false here, and Lean would refuse the file."""
        load = 0xAD400420
        plain, signs = self.written(load, RET)[1], self.written(0xD503233F, load, 0xD50323BF, RET)[1]
        for text, check, other, imported in ((plain, "keepsVectors", "keepsSigned", 0), (signs, "keepsSigned", "keepsVectors", 1)):
            self.assertEqual((1, 1, 0, imported), (text.count("theorem keeps :"), text.count(f"SimdRecord.{check} (listing.op i)"), text.count(f"SimdRecord.{other} (listing.op i)"),
                                                   text.count("public import CertiFFI.Card.Entry.CallSafety.SimdSigned\n")))
        end = "\npublic import x\nend OpenDoor.f.Steps.f\nend\n"
        self.assertNotIn("theorem keeps", paths.with_vectors(end, "f", [], True, frozenset({"pacibsp", "autibsp"})))

    def same_list(self, text, words):
        """The list of instructions and the alignments in Paths.lean are those of the listing, word for word. Else no proof can join the two files."""
        with tempfile.TemporaryDirectory() as folder:
            elf = Path(folder) / "p.elf"
            elf.write_bytes(program({"f": words}))
            code = check.written(elf, "f")[0]
        for part in ("ops", "listing", "width"):
            self.assertEqual(*(re.search(rf"^def {part} .*(?:\n  .*)*", t, re.M)[0] for t in (code, text)))

    def test_a_long_function_has_the_list_of_its_listing(self):
        load, last = 0xAD400420, 0x3DC00020                                     # ldp q0, q1, [x1]; ldr q0, [x1]
        for count in (126, 127, 128, 300):                                       # With RET 127 to 301 instructions; from 129 on it is a tree.
            words = [load, *[ADD] * (count - 3), load, last]
            text = self.written(*words, RET)[1]
            rows = {i: vectors.decode(i, w) for i, w in enumerate(words) if w != ADD}
            self.assertNotIn("opsArr", text)
            self.assertEqual(count >= 128, "def ops (i : Nat)" in text)
            if count >= 128:
                self.same_list(text, [*words, RET])
            else:
                for i, row in rows.items():
                    self.assertIn(f"\n  | {i} => {vectors.operand(row)}\n", text)
            self.assertEqual([1] * len(rows), [text.count(f"\nnamespace vector{i}\n") for i in rows])

    def test_check_knows_the_alignments_of_a_long_function(self):
        for count in (100, 140, 300):                                            # ldr x0, [x1]; ldrb w0, [x1]; stp x29, x30, [sp, #-16]!
            words = [*[ADD] * count, 0xF9400020, 0x39400020, 0xA9BF7BFD, RET]
            with tempfile.TemporaryDirectory() as folder:
                elf = Path(folder) / "p.elf"
                elf.write_bytes(program({"f": words}))
                for loose, first in (((), 8), ((count,), 1)):
                    self.assertEqual([*[1] * count, first, 1, 16, 1], check.written(elf, "f", loose)[1])

    def test_a_long_function_has_its_words_in_pieces(self):
        for count, more in ((256, False), (257, True), (501, True)):             # As one question, Lean's usual limit was too low for 1,037 instructions.
            with tempfile.TemporaryDirectory() as folder:
                elf = Path(folder) / "p.elf"
                elf.write_bytes(program({"f": [*[ADD] * (count - 1), RET]}))
                paths.write(elf, "f", [], folder)
                text = check.written(elf, "f")[0]
            self.assertEqual(more, "theorem words_0 " in text)
            self.assertNotIn("maxHeartbeats", text)

    def test_a_list_that_is_not_as_expected(self):
        words = [*[ADD] * 140, 0xAD400420, RET]
        text = self.written(*words)[1]
        rows = [vectors.decode(140, 0xAD400420)] * len(words)
        with self.assertRaisesRegex(ValueError, "the list of instructions is not as expected"):       # Here is no array any more.
            paths.as_listed(text, rows, [1] * len(rows))

    def test_the_tree_of_a_long_listing(self):
        """Each number finds its own entry, and numbers behind the end the last one."""
        def find(text, i):
            while text.startswith("if i < "):
                bound, rest = text[7:].split(" then (", 1)
                depth = end = 0
                for end, c in enumerate(rest):
                    depth += (c == "(") - (c == ")")
                    if depth < 0:
                        break
                other = rest[end + 1:].removeprefix("\n  else (")
                text = rest[:end] if i < int(bound) else other[:-1]
            return text
        for n in (1, 2, 3, 129, 1037):
            values = [f".op ⟨{i // 3}, (7)⟩" for i in range(n)]
            text = listing.tree(values)
            self.assertEqual(values, [find(text, i) for i in range(n)])
            self.assertEqual(values[-1], find(text, n + 5))

    def test_ways_end_before_a_vector_instruction(self):
        lines, text = self.written(ADD, 0x3DC00020, ADD, ADD, 0x3D800000, ADD, RET)
        self.assertEqual(["path0: from 0 to the vector instruction 1, instructions 0; no branch", "path1: from 2 to the vector instruction 4, instructions 2 3; no branch",
                          "path2: from 5 to return at 6, instructions 5 6; no branch", "vector1: from 1 to 2, instruction 1 (ldrU q0)",
                          "vector4: from 4 to 5, instruction 4 (strU q0)"], lines)
        self.assertEqual(3, text.count("theorem body "))
        self.assertNotIn("SimdSteps", self.written(ADD, RET)[1])                     # Without vector registers the file is as before.

    def test_a_loop_through_one_needs_no_cut(self):
        lines, _ = self.written(ADD, 0x3DC00020, 0xB5FFFFC2, RET)                    # 2: cbnz x2, 0
        self.assertEqual(["path0", "path1", "path2", "vector1"], [line.split(":")[0] for line in lines])
        self.assertIn("from 2 to cut 0", lines[1] + lines[2])

    def test_flags_are_kept_over_one(self):
        cmp, cbz, csel = 0xF100007F, 0xB4000043, 0x9A820000                          # cmp x3, #0; cbz x3, +2; csel x0, x0, x2, eq
        rows = [vectors.decode(i, w) or paths.decode("f", i, w, paths.ENCODINGS) for i, w in enumerate((cmp, cbz, 0x3DC00020, csel, RET))]
        self.assertEqual(frozenset({1}), paths.program(rows, [0, 2, 3], frozenset({2})).keep_flags)
        with self.assertRaisesRegex(ValueError, "inside a way"):
            paths.program(rows, [0])

    def test_a_caller_of_one(self):
        with tempfile.TemporaryDirectory() as folder:
            elf = Path(folder) / "p.elf"
            elf.write_bytes(program({"g": (0x3DC00020, 0x3D800000, RET), "f": (ADD, 0x97FFFFFC, ADD, RET)}))      # f: add; bl g; add; ret
            lines, target = paths.write(elf, "f", [], folder, callees=["g"])
            self.assertEqual(["path0", "path1", "call at 1", "VECTOR REGISTERS"], [line.split(":")[0] for line in lines])
            self.assertIn("f reaches functions that use them: g.", lines[-1])
            example = lines[-1].rsplit(" ", 1)[1]
            self.assertTrue((check.ROOT / example / "Proof.lean").is_file(), example)
            text = target.read_text()
            self.assertEqual((1, 1, 0), (text.count("theorem keeps :"), text.count("import CertiFFI.Card.Entry.CallSafety.SimdSteps\n"), text.count("namespace vector")))

    def test_an_example_for_them(self):
        for words, name in (((0xAD400420, 0xAD000400, RET), "copy4"), ((0x4F000400, 0xAD000000, RET), "clear8"),
                            ((0x3DC00000, 0x4F000421, 0x4EA18400, 0x3D800000, RET), "next4"), ((0x3DC00000, 0x3DC00021, 0x4EA18400, 0x3D800000, RET), "next4"),
                            ((0x1E612010, 0x1A9FD7E0, RET), "bigger"),
                            ((0xB40000E1, 0x4F000420, 0x8B011001, 0xD503201F, 0x3C810400, 0xEB01001F, 0x54FFFFC1, RET), "fill4")):
            self.assertEqual(name, paths.closest(listing.rows_of("f", words)[0]))
            self.assertTrue((check.ROOT / "docs/by-hand/examples" / name / "Proof.lean").is_file())

    def test_check_asks_what_the_function_returns(self):
        with tempfile.TemporaryDirectory() as folder:
            elf = Path(folder) / "p.elf"
            elf.write_bytes(program({"f": (0x3DC00020, 0x3D800000, RET), "g": (ADD, RET)}))
            def ends(name, *more):
                argv = ["check", "--elf", str(elf), "--function", name, "--dir", folder, *more]
                with mock.patch("sys.argv", argv), contextlib.redirect_stderr(io.StringIO()) as err, self.assertRaises(SystemExit) as end:
                    check.main()
                return f"{end.exception} {err.getvalue()}"
            self.assertIn("add --result none, --result integer or --result pointer", ends("f"))
            self.assertIn("missing", ends("f", "--result", "none"))           # It goes on, to the files that are not there.
            self.assertIn("missing", ends("g"))
            for other in ("double", "float", "vector"):
                self.assertIn("invalid choice", ends("f", "--result", other))

    def test_check_also_asks_if_a_called_function_uses_them(self):
        with tempfile.TemporaryDirectory() as folder:
            elf = Path(folder) / "p.elf"
            elf.write_bytes(program({"g": (0x3DC00020, 0x3D800000, RET), "f": (0x97FFFFFD, RET)}))          # f: bl g
            with mock.patch("sys.argv", ["check", "--elf", str(elf), "--function", "f", "--dir", folder, "--callee", "g"]), \
                 self.assertRaisesRegex(SystemExit, "f reaches g, and there vector registers are used.*add --result none"):
                check.main()

    def test_an_assumed_function_may_not_use_them(self):
        with tempfile.TemporaryDirectory() as folder:
            elf = Path(folder) / "p.elf"
            for word in KNOWN:
                elf.write_bytes(program({"g": (word, RET), "f": (0x97FFFFFE, RET)}))
                with self.assertRaisesRegex(SystemExit, "--assumed g: instruction 0 of g: it uses a vector register"):
                    check.follow(elf, ["g"], ["g"])
            elf.write_bytes(program({"g": (0xF9400020, RET), "f": (0x97FFFFFE, RET)}))      # ldr x0, [x1]: no vector register.
            self.assertEqual({"g": ([], [0], True)}, check.follow(elf, ["g"], ["g"]))

    def test_the_words_of_check(self):
        works, vector = (check.CLAIMS + n for n in ("Memory.Works", "Memory.CertifiedVector"))
        self.assertEqual([], check.vector_lines(works, [], None))
        self.assertEqual([], check.vector_lines(works, ["g"], "none"))        # Proved: V0 to V31 are as before.
        said = " ".join(check.vector_lines(vector, ["f"], "none"))
        for part in ("d8 to d15", "v0 to v7, v16 to v31 and the upper halves of v8 to v15", "also of secret data", "--result: none", "most kernel code is not",
                     "Nobody has checked this against the declaration", "returns double, float, a vector or a struct made of these, this result says nothing about it"):
            self.assertIn(part, said)
        own = " ".join(check.vector_lines("", ["g"], "none"))
        self.assertIn("Your statement is not the library's claim", own)
        self.assertNotIn("needs this claim text", own)
        self.assertIn("needs this claim text", said)
        self.assertIn("Interrupted calls", " ".join(check.limits(vector)))

    def test_the_judge_knows_the_claims(self):
        text = (ROOT / "tools/open_door/judge.lean").read_text()
        yes, no = (re.search(rf"def {n} : List Name :=\n(.*?)\.map", text, re.S)[1] for n in ("withCallees", "notWithCallees"))
        self.assertTrue("`Memory.WorksVector" in yes and "`Memory.CertifiedVector" in yes and "`Memory.SatisfiableVector" in no)



class Compare(unittest.TestCase):
    """FCMP and FCMPE for doubles write the flags and nothing else."""
    KNOWN = {0x1E602020: ("fcmp", ["d1", "d0"]), 0x1E602030: ("fcmpe", ["d1", "d0"]), 0x1E6023E8: ("fcmp", ["d31"]), 0x1E602018: ("fcmpe", ["d0"])}
    # fcmp s1, s2; fcmp h1, h2; fccmp d1, d2, #0, eq; fcsel d1, d2, d3, eq; fadd d1, d2, d3; fcmp d0, #0.0 with Rm = 1
    OTHERS = 0x1E222020, 0x1EE22020, 0x1E620420, 0x1E630C41, 0x1E632841, 0x1E612008
    STP, NE = 0xA9BE7BFD, 0x54000041    # stp x29, x30, [sp, #-32]!; b.ne two instructions on

    def test_names(self):
        for word, (form, names) in self.KNOWN.items():
            row = vectors.decode(0, word)
            self.assertEqual((row.form, vectors.registers(row), vectors.memory(row), vectors.operand(row)), (form, names, None, f".plain 0x{word:08x}#32"))
            self.assertIn("SimdRecord.atFp", vectors.step(0, row))
        for word in self.OTHERS:
            self.assertIsNone(vectors.decode(0, word), hex(word))

    def ways(self, compare):
        """A comparison, STP that moves SP, `compare`, and a branch that reads the flags."""
        words = (0xEB01001F, self.STP, compare, self.NE, 0xD503201F, RET)
        rows = tuple(vectors.decode(i, w) or paths.decode("t", i, w, paths.ENCODINGS) for i, w in enumerate(words))
        return paths.program(rows, (0, 2, 3), frozenset([2]))

    def test_beside_the_other_forms(self):
        rows = [vectors.decode(i, word) for i, word in enumerate((0x1E602020, 0x6EA18C40, 0x4F000400))]
        self.assertEqual(["SimdAdd", "SimdCompare", "SimdMoves"], [line.rsplit(".", 1)[1] for line in vectors.imports(rows).splitlines()])
        self.assertEqual((frozenset(), frozenset(), False), (vectors.Entry.reads(rows[0], None), vectors.Entry.writes(rows[0], None), vectors.is_store(rows[0])))

    def test_flags_are_new(self):
        self.assertTrue(self.ways(0x1E602020).paths)
        with self.assertRaisesRegex(SystemExit, "reads flags that were set before"):    # fmov-like: MOVI leaves the flags alone
            self.ways(0x4F000400)


class Convert(unittest.TestCase):
    """SCVTF from a vector register to a double. It leaves the flags alone."""
    def test_names(self):
        row = vectors.decode(0, 0x5E61DBE7)                                             # scvtf d7, d31
        self.assertEqual((row.form, vectors.registers(row), vectors.memory(row), vectors.operand(row)), ("scvtf", ["d7", "d31"], None, ".plain 0x5e61dbe7#32"))
        self.assertIn("scalarResult x 7 (doubleOfInt (readDouble x.v 31).toInt)", vectors.step(0, row))
        # scvtf s0, s0; scvtf d0, x0; scvtf d0, w0; ucvtf d0, d0; scvtf v0.2d, v0.2d; fcvtzs d0, d0; scvtf d0, d0, #1
        for word in (0x5E21D800, 0x9E620000, 0x1E620000, 0x7E61D800, 0x4E61D800, 0x5EE1B800, 0x5F7FE400):
            self.assertIsNone(vectors.decode(0, word), hex(word))

    def test_flags_stay(self):
        with self.assertRaisesRegex(SystemExit, "reads flags that were set before"):
            Compare.ways(self, 0x5E61D800)
    STP, NE = Compare.STP, Compare.NE


if __name__ == "__main__":
    unittest.main()
