# SPDX-License-Identifier: Apache-2.0
"""Step rules consume a validated decoded row and explicit live facts."""
import unittest

from ..encodings import Row
from . import loop_pair
from .loop_memory import access, effective, result, step


def op(tag, *fields):
    return Row(0, tag, fields, "next", (1,))


class MemoryTests(unittest.TestCase):
    def test_scaled_and_signed(self):
        for sf, disp in ((0, 12), (1, 24)):
            u = op("ldrU", sf, 3, 7, 5)
            d = op("ldur", sf, 508, 7, 5)
            self.assertIn(f"ofInt 64 ({disp})", effective(u, "old"))
            self.assertIn("ofInt 64 (-4)", effective(d, "old"))

    def test_halfword_copy(self):
        from ..encodings import decode
        from .compose import ENCODINGS, compose
        from .test_loop_window import analyze, loop

        ops = [("ldrhU", 3, 4, 7), ("strhU", 2, 3, 7)]
        rows = loop([], ops + [("addImm", 1, r, r, 2, 0) for r in (3, 4)])
        rd, wr = analyze(rows).values()
        self.assertEqual((rd.size, rd.align, rd.start(5, 4), rd.write), (2, 2, 14, False))
        self.assertEqual((wr.size, wr.align, wr.start(5, 4), wr.write), (2, 2, 12, True))
        words = (0x79400c87, 0x79000867, 0xd65f03c0)
        decoded = [decode("test", i, word, ENCODINGS) for i, word in enumerate(words)]
        compose(decoded, None, inputs={3, 4})
        self.assertIn("loadVal 16 32 false", result(decoded[0], "a", "b", "d"))
        self.assertIn("storeData 16 7", result(decoded[1], "a", "b"))
        for row, off in zip(decoded, (6, 4)):
            self.assertIn(f"ofInt 64 ({off})", effective(row, "a"))

    def test_old_base_new_cursor(self):
        for tag in ("ldrbPost", "strbPost"):
            r = op(tag, 505, 7, 5)
            self.assertEqual(effective(r, "old"), "(baseOf (old).g (old).sp 7)")
            out = result(r, "old", "b", "d" if tag.startswith("ld") else None)
            self.assertIn("setIfInBounds 7 ((b) + BitVec.ofInt 64 (-7))", out)
            self.assertEqual("patch (old).V" in out, tag.startswith("st"))

    def test_index_before_destination(self):
        r = op("ldrbReg", 4, 3, 0, 5, 4)
        self.assertIn("rd64G 4 (before).g", effective(r, "before"))
        self.assertIn("setIfInBounds 4", result(r, "before", "addr", "d"))

    def test_discharge_at_arbitrary_word(self):
        r = op("strU", 1, 17, 7, 12)
        text = step(r, 93, pre="a", post="z", address="b", addr_eq="ha", span="hs",
                    perm="allowed", scope="scope", name="save")
        for part in ("stepStrUTimed", ".code 94", ".planAt 93", "have save :=",
                     "(off := BitVec.ofInt 64 (136))", "(ha)", "(allowed).toWriteOK"):
            self.assertIn(part, text)

    def test_far_stores_use_a_variable_address(self):
        """A store with a negative offset, unless it moves the pointer. Lean ran out of 8 GB on these."""
        from ..encodings import decode
        from . import loop_pair
        from .compose import ENCODINGS
        from .loop_memory import far_store
        rows = {name: decode("test", 0, word, ENCODINGS) for name, word in dict(
            stur=0xb81fc001, sturh=0x781fe001, sturb=0x381ff001, sturUp=0xb8001001, ldur=0xb85fc001,
            strPost=0xb81fc401, strPre=0xb81fcc01, stp=0x293f8c02, stpUp=0x29010c02).items()}
        self.assertEqual([n for n, r in rows.items() if far_store(r)], ["stur", "sturh", "sturb", "stp"])
        for name, expected in (("stp", 1), ("stpUp", 0)):
            _, needs, result, proof = loop_pair.render(0, rows[name], "t", "(after0 img t)", "P", far=far_store(rows[name]))
            self.assertEqual(proof.count("have store0 (B : BitVec 64)"), expected)
            self.assertEqual(proof.count("  have mem0 := store0 _ rfl span0 perm0"), expected)
            self.assertNotIn("patch t.V B", result)
            self.assertTrue(all("BitVec.ofInt 64" in n for n in needs))
            blob = proof + result + "".join(str(n) for n in needs)
            self.assertIn("absurd h (by decide)", blob)       # fast stack discharge; Lean gives up on the slow form for ldp/stp
            self.assertNotIn("intro h; contradiction", blob)

    def test_pairs_that_move_their_pointer(self):
        # Only a proof by hand takes them: LDP and STP of 32-bit registers, and LDP that moves an ordinary pointer after the load.
        for row, rule in ((op("ldpPost", 0, 1, 3, 0, 2), "stepLdpPostWTimed"), (op("ldpPost", 1, 2, 5, 0, 4), "stepLdpPostXTimed"),
                          (op("ldpPre", 0, 1, 7, 0, 6), "stepLdpPreWTimed"), (op("stpPost", 0, 1, 3, 1, 2), "stepStpPostWTimed")):
            with self.subTest(row=row):
                self.assertTrue(loop_pair.moved(row))
                with self.assertRaises(ValueError):
                    loop_pair.access(row)
                self.assertIn(rule, "".join(map(str, loop_pair.render(0, row, "a", "b", "all", wide=True))))
        for row in (op("ldp", 0, 1, 3, 0, 2), op("ldpPost", 1, 2, 30, 31, 29), op("stpPre", 0, 126, 3, 1, 2), op("stpPre", 1, 126, 3, 1, 2)):
            with self.subTest(row=row):
                self.assertFalse(loop_pair.moved(row))
        with self.assertRaises(ValueError):                                   # STP that moves an ordinary pointer first stays out.
            loop_pair.access(op("stpPre", 1, 126, 3, 1, 2), True)

    def test_sp_slot_needs_a_frame(self):
        for tag in ("ldrU", "strU", "ldur", "stur"):
            row = op(tag, 1, 1, 31, 6) if tag.endswith("U") else op(tag, 1, 8, 31, 6)
            with self.assertRaisesRegex(ValueError, f"{tag} needs an ordinary base"):
                access(row)
            self.assertEqual(access(row, frame=True)[0], 31)

    def test_reject_inapplicable_forms(self):
        for row in (op("ldrbReg", 3, 1, 0, 4, 5), op("ldrU", 0, 3, 31, 6), op("ldrPost", 1, 8, 31, 6),
                    op("strPost", 0, 4, 3, 3), op("ldrbReg", 31, 3, 0, 4, 5),
                    op("ldrbReg", 7, 0, 1, 4, 5), op("movz", 1, 0, 1, 3)):
            with self.subTest(row=row), self.assertRaises(ValueError):
                effective(row, "pre")

    def test_reject_wrong_data(self):
        with self.assertRaises(ValueError):
            result(op("ldur", 0, 1, 3, 7), "pre", "b")
        with self.assertRaises(ValueError):
            result(op("strU", 1, 1, 3, 7), "pre", "b", "ignored")

    def test_compose_indexed_byte_execution_scope(self):
        from ..encodings import decode
        from .compose import ENCODINGS, Gap, compose

        ret = decode("test", 1, 0xd65f03c0, ENCODINGS)
        for opcode in (0x38620803, 0x38220803):
            for opt in range(8):
                for scale in range(2):
                    word = opcode | opt << 13 | scale << 12
                    if not opt & 2:
                        with self.assertRaisesRegex(ValueError, "reserved register offset"):
                            decode("test", 0, word, ENCODINGS)
                        continue
                    row = decode("test", 0, word, ENCODINGS)
                    with self.subTest(tag=row.tag, opt=opt, scale=scale):
                        program = compose((row, ret))
                        self.assertEqual(program.blocks[0].steps[0].rule, "loop_memory.step")
                        if (opt, scale) != (3, 0):
                            proof = program.render(program.paths[0])
                            step = "IndexedLoad" if row.tag == "ldrbReg" else "StrbRegExt"
                            self.assertIn(f"step{step}Timed", proof)
                            self.assertIn(f"regOffsetG 2 {opt} 0", proof)
