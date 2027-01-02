# SPDX-License-Identifier: Apache-2.0
"""Tests for called_through.py, with real instructions: where the address in a register comes from, and what is not claimed."""
import random
import unittest
from types import SimpleNamespace
from unittest import mock

from tools.open_door import called_through as ct, listing

PC = 1 << 16
AT = PC + (17 << 12)          # The address that ADRP_X1_16 gives.
LDR_X1_X0_16, LDR_X1_X0, LDR_X2_X1_24 = 0xF9400801, 0xF9400001, 0xF9400C22
BLR_X1, BLR_X2, BR_X1, BR_X2, BLR_X19, RET = 0xD63F0020, 0xD63F0040, 0xD61F0020, 0xD61F0040, 0xD63F0260, 0xD65F03C0
ADRP_X1_16, BL_NEXT, NOP = 0xB0000081, 0x94000400, 0xD503201F          # ADRP: AT. BL: to another function.
MOV_X1_X0, MOV_X19_X1, STR_X3_X0 = 0xAA0003E1, 0xAA0103F3, 0xF9000003


class Lines(unittest.TestCase):
    def said(self, *words, file=None, names={}, switches={}):
        rows, _ = listing.rows_of("f", list(words))
        self.assertNotIn(None, rows)
        return ct.lines(rows, words, PC, file, names, switches)

    def one(self, *words, **more):
        line, = self.said(*words, **more)
        return line

    def test_an_argument(self):
        line = self.one(BLR_X1, RET)
        self.assertIn("instruction 0 calls through x1. The address comes from the caller's x1. ", line)
        self.assertIn("`entry := .behind (.reg 1)`", line)

    def test_a_field_and_a_field_behind_it(self):
        self.assertIn("byte 16 of the struct behind x0. For this place the joint claim has a form: `entry := .behind (.stored (.reg 0) 16)`", self.one(LDR_X1_X0_16, BR_X1))
        line = self.one(LDR_X1_X0, LDR_X2_X1_24, BR_X2)
        self.assertIn("instruction 2 jumps through x2. The address comes from byte 24 of the struct behind the pointer at byte 0 of the struct behind x0. ", line)
        self.assertIn("`entry := .behind (.stored (.stored (.reg 0) 0) 24)`", line)
        self.assertNotIn("still the same", line)

    def test_a_write_before_the_load_is_told(self):
        self.assertIn("the proof must show that it is still the same", self.one(STR_X3_X0, LDR_X1_X0_16, BR_X1))
        self.assertNotIn("still the same", self.one(LDR_X1_X0_16, STR_X3_X0, BR_X1))

    def test_the_answer_of_a_call(self):
        line = self.one(BL_NEXT, MOV_X1_X0, BR_X1, names={0: "find"})
        self.assertIn("comes from the answer of the call at 0 (find). The joint claim has no form for that yet.", line)
        self.assertIn("memory behind the answer of the call at 0 (find). The joint claim has no form", self.one(BL_NEXT, LDR_X1_X0_16, BR_X1, names={0: "find"}))

    def test_a_call_keeps_x19_and_forgets_x1(self):
        self.assertIn("the caller's x1. ", self.one(MOV_X19_X1, BL_NEXT, BLR_X19, RET))
        line = self.one(BL_NEXT, BLR_X1, RET)
        self.assertIn("a source that was not followed. Whether the joint claim has a form for that, this script doesn't know.", line)

    def test_two_ways_with_two_sources(self):
        # CBZ x3, over the load: x1 is then the caller's own.
        line = self.one(0xB4000043, LDR_X1_X0_16, BR_X1)
        self.assertIn("the caller's x1, or from byte 16 of the struct behind x0. The joint claim wants one source for each such place.", line)
        self.assertNotIn("entry :=", line)

    def test_a_loop_over_a_list_ends(self):
        # x1 := [x1] until x3 is 0: every length of the list is a way.
        line = self.one(0xF9400021, 0xB5FFFFE3, BR_X1)
        self.assertNotIn("entry :=", line)

    def test_a_variable_of_the_file(self):
        file = SimpleNamespace(relocations=[], closed=[])
        line = self.one(ADRP_X1_16, LDR_X1_X0 | 1 << 5, BR_X1, file=file)
        self.assertIn(f"the variable at {AT:#x} of this file. For this place the joint claim has a form: `entry := .behindVar {AT:#x}`, with the variable given by --variable", line)
        line = self.one(ADRP_X1_16, LDR_X1_X0 | 1 << 5, LDR_X2_X1_24, BR_X2, file=file)
        self.assertIn(f"memory behind the variable at {AT:#x} of this file. For this place the joint claim has a form: `entry := .behind (.stored (.stored (.start {AT - PC}) 0) 24)`, with the variable given by --variable and named in `blocks`, not in `vars`, by `.start {AT - PC}`, and each struct on the way", line)

    def test_the_table_of_the_loader(self):
        file = SimpleNamespace(relocations=[(AT, 1025, 7, 0)], closed=[])
        for what, here, form in ((2, False, True), (2, True, True), (1, False, False)):         # A function; one that this file has, too; a variable: its own bytes are no code.
            with self.subTest(what=what, here=here), mock.patch.object(ct.stack_guard, "symbol", lambda *_: "free"), mock.patch.object(ct.outer, "entry", lambda *_: (what, 1, here, AT + 4096, 8)):
                line = self.one(ADRP_X1_16, LDR_X1_X0 | 1 << 5, BR_X1, file=file)
                self.assertIn(f"{AT:#x} in the table of this file, where the loader writes the address of free. " + (
                    f"For this place the joint claim has a form: `entry := .behind (.stored (.start {AT - PC}) 0)`, with --outer free" if form else "The joint claim has no form for that yet."), line)

    def test_a_struct_behind_a_variable_of_another_file(self):
        file = SimpleNamespace(relocations=[(AT, 1025, 7, 0)], closed=[])
        with mock.patch.object(ct.stack_guard, "symbol", lambda *_: "parent"), mock.patch.object(ct.outer, "entry", lambda *_: (1, 1, False, 0, 8)):
            # x1: the address of `parent`; what stands there, a pointer to a struct; x2: byte 24 of it.
            line = self.one(ADRP_X1_16, LDR_X1_X0 | 1 << 5, LDR_X1_X0 | 1 << 5, LDR_X2_X1_24, BR_X2, file=file)
            self.assertIn(f"`entry := .behind (.stored (.stored (.stored (.start {AT - PC}) 0) 0) 24)`, with --outer parent, and the variable and each struct on the way in `blocks`", line)
            # An offset that is no multiple of 8 (LDUR x1, [x1, 4]): no form.
            self.assertNotIn("entry :=", self.one(ADRP_X1_16, LDR_X1_X0 | 1 << 5, 0xF8404021, LDR_X2_X1_24, BR_X2, file=file))

    def test_a_pointer_in_a_variable_of_this_file_that_others_can_see(self):
        # The table gives the address of the variable, the variable the address of the function. With --variable the code may read it, so "no form" would be too much.
        file = SimpleNamespace(relocations=[(AT, 1025, 7, 0)], closed=[])
        through = (ADRP_X1_16, LDR_X1_X0 | 1 << 5, LDR_X1_X0 | 1 << 5, BR_X1)
        for what, here, more, known in ((1, True, (), False), (0, True, (), False), (2, True, (), True), (1, True, (LDR_X1_X0 | 1 << 5,), True)):
            with self.subTest(what=what, here=here, more=len(more)), mock.patch.object(ct.stack_guard, "symbol", lambda *_: "hook"), \
                    mock.patch.object(ct.outer, "entry", lambda *_: (what, 1, here, AT + 4096, 8)):
                line = self.one(*through[:3], *more, BR_X1, file=file)
                self.assertIn(f"memory behind {AT:#x} in the table of this file, where the loader writes the address of hook. ", line)
                self.assertIn("The joint claim has no form for that yet." if known else "Whether the joint claim has a form for that, this script doesn't know.", line)

    def test_what_is_closed_after_the_start_or_lies_in_a_program_with_fixed_addresses_is_left_open(self):
        for file in (None, SimpleNamespace(relocations=[], closed=[(2 << 16, 1 << 16)])):
            self.assertIn("this script doesn't know", self.one(ADRP_X1_16, LDR_X1_X0 | 1 << 5, BR_X1, file=file))

    def test_an_index(self):
        line = self.one(0xF8627821, BR_X1)          # LDR x1, [x1, x2, LSL #3]
        self.assertIn("an array or a table, by an index that is computed. The joint claim has no form for that yet. If this is a `switch`, give its table with --constant.", line)

    def test_the_stack(self):
        # STR x1, [sp, #-16]!; BL; LDR x1, [sp], #16: the slot is followed over the call.
        self.assertIn("the caller's x1. ", self.one(0xF81F0FE1, BL_NEXT, 0xF84107E1, BR_X1))
        # The called function gets a pointer to the slot (MOV x0, sp) and may write there.
        line = self.one(0xF81F0FE1, 0x910003E0, BL_NEXT, 0xF84107E1, BR_X1)
        self.assertNotIn("the caller's x1", line)
        self.assertIn("this script doesn't know", line)

    def test_an_address_of_the_stack_that_left_earlier(self):
        # SUB sp, sp, #32; MOV x0, sp; BL f; STR x1, [sp, #8]; BL g; LDR x2, [sp, #8]; BR x2. f may have kept the address, and g writes there.
        kept = (0xD10083FF, 0x910003E0, BL_NEXT, 0xF90007E1, BL_NEXT, 0xF94007E2, BR_X2)
        line = self.one(*kept)
        self.assertIn("this script doesn't know", line)
        # Without the first two the place is its own, and with the address of a place above it, too: MOV x0, sp is then ADD x0, sp, #16.
        self.assertIn("comes from", self.one(0xD10083FF, MOV_X19_X1, 0xF90007F3, BL_NEXT, 0xF94007E2, BR_X2))
        for first in (NOP, 0x910043E0):
            self.assertIn("the caller's x1. ", self.one(0xD10083FF, MOV_X19_X1, first, BL_NEXT, 0xF90007F3, BL_NEXT, 0xF94007E2, BR_X2))

    def test_an_address_of_the_stack_that_was_stored_or_lost(self):
        # SUB sp, sp, #32; STR x1, [sp, #8]; then the address of the stack gets away; BL or a write elsewhere; LDR x2, [sp, #8]; BR x2.
        begin, end = (0xD10083FF, 0xF90007E1), (0xF94007E2, BR_X2)
        mov_x3_sp, and_x3 = 0x910003E3, 0x927CEC63          # AND x3, x3, #-16: not followed.
        for away in ((mov_x3_sp, STR_X3_X0, BL_NEXT), (mov_x3_sp, STR_X3_X0, STR_X3_X0), (mov_x3_sp, and_x3, BL_NEXT)):
            with self.subTest(away=away):
                self.assertNotIn("the caller's x1", self.one(*begin, *away, *end))
        for stays in ((BL_NEXT,), (0x910003F3, BL_NEXT), (STR_X3_X0,)):          # MOV x19, sp: no call gets x19.
            with self.subTest(stays=stays):
                self.assertIn("the caller's x1. ", self.one(*begin, *stays, *end))

    def test_an_address_of_this_file(self):
        with mock.patch.object(ct.code_address, "whose", lambda *_: "helper"):
            line = self.one(ADRP_X1_16, BR_X1, file=SimpleNamespace(relocations=[], closed=[]))
        self.assertIn(f"the address {AT:#x} of this file itself, helper. If the code there is compared (--callee), name it in `lands`; for a function that is only assumed", line)

    def test_an_offset_that_is_no_multiple_of_8(self):
        line = self.one(0xF8404001, BR_X1)          # LDUR x1, [x0, #4]
        self.assertIn("memory behind the caller's x0, at an offset that is no multiple of 8. The joint claim has no form for that yet.", line)

    def test_every_way_comes_to_an_end(self):
        """Random code of moves, sums, loads, stores, calls and branches: `flow` ends, and soon."""
        draw = random.Random(1)
        some = [MOV_X1_X0, MOV_X19_X1, LDR_X1_X0_16, LDR_X2_X1_24, STR_X3_X0, BL_NEXT, 0x91002021, 0x8B020021, 0xF90007E1, 0xF94007E2, 0x910003E0, 0xAA0203E0, 0xD10023FF]
        steps, real = [0], ct.after
        def counted(*args):
            steps[0] += 1
            return real(*args)
        with mock.patch.object(ct, "after", counted):
            for _ in range(150):
                n = draw.randrange(4, 30)
                words = [draw.choice(some) if draw.random() < 0.7 else 0xB4000003 | (draw.randrange(n) - i & (1 << 19) - 1) << 5 for i in range(n - 1)] + [BR_X1]
                steps[0] = 0
                self.said(*words)
                self.assertLess(steps[0], 200 * n)

    def test_a_switch_is_no_call(self):
        self.assertEqual(self.said(BR_X1, RET, switches={0: (1,)}), [])


if __name__ == "__main__":
    unittest.main()
