# SPDX-License-Identifier: Apache-2.0
import unittest

from . import pages
from .test_shifted import RET, add_imm, adrp, bl, ldr_uoff

NOP = 0xd503201f
mov = lambda rd, rm: 0xaa0003e0 | rm << 16 | rd
b = lambda n: 0x14000000 | n & 0x3ffffff
cbz = lambda rt, n: 0xb4000000 | (n & (1 << 19) - 1) << 5 | rt
store = lambda rt, rn, off: 0xf9000000 | off // 8 << 10 | rn << 5 | rt
load = lambda rt, rn, off: ldr_uoff(3, rt, rn, off)
call = 0x94000100
through = lambda rn: 0xd63f0000 | rn << 5
jump = lambda rn: 0xd61f0000 | rn << 5


class Pages(unittest.TestCase):
    def uses(self, *words, at=0, **more):
        found, why = pages.uses(words, at, **more)
        return [(j, kind, off) for j, kind, off, _ in found], why

    def all(self, expected, *words, **more):
        self.assertEqual(self.uses(*words, **more), (expected, None))

    def refused(self, why, *words, found=None, **more):
        got, said = self.uses(*words, **more)
        self.assertRegex(said or "", why)
        if found is not None:
            self.assertEqual(got, found)

    def test_every_use_and_not_only_the_first(self):
        self.all([(1, "add", 16)], adrp(1, 0), add_imm(1, 1, 16), add_imm(2, 1, 32), RET)          # x1 is written anew: the second ADD is about another address.
        self.all([(1, "add", 16), (2, "add", 32)], adrp(1, 0), add_imm(2, 1, 16), add_imm(3, 1, 32), RET)
        self.all([(1, "load", 16), (2, "load", 32), (3, "store", 48)], adrp(1, 0), load(2, 1, 16), load(3, 1, 32), store(2, 1, 48), RET)
        self.all([(1, "load", 16)], adrp(1, 0), load(1, 1, 16), load(2, 1, 32), RET)

    def test_behind_a_branch_and_in_a_shared_block(self):
        self.all([(2, "add", 16), (4, "add", 16)], adrp(1, 0), cbz(3, 3), add_imm(2, 1, 16), RET, add_imm(2, 1, 16), RET)
        shared = (adrp(0, 0), b(3), adrp(0, 1), b(1), add_imm(0, 0, 24), call, RET)
        self.all([(4, "add", 24)], *shared)
        self.all([(4, "add", 24)], *shared, at=2)
        loop = (adrp(9, 0), load(2, 9, 8), cbz(2, -1), RET)
        self.all([(1, "load", 8)], *loop)

    def test_the_two_forms_of_the_fresh_functions(self):
        """One ADRP with two ADDs, a branch and a call between; the register is written anew elsewhere."""
        words = (adrp(25, 0), 0x36580000 | 5 << 5 | 2, add_imm(2, 25, 0xc40), call, load(25, 31, 8), RET, add_imm(3, 25, 0xc40), load(25, 31, 8), RET)
        self.all([(2, "add", 0xc40), (6, "add", 0xc40)], *words)

    def test_a_call_between(self):
        self.all([(2, "add", 16), (4, "add", 32)], adrp(19, 0), call, add_imm(0, 19, 16), through(3), add_imm(1, 19, 32), load(19, 31, 8), RET)
        self.refused("calls a function at instruction 1 with the bare page address in x1$", adrp(1, 0), call, add_imm(1, 1, 16), RET, found=[])
        self.all([(1, "add", 16)], adrp(1, 0), add_imm(0, 1, 16), call, add_imm(2, 1, 64), RET)          # Behind the call x1 is something else.
        self.refused("jumps to the address itself", adrp(3, 0), through(3), RET)

    def test_a_copy_is_not_followed(self):
        self.refused("instruction 1 uses x1 in another way", adrp(1, 0), mov(2, 1), add_imm(2, 2, 16), RET, found=[])
        self.refused("instruction 2 uses x1 in another way", adrp(1, 0), add_imm(3, 1, 16), mov(2, 1), add_imm(2, 2, 32), RET, found=[(1, "add", 16)])
        self.refused("uses x1 in another way", adrp(1, 0), store(1, 2, 0), add_imm(3, 1, 16), RET)          # The page itself is stored.
        self.refused("uses x1 in another way", adrp(1, 0), cbz(1, 2), add_imm(3, 1, 16), RET)
        self.all([(1, "store", 16), (2, "add", 16)], adrp(1, 0), 0x3d800420, add_imm(3, 1, 16), RET)          # str q0, [x1, #16]
        self.refused("uses x1 in another way", adrp(1, 0), 0x3c810420, add_imm(3, 1, 16), RET)          # str q0, [x1], #16
        self.refused("uses x1 in another way", adrp(1, 0), 0xf2800021, add_imm(3, 1, 16), RET)          # movk x1, #1

    def test_written_anew(self):
        for word in (mov(1, 3), 0xd2800021, load(1, 31, 8), 0xa94107e2, 0x9a820061, 0xd53bd041, adrp(1, 1)):          # mov, mov #1, ldr, ldp x2, x1, csel x1, mrs x1
            self.refused("no instruction uses it", adrp(1, 0), word, add_imm(3, 1, 16), RET, found=[])
            self.all([(1, "add", 8)], adrp(1, 0), add_imm(2, 1, 8), word, add_imm(3, 1, 16), RET)

    def test_numbers_with_a_point(self):
        """fdiv d0, d0, d1; fmadd d1, d0, d5, d1; fcmp s29, s30; fmov d1, #1.0; fcsel d1, d1, d2, eq have no general register. fmov x1, d1 and fcvtzs x1, d1 write one, scvtf d2, x1 reads one."""
        for word in (0x1e611800, 0x1f450401, 0x1e3e23a0, 0x1e6e1001, 0x1e620c21):
            for rd in (1, 5, 29):
                self.all([(2, "add", 16)], adrp(rd, 0), word, add_imm(rd, rd, 16), RET)
        # fmov x1, d1; fcvtzs x1, d1; fmov x1, v1.d[1]; fcvtzs x1, d1, #1 write x1.
        for word in (0x9e660021, 0x9e780021, 0x9eae0021, 0x9e58fc21):
            self.refused("no instruction uses it", adrp(1, 0), word, add_imm(3, 1, 16), RET)
            self.all([(2, "add", 16)], adrp(3, 0), word, add_imm(3, 3, 16), RET)
        # scvtf d2, x1; fmov d1, x1; fmov v1.d[1], x1; scvtf d1, x1, #1 read it.
        for word in (0x9e620022, 0x9e670021, 0x9eaf0021, 0x9e42fc21):
            self.refused("uses x1 in another way", adrp(1, 0), word, add_imm(3, 1, 16), RET)
        # ucvtf s8, w2 stands between ADRP x0 and its ADD in a program of Ubuntu. The 8 is no general register.
        for rd in (0, 8):
            self.all([(2, "add", 16)], adrp(rd, 0), 0x1e230048, add_imm(rd, rd, 16), RET)

    def test_msr_reads_its_register(self):
        self.all([(2, "add", 16)], adrp(0, 0), 0xd51b4415, add_imm(0, 0, 16), RET)          # msr fpcr, x21
        self.refused("uses x21 in another way", adrp(21, 0), 0xd51b4415, add_imm(0, 21, 16), RET)

    def test_a_way_without_a_use(self):
        self.all([(2, "add", 16)], adrp(9, 0), cbz(2, 3), add_imm(3, 9, 16), RET, RET)
        self.refused("returns at instruction 4 with the bare page address in x0", adrp(0, 0), cbz(2, 3), add_imm(3, 0, 16), RET, RET, found=[(2, "add", 16)])
        self.refused("leaves the function at instruction 1", adrp(0, 0), b(100))
        self.refused("no instruction uses it", adrp(9, 0), NOP, RET)

    def test_a_jump_through_a_register(self):
        self.refused("nobody can say here where it leads", adrp(9, 0), jump(3), add_imm(3, 9, 16), RET)
        self.all([(1, "add", 8), (3, "add", 16)], adrp(9, 0), add_imm(2, 9, 8), jump(3), add_imm(3, 9, 16), RET)
        self.refused("nobody can say", adrp(9, 0), add_imm(2, 9, 8), jump(9), RET)

    def test_where_nothing_is_claimed(self):
        words = (adrp(19, 0), cbz(3, 3), add_imm(0, 19, 16), RET, call, mov(2, 19), RET)
        self.refused("instruction 5 uses x19 in another way", *words)
        self.all([(2, "add", 16)], *words, stops={4})

    def test_behind_a_call_that_need_not_keep_it(self):
        """gcc keeps an address in x5 over a call of a local function of which it knows that it leaves x5 alone (-fipa-ra)."""
        why = "instruction 3 uses x5 behind a call, and the called function need not keep it"
        self.refused(why, adrp(5, 0), load(2, 5, 8), call, load(3, 5, 16), RET, found=[(1, "load", 8)])
        self.refused(why, adrp(5, 0), load(2, 5, 8), through(3), mov(3, 5), RET)
        self.refused(why, adrp(5, 0), load(2, 5, 8), call, cbz(5, 1), RET)
        self.refused("instruction 5 uses x5 behind a call", adrp(5, 0), load(2, 5, 8), call, cbz(3, 2), RET, store(3, 5, 8), RET)
        self.refused("instruction 2 uses x12 behind a call", adrp(12, 0), call, add_imm(3, 12, 16), RET, found=[])
        for rd in range(2, 19):
            self.refused("need not keep it", adrp(rd, 0), load(1, rd, 8), call, load(1, rd, 16), RET)
            self.all([(1, "load", 8)], adrp(rd, 0), load(1, rd, 8), call, mov(rd, 1), load(1, rd, 16), RET)          # Written anew.
        for rd in (0, 1):          # A result may stand there.
            self.all([(1, "load", 8)], adrp(rd, 0), load(3, rd, 8), call, load(3, rd, 16), RET)
        self.all([(1, "load", 8), (3, "load", 16)], adrp(29, 0), load(3, 29, 8), call, load(3, 29, 16), RET)

    def test_a_branch_with_a_condition_out_of_the_function(self):
        for out in (0x54000000 | 100 << 5, cbz(3, 100), cbz(3, -2), 0x36000003 | 100 << 5):          # b.eq, cbz to both sides, tbz w3, #0
            self.refused("leaves the function at instruction 1 with the bare page address in x1$", adrp(1, 0), out, load(3, 1, 16), RET, found=[(2, "load", 16)])
            self.all([(2, "load", 16)], adrp(9, 0), out, load(3, 9, 16), RET)
            self.all([(1, "add", 8), (3, "load", 16)], adrp(1, 0), add_imm(2, 1, 8), out, load(3, 1, 16), RET) if out != cbz(3, -2) else None

    def test_the_arguments_of_an_exit(self):
        words = lambda rd: (adrp(rd, 0), cbz(20, 2), call, load(3, rd, 16), RET)
        for rd in range(8):
            self.refused(f"calls a function at instruction 2 with the bare page address in x{rd}$", *words(rd), stops={2}, exits={2})
        for rd in (8, 9, 19):
            self.all([(3, "load", 16)], *words(rd), stops={2}, exits={2})
        self.all([(3, "load", 16)], *words(0), stops={2})          # __stack_chk_fail takes nothing, and no way of a proof comes to a call of --never.

    def test_behind_a_switch(self):
        self.all([(1, "load", 8), (3, "load", 16)], adrp(19, 0), load(2, 19, 8), jump(3), load(3, 19, 16), RET)
        self.all([(1, "load", 8), (3, "load", 16), (5, "load", 24)], adrp(19, 0), load(2, 19, 8), jump(3), load(3, 19, 16), RET, load(3, 19, 24), RET)
        self.all([(1, "load", 8)], adrp(19, 0), load(2, 19, 8), jump(3), mov(19, 3), load(3, 19, 16), RET)
        self.refused("instruction 3 uses x19 in another way", adrp(19, 0), load(2, 19, 8), jump(3), mov(3, 19), RET)
        # With two jumps nobody knows which one leads there.
        self.refused("instruction 3 uses x19 behind a jump through a register, and it may hold something else there", adrp(19, 0), load(2, 19, 8), jump(3), load(3, 19, 16), jump(4), RET)
        self.all([(1, "load", 8)], adrp(19, 0), load(2, 19, 8), jump(3), NOP, jump(4), RET)

    def test_a_block_of_a_switch_behind_a_call_that_never_comes_back(self):
        """The compiler often puts a `case` behind abort(). Only the switch leads there."""
        words = (adrp(19, 0), load(2, 19, 8), jump(3), load(3, 19, 16), call, load(4, 19, 24), RET)
        self.all([(1, "load", 8), (3, "load", 16), (5, "load", 24)], *words, stops={4})
        self.refused("instruction 5 uses x19 in another way", *words[:5], mov(4, 19), RET, stops={4})
        # A branch from elsewhere leads there, too, so nobody knows that the address still stands in x19.
        self.all([(1, "load", 8), (3, "load", 16)], adrp(19, 0), load(2, 19, 8), jump(3), load(3, 19, 16), call, NOP, RET, stops={4})

    def test_the_kernel_and_the_end(self):
        svc, brk = 0xd4000001, 0xd4200020
        self.all([(2, "add", 16)], adrp(19, 0), svc, add_imm(0, 19, 16), RET)
        self.refused("nobody can say", adrp(1, 0), svc, add_imm(0, 1, 16), RET)
        self.all([(1, "add", 8), (3, "add", 16)], adrp(1, 0), add_imm(2, 1, 8), svc, add_imm(0, 1, 16), RET)
        self.all([(1, "add", 8)], adrp(0, 0), add_imm(2, 0, 8), svc, add_imm(3, 0, 16), RET)          # x0 is the answer of Linux.
        self.all([(2, "add", 16)], adrp(1, 0), cbz(3, 3), add_imm(0, 1, 16), RET, brk)
        self.assertEqual(pages.uses((adrp(31, 0), RET), 0)[0], [])
