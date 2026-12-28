# SPDX-License-Identifier: Apache-2.0
"""Functions that call certified functions and continue afterwards."""
import re
import unittest

from .compose import Gap
from .test_known_call import ADD1, CBZ, RET, SPILL, TRIPLE, KnownCallTests, b, cert
from .test_local_values import LOAD as LOOKUP, MASK, loop as fill, program

SAVE, LOAD = 0xA9BF7BFD, 0xA8C17BFD      # stp x29, x30, [sp, #-16]!   ldp x29, x30, [sp], #16
FP = 0x910003FD                          # mov x29, sp
SAVE2, LOAD2 = 0xA9BE7BFD, 0xA8C27BFD    # the same with 32 bytes
PUT, GET = 0xA90153F3, 0xA94153F3        # stp / ldp x19, x20, [sp, #16]
KEEP, NEXT = 0xAA0103F3, 0xAA0003F4      # mov x19, x1    mov x20, x0
SECOND, SUM = 0xAA1303E0, 0x8B000280     # mov x0, x19    add x0, x20, x0
BUMP = {"bump": (0x1000, (ADD1, RET))}
PAIR = "(x : U @ x0) (y : U @ x1)"


def framed(name, size, *args, **kw):
    return cert(name, *args, **kw).replace("frame 0", f"frame {size}")


def once(pc, first=TRIPLE, target=0x1000):
    return pc, (SAVE, FP, first, b(3, pc, target, link=True), LOAD, RET)


class KnownReturnTests(unittest.TestCase):
    generate = KnownCallTests.generate

    def image(self, listings, text):
        return self.generate(listings, text, author_module="Test.Author")["Image"]

    def section(self, image, name):
        return image[image.index(f"namespace Test.Demo.{name}\n"):image.index(f"end Test.Demo.{name}\n")]

    def test_callee_writes_a_preserved_register(self):
        listings = {"bump": (0x1000, (0xD2800033, RET)), "top": once(0x1010)}  # movz x19, #1
        with self.assertRaisesRegex(ValueError, r"in bump: word 0 \(movz\) writes X19\. .*declared frame"):
            self.image(listings, cert("bump") + framed("top", 16))

    def test_author_in_a_namespace(self):
        """The certificate of a callee stands in the namespace of the author's text, for every form of caller."""
        cbz = 0xB4000000 | 6 << 5  # cbz x0, to the last ret
        listings = {**BUMP, "tail": (0x1010, (TRIPLE, b(1, 0x1010, 0x1000))), "thrice": once(0x1020),
                    "some": (0x1040, (cbz, SAVE, FP, b(3, 0x1040, 0x1000, link=True), LOAD, RET, RET))}
        text = cert("bump") + cert("tail") + framed("thrice", 16) + framed("some", 16)
        for author, owner in (("", ""), ("A.B", "A.B.")):
            image = self.generate(listings, text, author_module="Test.Author", author_namespace=author)["Image"]
            for name in ("tail", "thrice", "some"):
                with self.subTest(author=author, caller=name):
                    self.assertIn(f":= by exact _root_.{owner}Demo.bump.certified)", self.section(image, name))
            self.assertEqual(image.count(".certified)"), 3)

    def test_once_and_nested(self):
        listings = {**BUMP, "thrice": once(0x1010), "again": once(0x1040, 0xCB000020, 0x1010)}
        text = cert("bump") + framed("thrice", 16) + framed("again", 32, PAIR)
        image = self.image(listings, text)
        thrice, again = self.section(image, "thrice"), self.section(image, "again")
        self.assertIn("let v3 : BitVec 64 := child (v2)", thrice)
        self.assertIn("abbrev steps : Nat := 6 + (2)", thrice)
        self.assertIn("abbrev steps : Nat := 6 + (6 + (2))", again)
        # The author's file sees neither the call nor the stack: the certificate is found by name.
        self.assertIn(":= by exact _root_.Demo.thrice.certified)", again)
        self.assertIn(":= by exact _root_.Test.Demo.again.inImage)", again)
        # Lean does not take x[i]'h as an argument without brackets.
        self.assertNotRegex(again, r"(raw|child) [^\s(]\S*\[\d+\]'")
        # Run and Recorded share one step count, as in every other Spec.
        self.assertIn("∃ dst, Run E steps s dst ∧ Recorded plan E (stackScope s) steps s dst ∧\n"
                      "      dst.regs._PC = E.ret ∧ Done s (f s.regs.gpr[0] s.regs.gpr[1]) dst", again)
        # The callee gets the lower 16 of the 32 bytes, and its own condition on the image.
        self.assertIn("(b := (bottom s + BitVec.ofNat 64 (16*0))) (size := 16)", again)
        self.assertIn("_root_.Test.Demo.thrice.Target img ∧", again)
        self.assertIn("_root_.Test.Demo.bump.Loaded img plan E", again)
        self.assertNotIn("theorem known", again)
        self.assertEqual(image.count("theorem known "), 2)

    def test_twice_with_a_value_kept_across_the_call(self):
        pc = 0x1010
        words = (SAVE2, FP, PUT, KEEP, b(4, pc, 0x1000, link=True), NEXT, SECOND, b(7, pc, 0x1000, link=True),
                 SUM, GET, LOAD2, RET)
        top = self.section(self.image({**BUMP, "top": (pc, words)}, cert("bump") + framed("top", 32, PAIR)), "top")
        value = top[top.index("def scalarValue"):top.index("/-- The code of")]
        self.assertIn("let v4 : BitVec 64 := child (x0)", value)
        self.assertRegex(value, r"let v7 : BitVec 64 := child \((x1|v\d)\)")
        self.assertRegex(value, r"v[45] \+ v7")
        # One certificate serves both calls. Each call has its own return address.
        self.assertEqual(top.count("childCert :"), 1)
        self.assertIn("Away img (site img 5)", top)
        self.assertIn("Away img (site img 8)", top)
        # The value in x19 crosses the first call by the callee's register promise.
        self.assertRegex(top, r"have arg6_19 .*kept4")

    def test_two_callees(self):
        listings = {**BUMP, "half": (0x1008, (TRIPLE, RET)),
                    "top": (0x1010, (SAVE, b(1, 0x1010, 0x1000, link=True), b(2, 0x1010, 0x1008, link=True), LOAD, RET))}
        top = self.section(self.image(listings, cert("bump") + cert("half") + framed("top", 16)), "top")
        self.assertIn("let v2 : BitVec 64 := child1 (v1)", top)
        self.assertIn("(child0 : BitVec 64 → BitVec 64) (child1 : BitVec 64 → BitVec 64)", top)

    def test_refused(self):
        pc = 0x1010
        call = b(1, pc, 0x1000, link=True)
        leaf = cert("bump")
        for name, words, size, reason in (
                ("clobbered link register", (ADD1, call, RET), 0, "in top: x30 missing its entry value. A call overwrites"),
                ("link register saved too late", (0xD10043FF, call, 0xF90007FE, 0xF94007FE, 0x910043FF, RET), 16,
                 "in top: x30 missing its entry value"),
                ("too little stack", once(pc)[1], 0, "in top: the function and its callees use 16 bytes below SP, "
                                                     "the header says 0. Write frame 16"),
                ("wrong target", (SAVE, b(1, pc, 0x1004, link=True), LOAD, RET), 16, "0x1004 is not the entry"),
                ("reads a register that nobody has set", (SAVE, call, 0xAA0103E0, LOAD, RET), 16,
                 "in top: reads x1, which is neither an argument nor computed here"),
                ("the same above X17", (SAVE, call, 0xAA1403E0, LOAD, RET), 16,
                 "in top: reads x20, which is neither an argument nor computed here"),
                ("missing argument", (SAVE, call, LOAD, RET), 16, None),
                ("branch", (SAVE, call, CBZ, ADD1, LOAD, RET), 16, "the branch at word 2 depends on the result of a call"),
                ("tail call after a call", (SAVE, call, LOAD, b(3, pc, 0x1000)), 16, "cannot end in a direct branch"),
                ("changes a kept register", (SAVE, 0xD2800033, b(2, pc, 0x1000, link=True), LOAD, RET), 16, "x19 missing its entry value"),
                ("result is a stack address", (SAVE, FP, b(2, pc, 0x1000, link=True), 0xAA1D03E0, LOAD, RET), 16,
                 "depends on the address of the stack")):
            with self.subTest(name):
                args = "(x : U @ x3)" if reason is None else "(x : U @ x0)"
                with self.assertRaisesRegex(Gap, reason or "bump reads x0, which is neither an argument nor computed"):
                    self.image({**BUMP, "top": (pc, words)}, leaf + framed("top", size, args))

    def test_lost_registers_name_the_call(self):
        """bump writes X0 only, wide also writes X5. The message names the call that lost the register."""
        wide = {**BUMP, "wide": (0x1008, (0xD2800005, ADD1, RET)), "five": (0x1014, (0xAA0503E0, RET))}
        certs = cert("bump") + cert("wide") + cert("five", "(x : U @ x5)")
        pc, args = 0x1020, "(x : U @ x0) (y : U @ x5)"
        first, second, use = b(1, pc, 0x1008, link=True), b(2, pc, 0x1000, link=True), 0xAA0503E0  # mov x0, x5
        for words, reason in (
                ((SAVE, first, use, LOAD, RET), "in top: reads x5, which wide may have changed"),
                ((SAVE, first, second, use, LOAD, RET), "in top: reads x5, which wide may have changed"),
                ((SAVE, first, b(2, pc, 0x1008, link=True), use, LOAD, RET), "in top: reads x5, which wide may have changed"),
                ((SAVE, first, b(2, pc, 0x1014, link=True), LOAD, RET), "in top: five reads x5, which wide may have changed"),
                ((SAVE, first, 0xAA0903E0, LOAD, RET), "in top: reads x9, which is neither an argument nor computed here")):
            with self.subTest(reason), self.assertRaisesRegex(Gap, reason):
                self.image({**wide, "top": (pc, words)}, certs + framed("top", 16, args))
        # A register that the callee keeps is still known.
        kept = {**wide, "top": (pc, (SAVE, b(1, pc, 0x1000, link=True), use, LOAD, RET))}
        self.image(kept, certs + framed("top", 16, args))

    def test_refused_callees(self):
        narrow = cert("bump", "(x : U32 @ x0)", "U32 @ x0")
        with self.assertRaisesRegex(Gap, "in top: bump has an argument or a result narrower than 64 bits. Calling such a function with bl is not supported yet"):
            self.image({**BUMP, "top": once(0x1010)}, narrow + framed("top", 16))
        tail = {**BUMP, "mid": (0x1008, (b(0, 0x1008, 0x1000),)), "top": once(0x1010, target=0x1008)}
        with self.assertRaisesRegex(Gap, "mid ends in a direct branch to another function"):
            self.image(tail, cert("bump") + cert("mid") + framed("top", 16))
        with self.assertRaisesRegex(Gap, "use 32 bytes below SP, the header says 16. Write frame 32"):
            self.image({**BUMP, "thrice": once(0x1010), "again": once(0x1040, target=0x1010)},
                       cert("bump") + framed("thrice", 16) + framed("again", 16))

        lookup = tuple(r.word for r in program(*fill(), MASK, LOOKUP)[0])
        end = 0x1000 + 4 * len(lookup)
        with self.assertRaisesRegex(Gap, "in top: pick looks up a table on its stack"):
            self.image({"pick": (0x1000, lookup), "top": (end, (SAVE, b(1, end, 0x1000, link=True), LOAD, RET))},
                       framed("pick", 16, PAIR) + framed("top", 32, PAIR))

        # Two branches, or a test of one bit. The function alone is certified, but no caller may continue after it.
        listings = {"pick": (0x1000, (0xB4000060, 0xB4000041, ADD1, RET)), "top": once(0x1020)}
        self.image({"pick": listings["pick"]}, cert("pick", PAIR))
        other = "pick has other control flow than one `b.cond`, `cbz` or `cbnz`"
        with self.assertRaisesRegex(Gap, other):
            self.image(listings, cert("pick", PAIR) + framed("top", 16, PAIR))
        for word in (0x36000040, 0xB7F80040):    # tbz x0, #0 and tbnz x0, #63, both over one instruction
            pick = {"pick": (0x1000, (word, ADD1, RET))}
            self.image(pick, cert("pick"))
            with self.subTest(hex(word)), self.assertRaisesRegex(Gap, other):
                self.image({**pick, "top": once(0x1010)}, cert("pick") + framed("top", 16))

    def test_callee_with_a_branch(self):
        """The number of steps depends on the way that the callee takes, and at a later call on an earlier result."""
        pick, pc = {"pick": (0x1000, (CBZ, ADD1, RET))}, 0x1010
        words = (SAVE, b(1, pc, 0x1000, link=True), TRIPLE, b(3, pc, 0x1000, link=True), LOAD, RET)
        text = cert("pick") + framed("top", 16) + framed("above", 32)
        made = self.generate({**pick, "top": (pc, words), "above": once(0x1040, target=pc)}, text, author_module="Test.Author")
        below, top, above = (self.section(made["Image"], n) for n in ("pick", "top", "above"))
        self.assertIn("def count (x : BitVec 64) : Nat :=\n  if branchTaken x then 2 else 3\n", below)
        self.assertIn("def count (x : BitVec 64) : Nat :=\n"
                      "  6 + (_root_.Test.Demo.pick.count (argument1_0 _root_.Test.Demo.pick.raw x)) + "
                      "(_root_.Test.Demo.pick.count (argument3_0 _root_.Test.Demo.pick.raw x))\n", top)
        first, second = (top[top.index(f"def argument{i}_0"):].split("\n\n")[0] for i in (1, 3))
        self.assertNotIn("child (", first)
        self.assertIn("let v1 : BitVec 64 := child (x)", second)
        self.assertIn("abbrev steps (s : State) : Nat := count s.regs.gpr[0]", top)
        # The statement says what the callee's code computes. It names no model but the caller's own.
        spec = top[top.index("def Spec"):].split("\n\n")[0]
        self.assertIn("∃ dst, Run E (steps s) s dst ∧ Recorded plan E (stackScope s) (steps s) s dst ∧", spec)
        self.assertNotIn("child", spec)
        # In the proof the second argument is written out from the first result, which is a variable there.
        closed = top[top.index("have closed :"):top.index("have total :")]
        self.assertRegex(closed, r"v3 = _root_\.Test\.Demo\.pick\.raw \(let v2 : BitVec 64 := .*v1.*; v2\)")
        # The caller of such a caller counts in the same way.
        self.assertIn("6 + (_root_.Test.Demo.top.count (argument3_0 _root_.Test.Demo.top.raw x))", above)
        self.assertEqual(made["Cases"].count("Run machine (steps start) start dst"), 3)
        # With a second callee of fixed length. The proof names its steps like the run does: `omega` does not unfold them.
        listings = {"bump": (0x1000, (ADD1, RET)), "pick": (0x1008, (CBZ, ADD1, RET)),
                    "mix": (0x1020, (SAVE, b(1, 0x1020, 0x1000, link=True), b(2, 0x1020, 0x1008, link=True), LOAD, RET))}
        mix = self.section(self.image(listings, cert("bump") + cert("pick") + framed("mix", 16)), "mix")
        total = re.search(r"have total : (.*) = steps s", mix)[1]
        self.assertRegex(total, r"^5 \+ \(_root_\.Test\.Demo\.bump\.steps\) \+ \(_root_\.Test\.Demo\.pick\.count \(")
        self.assertEqual(mix.count("(n := _root_.Test.Demo.bump.steps)"), 1)

    def test_callee_without_a_frame_uses_its_path_twice(self):
        """Its Spec follows from the theorem that the caller continues from, so no instruction is proved a second time."""
        wide, branch = (0xD2800005, ADD1, RET), (0xD2800005, 0xB4000060, ADD1, RET, TRIPLE, RET)     # movz x5, #0   cbz x0
        for name, words in (("a second register", wide), ("a branch", branch)):
            with self.subTest(name):
                listings = {"bump": (0x1000, words), "top": once(0x1040)}
                image = self.image(listings, cert("bump") + framed("top", 16))
                prove = self.section(image, "bump").split("theorem prove ")[1]
                self.assertIn("(before (f := scalarValue) (fun _ => rfl) (scope := fun _ => False) l good det start).finish", prove)
        # A leaf that writes no other register promises more, and keeps its own proof.
        exact = self.section(self.image({**BUMP, "top": once(0x1040)}, cert("bump") + framed("top", 16)), "bump")
        self.assertNotIn("(before (f := scalarValue)", exact)

    def test_two_ways_that_join_again(self):
        add2, over = 0x91000800, 0xB4000060    # add x0, x0, #2    cbz x0, the fourth instruction
        for name, words in (("two returns", (over, ADD1, RET, add2, RET)),
                            ("a jump over the second way", (over, ADD1, b(2, 0x1000, 0x1010), add2, RET)),
                            ("a jump back to the return", (over, ADD1, RET, add2, b(4, 0x1000, 0x1008)))):
            with self.subTest(name):
                self.image({"pick": (0x1000, words), "top": once(0x1020)}, cert("pick") + framed("top", 16))

    def test_frame_pointer_names_its_word(self):
        """After an exit that skips instructions, `mov x29, sp` is word 4, but the third step of its path."""
        skip = 0xB5000000 | 3 << 5    # cbnz x0, to the stack setup
        early = (skip, ADD1, RET, SAVE, FP, b(5, 0x1040, 0x1000, link=True), LOAD, RET)
        late = 0xB4000000 | 6 << 5    # cbz x0, to the last ret: here word and step are the same
        for why, word, words in (("exit skips", 4, early),
                                 ("exit at the end", 2, (late, SAVE, FP, b(3, 0x1040, 0x1000, link=True), LOAD, RET, RET))):
            with self.subTest(why=why):
                image = self.image({**BUMP, "top": (0x1040, words)}, cert("bump") + framed("top", 16))
                facts = re.findall(r"have write\d+ : .*setIfInBounds 29 \(IsaWitness\.Release\.Export\.KitL1\.addSubImmU .*", self.section(image, "top"))
                self.assertTrue(facts)
                for fact in facts:
                    self.assertEqual(re.findall(r"site img (\d+)", fact), [str(word)])

    def test_examples_use_the_declared_step_count(self):
        """A call is no branch: `steps` stays a number, also in the examples."""
        listings = {**BUMP, "thrice": once(0x1010), "again": once(0x1040, target=0x1010)}
        made = self.generate(listings, cert("bump") + framed("thrice", 16) + framed("again", 32),
                             author_module="Test.Author")
        self.assertEqual(made["Image"].count("abbrev steps : Nat :="), 3)
        self.assertNotIn("steps start)", made["Cases"])
        self.assertEqual(made["Cases"].count("Run machine steps start dst"), 3)

    def test_callee_with_its_own_frame(self):
        listings = {"id": (0x1000, SPILL), "top": (0x1020, (SAVE, b(1, 0x1020, 0x1000, link=True), LOAD, RET))}
        top = self.section(self.image(listings, framed("id", 16) + framed("top", 32)), "top")
        # The callee's 16 bytes lie below the 16 that the caller uses.
        self.assertIn("(b := (bottom s + BitVec.ofNat 64 (16*0))) (size := 16)", top)
        with self.assertRaisesRegex(Gap, "use 32 bytes below SP, the header says 16. Write frame 32"):
            self.image(listings, framed("id", 16) + framed("top", 16))


del KnownCallTests  # Run its tests in their own module only.

if __name__ == "__main__":
    unittest.main()
