# SPDX-License-Identifier: Apache-2.0
"""Search loops: roles, exits and list goals must follow the instructions, not a listing."""
import re
import unittest

from ..compose_cases import listing
from .compose import ENCODINGS, Gap, compose
from . import exit_witnesses
from .exit_fold import _value_goal, analyze, emit_reduction
from .exit_spec import Array, Scalar, Search
from .exit_value import Joined, Test
from .stated_names import BOUNDS_RULE, modules, unstated

NE, EQ = 1, 0


def search(arrays=((1, 0), (1, 1)), bound=2, scalars=(), end=False, result=0, bits=32, **kw):
    return Search(tuple(Array("ab"[i], w, r) for i, (w, r) in enumerate(arrays)),
                  tuple(Scalar(f"k{i}", b, r) for i, (b, r) in enumerate(scalars)),
                  bound, end, end and len(arrays) == 2, result, bits, **kw)


def plan(ops, abi, names=True):
    """The analysis. Every text that a test gets this way must state the names that it uses."""
    rows = listing(*ops, encodings=ENCODINGS)
    found = analyze(compose(rows, inputs=abi.inputs), abi)
    if names and (missing := unstated(*modules(rows, found), given=("Demo.f.certified",))):
        raise AssertionError(f"names that nobody states: {missing}")
    return found


def goal(ops, abi):
    return _value_goal(plan(ops, abi))[4]


def countdown(a=0, b=1, n=2, x=8, y=9, *, data=NE, latch=NE, result=0):
    """Subtract, leave on a difference, count down."""
    return [("cbz", 1, 7, n), ("ldrbPost", 1, a, x), ("ldrbPost", 1, b, y),
            ("subsShift", 0, 0, y, 0, x, x), ("condBranch", 4, data),
            ("subsImm", 1, n, n, 1, 0), ("condBranch", -5, latch),
            ("orr", 0, 0, 31, 0, 31, x), ("orr", 0, 0, x, 0, 31, result), ("ret", 30)]


def indexed(a=0, b=1, n=2, i=3, x=4, y=5, *, data=NE, latch=NE):
    """Shared index, a separate comparison and a subtraction after the exit."""
    return [("cbz", 1, 9, n), ("movz", 1, 0, 0, i), ("ldrbReg", i, 3, 0, a, x),
            ("ldrbReg", i, 3, 0, b, y), ("subsShift", 0, 0, y, 0, x, 31),
            ("condBranch", 6, data), ("addImm", 1, i, i, 1, 0),
            ("subsShift", 1, 0, i, 0, n, 31), ("condBranch", -6, latch),
            ("movz", 0, 0, 0, 0), ("ret", 30), ("subShift", 0, 0, y, 0, x, 0), ("ret", 30)]


def headed(a=0, b=1, n=2, x=8, y=9):
    """The count is tested before each element."""
    return [("cbz", 1, 8, n), ("ldrbPost", 1, a, x), ("subImm", 1, n, n, 1, 0),
            ("ldrbPost", 1, b, y), ("subShift", 0, 0, y, 0, x, x), ("cbz", 0, -5, x),
            ("orr", 0, 0, x, 0, 31, 0), ("ret", 30), ("orr", 0, 0, 31, 0, 31, 0), ("ret", 30)]


def find(key=2, mask=True):
    """Position of a byte. The key is masked in the setup."""
    setup = [("andImm", 0, 0, 0, 7, key, 9)] if mask else [("orr", 0, 0, key, 0, 31, 9)]
    return [("cbz", 1, 10, 1), ("movz", 1, 0, 0, 8), *setup, ("ldrbReg", 8, 3, 0, 0, 10),
            ("subsShift", 0, 0, 9, 0, 10, 31), ("condBranch", 7, EQ), ("addImm", 1, 8, 8, 1, 0),
            ("subsShift", 1, 0, 8, 0, 1, 31), ("condBranch", -5, NE),
            ("nop",), ("orr", 1, 0, 1, 0, 31, 0), ("ret", 30),
            ("orr", 1, 0, 8, 0, 31, 0), ("ret", 30)]


def after_match(last):
    """Find W2 in an array of 32-bit words. After the match compare the element with 9, then run `last`."""
    return [("cbz", 1, 6, 1), ("ldrPost", 0, 4, 0, 8), ("subsShift", 0, 0, 2, 0, 8, 31), ("condBranch", 5, EQ),
            ("subsImm", 1, 1, 1, 1, 0), ("condBranch", -4, NE), ("movz", 0, 0, 0, 0), ("ret", 30),
            ("subsImm", 0, 31, 8, 9, 0), last, ("ret", 30)]


def seek(final, *, first=(), read=(("ldrPost", 0, 4, 0, 8),), key=2, found=(("movz", 0, 0, 1, 0),),
         step=(), empty=None):
    """Find W2 in an array of 32-bit words. A match goes to `found`, a full search to `final`, no element to `empty`."""
    head = 1 + len(first)
    leave = head + len(read) + 1
    again = leave + len(step) + 2
    match = again + len(final) + 2
    return [("cbz", 1, match + len(found) + 1, 1), *first, *read, ("subsShift", 0, 0, key, 0, 8, 31),
            ("condBranch", match - leave, EQ), *step, ("subsImm", 1, 1, 1, 1, 0), ("condBranch", head - again, NE),
            *final, ("ret", 30), *found, ("ret", 30), *(empty or final), ("ret", 30)]


COMPARE = ("Exit.first2 (fun x y => x != y) (fun x y => (BitVec.setWidth 32 x) - "
           "(BitVec.setWidth 32 y)) 0#32 xs ys")


class SearchTests(unittest.TestCase):
    def test_same_goal_for_every_shape(self):
        for ops in (countdown(), indexed(), headed()):
            self.assertEqual(goal(ops, search()), COMPARE)
        self.assertTrue(plan(headed(), search()).headed)
        self.assertFalse(plan(countdown(), search()).headed)

    def test_select_after_search_exit(self):
        for tag, inc, inv in (("csel", "false", "false"), ("csinc", "true", "false"),
                              ("csinv", "false", "true"), ("csneg", "true", "true")):
            with self.subTest(tag=tag):
                ops = indexed()
                ops[11] = (tag, 0, 5, NE, 4, 0)
                reduction = emit_reduction(plan(ops, search()))
                self.assertIn(f"Exit.pickW {inc} {inv} 1#4", reduction)
                self.assertIn("if (x != y) then (BitVec.setWidth 32 x) else", goal(ops, search()))

    def test_renamed_registers(self):
        for make, extra in ((countdown, dict(x=12, y=11)), (indexed, dict(i=9, x=12, y=11)),
                            (headed, dict(x=12, y=11))):
            ops = make(a=5, b=3, n=6, **extra)
            abi = search(((1, 5), (1, 3)), 6)
            self.assertEqual(goal(ops, abi), COMPARE)
            with self.assertRaises(Gap):
                goal(ops, search())
        # Exchanging the declared arrays exchanges the elements in the value.
        self.assertIn("(BitVec.setWidth 32 y) - (BitVec.setWidth 32 x)",
                      goal(countdown(), search(((1, 1), (1, 0)))))

    def test_independent_order(self):
        ops = countdown()
        ops[1], ops[2] = ops[2], ops[1]
        self.assertEqual(goal(ops, search()), COMPARE)
        ops = indexed()
        ops[2], ops[3] = ops[3], ops[2]
        self.assertEqual(goal(ops, search()), COMPARE)
        ops = headed()
        ops[2], ops[3] = ops[3], ops[2]
        self.assertEqual(goal(ops, search()), COMPARE)

    def test_dependent_order(self):
        # Reading after the index moved would be the next element.
        ops = indexed()
        ops[2:7] = [ops[6], *ops[2:6]]
        ops[6] = ("condBranch", 5, NE)
        with self.assertRaisesRegex(Gap, "indexed by the visit number"):
            goal(ops, search())

    def test_branch_direction(self):
        # A reversed data branch is another function and must reach the author as such.
        for make in (countdown, indexed):
            self.assertIn("fun x y => x == y", goal(make(data=EQ), search()))
        # A reversed count branch leaves the loop after one visit.
        for make in (countdown, indexed):
            with self.assertRaisesRegex(Gap, "cannot read the test that ends this loop"):
                goal(make(latch=EQ), search())

    def test_wrong_constants(self):
        for ops, at, new, why in [
                (countdown(), 5, ("subsImm", 1, 2, 2, 2, 0), "tests|advance|count|termination|minimum"),
                (countdown(), 1, ("ldrbPost", 2, 0, 8), "advances by 2 bytes"),
                (indexed(), 1, ("movz", 1, 0, 1, 3), "loop bound"),
                (indexed(), 6, ("addImm", 1, 3, 3, 2, 0), "")]:
            ops[at] = new
            with self.subTest(at=at, new=new), self.assertRaisesRegex(ValueError, why):
                goal(ops, search())

    def test_scalar_argument(self):
        abi = search(((1, 0),), 1, ((8, 2),), bits=64)
        self.assertEqual(goal(find(), abi), "(BitVec.ofNat 64 (xs.findIdx (fun x => x == k0)))")
        with self.assertRaisesRegex(Gap, "cannot show that the exit test uses only the declared bits"):
            goal(find(mask=False), abi)
        # A 32-bit argument has no undeclared bits in a 32-bit comparison.
        wide = search(((1, 0),), 1, ((32, 2),), bits=64)
        self.assertIn("(BitVec.setWidth 32 x) == k0", goal(find(mask=False), wide))

    def test_select_declared_arguments(self):
        """A 32-bit choice reads exactly the declared bits of 32-bit arguments. Lean proves it by Exit.low32."""
        abi = search(((4, 0),), 1, ((32, 2), (32, 3)))
        for tag, other in (("csel", "k1"), ("csinc", "(k1 + 1#32)"), ("csinv", "(~~~k1)"), ("csneg", "((~~~k1) + 1#32)")):
            for code, test in ((EQ, "(x == 9#32)"), (NE, "(x != 9#32)"), (11, "(BitVec.slt x 9#32)")):
                with self.subTest(tag=tag, code=code):
                    ops = after_match((tag, 0, 3, code, 2, 0))
                    self.assertEqual(goal(ops, abi), "Exit.first (fun x => x == k0) "
                                     f"(fun x => if {test} then k0 else {other}) 0#32 xs")
        text = emit_reduction(plan(after_match(("csel", 0, 3, EQ, 2, 0)), abi))
        self.assertIn("simp only [← Exit.low32 (raw0 s), ← Exit.low32 (raw1 s)] at q9", text)

    def test_undeclared_bits(self):
        """A refusal for undeclared bits claims no fault, and it points to the declared widths first."""
        why = ("the tool cannot show that the returned value uses only the declared bits of the arguments. "
               "Check first that each argument is declared with the width that the code uses. "
               "If it is, this is a limit of the tool, not a fault found in your function")
        # CSEL W0, W2, W3 reads bits 8 or 16 to 31 of an argument that is declared with 8 or 16 bits.
        for bits in (8, 16):
            for keys, last in ((((32, 2), (bits, 3)), ("csel", 0, 3, EQ, 2, 0)),
                               (((32, 2), (bits, 3)), ("csel", 0, 2, EQ, 3, 0))):
                with self.subTest(bits=bits, last=last), self.assertRaisesRegex(Gap, why):
                    goal(after_match(last), search(((4, 0),), 1, keys))
        # These values do depend on the upper halves. Here the declared width is the thing to check.
        for last in (("csel", 1, 3, EQ, 2, 0), ("ubfm", 1, 1, 32, 63, 2, 0)):
            with self.subTest(last=last), self.assertRaisesRegex(Gap, why):
                goal(after_match(last), search(((4, 0),), 1, ((32, 2), (32, 3)), bits=64))

    def test_claims_nothing_about_the_function(self):
        """Each refused function is a right search. The message may say only what the tool could not show."""
        zero, start, index = ("movz", 0, 0, 0, 0), ("movz", 1, 0, 0, 3), ("addImm", 1, 3, 3, 1, 0)
        word, wide = search(((4, 0),), 1, ((32, 2),)), search(((4, 0),), 1, ((32, 2),), bits=64)
        end = "this is a limit of the tool, not a fault found in your function"
        cases = [
            ("X4 changes in the loop, and the tool cannot show that it is an array pointer, a 64-bit index", word,
             seek((zero,), first=(("movz", 0, 0, 0, 4),), step=(("addImm", 0, 4, 4, 1, 0),),
                  found=(("orr", 0, 0, 4, 0, 31, 0),))),
            # return p - start
            ("the returned value is independent of the address of an array. If the function returns the address", wide,
             seek((zero,), first=(("orr", 1, 0, 0, 0, 31, 9),), found=(("subShift", 1, 0, 9, 0, 0, 0),))),
            ("X0 changes by exactly one element per visit or stays the same", word,
             seek((zero,), step=(("addImm", 1, 0, 0, 8, 0), ("subImm", 1, 0, 0, 8, 0)))),
            ("X2 changes by exactly one element per visit or stays the same", word,
             seek((zero,), step=(("addImm", 1, 2, 2, 1, 0), ("subImm", 1, 2, 2, 1, 0)))),
            ("the exit test is independent of the position and of the number", word,
             seek((zero,), first=(start,), step=(index,), key=9,
                  read=(("subShift", 0, 0, 3, 0, 3, 9), ("addShift", 0, 0, 2, 0, 9, 9), ("ldrPost", 0, 4, 0, 8)))),
            ("is independent of the last element. Check that the function then returns a value", word,
             seek((("subShift", 0, 0, 8, 0, 8, 0),), empty=(zero,))),
            ("cannot show what the function returns after a full search without a match", wide,
             seek((("subShift", 1, 0, 9, 0, 9, 0),), first=(start,), step=(index,), empty=(zero,),
                  read=(("ldrPost", 0, 4, 0, 8), ("orr", 1, 0, 3, 0, 31, 9)))),
            # The count is zero for empty input.
            (r"for empty input the tool found .*xs\.length.*, for a full search without a match 0#32, and it", word,
             seek((zero,), empty=(("orr", 0, 0, 1, 0, 31, 0),))),
            ("this address is the current element of a declared array", word,
             seek((zero,), read=(("addImm", 1, 9, 0, 8, 0), ("subImm", 1, 9, 9, 8, 0), ("ldrPost", 0, 4, 9, 8)),
                  step=(("addImm", 1, 0, 0, 4, 0),)))]
        for why, abi, ops in cases:
            with self.subTest(why=why), self.assertRaisesRegex(Gap, f"(?i){why}.*{end}"):
                goal(ops, abi)
        # Here the last element is never compared, and the message says what to check.
        ops = [("cbz", 1, 8, 1), ("ldrPost", 0, 4, 0, 8), ("subsImm", 1, 1, 1, 1, 0), ("condBranch", 5, EQ),
               ("subsShift", 0, 0, 2, 0, 8, 31), ("condBranch", -4, NE), ("movz", 0, 0, 1, 0), ("ret", 30),
               zero, ("ret", 30)]
        with self.assertRaisesRegex(Gap, f"before it has compared the last element. If that is right, {end}"):
            goal(ops, word)

    def test_values_after_a_full_search(self):
        """The message about this value lists what is accepted. Each kind is accepted here, for empty input, too."""
        word, wide = search(((4, 0),), 1, ((32, 2),)), search(((4, 0),), 1, ((32, 2),), bits=64)
        kept, one = ("orr", 1, 0, 1, 0, 31, 9), ("movz", 1, 0, 1, 0)
        for abi, final, want in [
                (word, ("movz", 0, 0, 7, 0), "7#32"),
                (word, ("orr", 0, 0, 2, 0, 31, 0), "k0"),
                (word, ("addImm", 0, 0, 2, 3, 0), "(k0 + 3#32)"),
                (wide, ("orr", 1, 0, 9, 0, 31, 0), "(BitVec.ofNat 64 xs.length)"),
                (wide, ("addImm", 1, 0, 9, 1, 0), "((BitVec.ofNat 64 xs.length) + 1#64)")]:
            with self.subTest(want=want):
                # The copy of the count is made before the test for empty input.
                ops = [kept, *seek((final,), found=(one,))]
                hit = "1#64" if abi is wide else "1#32"
                self.assertEqual(goal(ops, abi), f"Exit.first (fun x => x == k0) (fun x => {hit}) {want} xs")

    def test_refusals(self):
        cases = []
        # A running total next to the search.
        total = countdown()
        total[4] = ("condBranch", 5, NE)
        total[5:5] = [("addShift", 1, 0, 9, 0, 10, 10)]
        total[0], total[7] = ("cbz", 1, 8, 2), ("condBranch", -6, NE)
        total[0:0] = [("movz", 1, 0, 0, 10)]
        cases.append((total, search(), "Accumulators are not supported"))
        # The address of the match.
        pointer = headed()
        pointer[6] = ("orr", 1, 0, 0, 0, 31, 0)
        cases.append((pointer, search(bits=64), "independent of the address of an array"))
        # Sign of the difference, which is not an order.
        cases.append((indexed(data=4), search(), "sign or overflow"))
        # Only one array was declared.
        cases.append((countdown(), search(((1, 0),)), "unbound|not set"))
        # Elements are wider than the declared type or the reverse.
        cases.append((countdown(), search(((2, 0), (2, 1))), "2-byte elements"))
        # A store is not part of a read-only search.
        store = headed()
        store[3] = ("strbPost", 1, 1, 9)
        cases.append((store, search(), ""))
        for ops, abi, why in cases:
            with self.subTest(why=why), self.assertRaisesRegex(ValueError, why):
                goal(ops, abi)

    def test_orders(self):
        # The branch leaves the loop. Each condition keeps its own meaning and width.
        for code, test in [(2, "decide (y ≤ x)"), (3, "decide (x < y)"), (8, "decide (y < x)"),
                           (9, "decide (x ≤ y)")]:
            self.assertIn(f"(fun x y => {test})", goal(indexed(data=code), search()))
        for code, test in [(10, "sle {y} {x}"), (11, "slt {x} {y}"), (12, "slt {y} {x}"), (13, "sle {x} {y}")]:
            text = test.format(x="(BitVec.setWidth 32 x)", y="(BitVec.setWidth 32 y)")
            self.assertIn(f"(fun x y => BitVec.{text})", goal(indexed(data=code), search()))

    def test_sign_bit(self):
        def negative(bit, tag="tbnz", load=("ldrPost", 0, 4, 0, 8)):
            return [("cbz", 1, 5, 1), load, (tag, 0, bit, 5, 8), ("subsImm", 1, 1, 1, 1, 0),
                    ("condBranch", -3, NE), ("orr", 0, 0, 31, 0, 31, 0), ("ret", 30),
                    ("movz", 0, 0, 1, 0), ("ret", 30)]
        words, octets = search(((4, 0),), 1), search(((1, 0),), 1)
        self.assertIn("(fun x => BitVec.slt x 0#32)", goal(negative(31), words))
        self.assertIn("(fun x => BitVec.getLsbD x 3)", goal(negative(3), words))
        self.assertIn("(fun x => !BitVec.getLsbD x 3)", goal(negative(3, "tbz"), words))
        byte = ("ldrbPost", 1, 0, 8)
        self.assertIn("(fun x => BitVec.slt x 0#8)", goal(negative(7, load=byte), octets))

    def test_pointer_results(self):
        def seek(last):
            return [("cbz", 1, 6, 1), ("ldrbU", 0, 0, 9), ("subsImm", 0, 31, 9, 5, 0),
                    ("condBranch", 5, EQ), ("addImm", 1, 0, 0, 1, 0), ("subsImm", 1, 1, 1, 1, 0),
                    ("condBranch", -5, NE), last, ("ret", 30)]
        # Leave by fallthrough on exhaustion and by the branch on a match.
        ops = seek(("orr", 1, 0, 31, 0, 31, 0))
        ops[0] = ("cbz", 1, 7, 1)
        one = dict(arrays=((1, 0),), bound=1, bits=64, pointer=0)
        self.assertEqual(goal(ops, search(**one, null=True)), "(xs.findIdx? (fun x => x == 5#8))")
        with self.assertRaisesRegex(Gap, "the end of the array"):
            goal(ops, search(**one))
        ops[7] = ("nop",)
        self.assertEqual(goal(ops, search(**one)), "(xs.findIdx (fun x => x == 5#8))")
        with self.assertRaisesRegex(Gap, "to be null"):
            goal(ops, search(**one, null=True))
        # One element past the match.
        ops[3:5] = [("addImm", 1, 0, 0, 1, 0), ("condBranch", 4, EQ)]
        with self.assertRaisesRegex(Gap, "address of the matching element"):
            goal(ops, search(**one))

    def test_final_value_must_match_empty_input(self):
        ops = indexed()
        ops[0] = ("cbz", 1, 13, 2)
        ops += [("movz", 0, 0, 7, 0), ("ret", 30)]
        with self.assertRaisesRegex(Gap, "cannot show that these are the same value"):
            goal(ops, search())

    def test_reduction(self):
        text = emit_reduction(plan(countdown(), search()))
        for part in ("Exit.guarded", "Recorded plan E", "Input s xs ys", "same : xs.length = ys.length",
                     "(datum : (x != y) = false)", "Exit.steps 4 1 6 6 9 xs.length",
                     "⟨[.array 0 (.length 2), .array 1 (.length 2)], .value 0, 0⟩"):
            self.assertIn(part, text)
        self.assertNotIn("sorry", text)
        # Each path first compares its own words with the imported listing.
        self.assertEqual(text.count("belong to another program"), 5)
        text = emit_reduction(plan(headed(), search()))
        self.assertIn("Exit.headed", text)
        self.assertIn("Exit.headSteps 0 6 8 3 xs.length", text)


def joined(*middle, leave=EQ, load=("ldrPost", 0, 4, 0, 8), out=("movz", 0, 0, 1, 0), last=("movz", 0, 0, 0, 0)):
    """One array of words in X0 with its length in X1. The flags of `middle` decide the exit."""
    n = len(middle)
    return [("cbz", 1, n+5, 1), load, *middle, ("condBranch", 5, leave), ("subsImm", 1, 1, 1, 1, 0),
            ("condBranch", -n-3, NE), last, ("ret", 30), out, ("ret", 30)]


def wide_text():
    """Two texts: leave at the first zero or difference (wcsncmp)."""
    return [("cbz", 1, 9, 2), ("ldrPost", 0, 4, 0, 3), ("ldrPost", 0, 4, 1, 4), ("subsImm", 0, 31, 3, 0, 0),
            ("ccmpReg", 0, 3, NE, 4, 0), ("condBranch", 6, NE), ("subsImm", 1, 2, 2, 1, 0),
            ("condBranch", -6, NE), ("nop",), ("movz", 0, 0, 0, 0), ("ret", 30),
            ("subsShift", 0, 0, 4, 0, 3, 31), ("csinc", 0, 31, 9, 31, 0), ("ret", 30)]


class JoinedTests(unittest.TestCase):
    """Exit tests of several comparisons: CMP, CMN or TST, then CCMP or CCMN."""
    K, L = ("subsShift", 0, 0, 2, 0, 8, 31), lambda *a: ("ccmpReg", 0, 3, *a)
    abi = search(((4, 0),), 1, ((32, 2), (32, 3)))

    def hit(self, *middle, abi=None, **kw):
        text = goal(joined(*middle, **kw), abi or self.abi)
        return text.removeprefix("Exit.first (fun x => ").partition(") (fun x => 1#32)")[0]

    def test_two_arrays(self):
        self.assertIn("Exit.first2 (fun x y => (x == 0#32) || (y != x))",
                      goal(wide_text(), search(((4, 0), (4, 1)))))

    def test_fallback_decides_and_or(self):
        L = JoinedTests.L
        # Fallback 4 sets Z, so it satisfies EQ. Fallback 0 does not.
        self.assertEqual(self.hit(self.K, L(NE, 8, 4)), "(x == k0) || (x == k1)")
        self.assertEqual(self.hit(self.K, L(NE, 8, 0)), "(x != k0) && (x == k1)")
        self.assertEqual(self.hit(self.K, L(EQ, 8, 4), leave=NE), "(x == k0) && (x != k1)")
        self.assertEqual(self.hit(self.K, L(EQ, 8, 0), leave=NE), "(x != k0) || (x != k1)")

    def test_every_fallback(self):
        # The formula agrees with the machine for all 16 fallbacks and all supported conditions.
        def order(a, b):
            n, z = (a - b) >> 31 & 1, a == b
            c, v = a >= b, ((a ^ b) & (a ^ a - b)) >> 31 & 1
            return n << 3 | z << 2 | c << 1 | v
        from .compare_value import holds
        keys = {"k0": 5, "k1": 0x80000001}
        for leave in (0, 1, 2, 3, 8, 9, 10, 11, 12, 13):
            for under in (1, 3, 12):
                for back in range(16):
                    p = plan(joined(self.K, JoinedTests.L(under, 8, back), leave=leave), self.abi, names=back in (0, 15))
                    hit = exit_witnesses._evaluator(p)
                    for x in (4, 5, 6, 0x80000000, 0x80000001, 0x80000002):
                        first = order(x, keys["k0"])
                        flags = order(x, keys["k1"]) if holds(under, first) else back
                        env = {n: exit_witnesses.Bits(v, 32) for n, v in dict(keys, x=x).items()}
                        self.assertEqual(bool(hit(env)), holds(leave, flags), (leave, under, back, x))

    def test_chain(self):
        abi = search(((4, 0),), 1, ((32, 2), (32, 3), (32, 4)))
        L = JoinedTests.L
        text = self.hit(self.K, L(NE, 8, 4), ("ccmpReg", 0, 4, NE, 8, 4), abi=abi)
        self.assertEqual(text, "((x == k0) || (x == k1)) || (x == k2)")
        text = self.hit(self.K, L(NE, 8, 4), ("ccmpReg", 0, 4, EQ, 8, 4), abi=abi, leave=NE)
        self.assertEqual(text, "((x == k0) || (x == k1)) && (x != k2)")

    def test_immediate_negative_and_mask(self):
        self.assertEqual(self.hit(self.K, ("ccmpImm", 0, 7, NE, 8, 4)), "(x == k0) || (x == 7#32)")
        self.assertEqual(self.hit(self.K, ("ccmnImm", 0, 7, NE, 8, 4)), "(x == k0) || (x == 4294967289#32)")
        self.assertEqual(self.hit(("addsImm", 0, 31, 8, 1, 0), ("ccmpImm", 0, 7, NE, 8, 4)),
                         "(x == 4294967295#32) || (x == 7#32)")
        self.assertEqual(self.hit(("andsImm", 0, 0, 0, 1, 8, 31), JoinedTests.L(EQ, 8, 0), abi=self.abi),
                         "((x &&& 3#32) == 0#32) && (x == k1)")

    def test_widths_and_signs(self):
        wide = search(((8, 0),), 1, ((64, 2), (64, 3)))
        text = self.hit(("subsShift", 1, 0, 2, 0, 8, 31), ("ccmpReg", 1, 3, 13, 8, 0), leave=11,
                        load=("ldrPost", 1, 8, 0, 8), abi=wide)
        self.assertEqual(text, "(BitVec.sle x k0) && (BitVec.slt x k1)")
        byte = search(((1, 0),), 1, ((32, 2), (32, 3)))
        text = self.hit(("subsImm", 0, 31, 8, 9, 0), ("ccmpImm", 0, 3, 8, 8, 0), leave=9,
                        load=("ldrbPost", 1, 0, 8), abi=byte)
        # Fallback 0 has no carry, so it satisfies LS.
        self.assertEqual(text, "decide (x ≤ 9#8) || decide (x ≤ 3#8)")

    def test_later_uses_judge_the_fallback_again(self):
        # Fallback 6 satisfies HS and not HI.
        ops = joined(self.K, JoinedTests.L(NE, 8, 6), leave=2, out=("csinc", 0, 31, 9, 31, 0))
        text = goal(ops, self.abi)
        self.assertIn("(fun x => (x == k0) || decide (k1 ≤ x))", text)
        self.assertIn("if ((x == k0) || decide (x ≤ k1)) then 0#32 else 1#32", text)

    def test_lemmas_only_for_joined_tests(self):
        text = emit_reduction(plan(joined(self.K, JoinedTests.L(NE, 8, 4)), self.abi))
        self.assertEqual(text.count("theorem joinedOr"), 1)
        self.assertIn("(datum : ((x == k0) || (x == k1)) = false)".replace("k0", "(key0 s)").replace("k1", "(key1 s)"), text)
        self.assertNotIn("theorem joined", emit_reduction(plan(countdown(), search())))

    def behind(self, *chain, middle=None, leave=EQ, cond=NE):
        """A CSET behind the exit reads the flags of `chain`. The exit test is `middle`."""
        ops = joined(*(middle or [self.K]), leave=leave)
        return [*ops[:-2], *chain, ("csinc", 0, 31, cond, 31, 0), ("ret", 30)]

    def test_joined_only_behind_the_exit(self):
        nine, L = ("subsImm", 0, 31, 8, 9, 0), JoinedTests.L
        both = [self.K, L(NE, 8, 4)]
        for chain, middle, leave, used, shown in (
                ([nine, L(NE, 8, 4)], None, EQ, "And", "(x != 9#32) && (x != k1)"),
                ([nine, L(EQ, 8, 0)], None, EQ, "Or", "(x != 9#32) || (x != k1)"),
                ([nine, L(EQ, 8, 0)], both, EQ, "Or", "(x != 9#32) || (x != k1)")):
            with self.subTest(used=used, middle=middle):
                found = plan(self.behind(*chain, middle=middle, leave=leave), self.abi)
                self.assertEqual(isinstance(found.hit, Joined), middle is not None)
                text = emit_reduction(found)
                self.assertIn(f"theorem joined{used} ", text)
                self.assertEqual(text.count("theorem joinedOr"), 1)
                self.assertIn(shown, _value_goal(found)[4])

    def test_joined_only_on_the_count_exit(self):
        ops = [("cbz", 1, 6, 1), ("ldrPost", 0, 4, 0, 8), self.K, ("condBranch", 7, EQ), ("subsImm", 1, 1, 1, 1, 0),
               ("condBranch", -4, NE), ("subsImm", 0, 31, 2, 9, 0), ("ccmpReg", 0, 3, NE, 2, 4),
               ("csinc", 0, 31, NE, 31, 0), ("ret", 30), ("movz", 0, 0, 5, 0), ("ret", 30)]
        found = plan(ops, self.abi)
        self.assertNotIsInstance(found.hit, Joined)
        self.assertEqual(emit_reduction(found).count("theorem joinedAnd "), 1)
        self.assertIn("if ((k0 != 9#32) && (k0 != k1)) then 0#32 else 1#32", _value_goal(found)[4])

    def test_joined_exit_and_a_choice_of_two_arguments(self):
        """Each half alone was refused before: the joined test, and the 32-bit choice of two 32-bit arguments."""
        both, order = [self.K, JoinedTests.L(NE, 8, 4)], ("subsShift", 0, 0, 3, 0, 2, 31)
        # if (x == k0 || x == k1) return k0 <= k1 ? k0 : k1;
        ops = joined(*both)
        text = goal([*ops[:-2], order, ("csel", 0, 3, 9, 2, 0), ("ret", 30)], self.abi)
        self.assertIn("(fun x => (x == k0) || (x == k1)) (fun x => if decide (k0 ≤ k1) then k0 else k1) 0#32", text)
        # The choice reads the joined flags again. Fallback 4 has no carry, so HS fails for it.
        for cond, shown in ((EQ, "(x == k0) || (x == k1)"), (2, "(x != k0) && decide (k1 ≤ x)")):
            text = goal([*ops[:-2], ("csel", 0, 3, cond, 2, 0), ("ret", 30)], self.abi)
            self.assertIn(f"(fun x => if ({shown}) then k0 else k1) 0#32", text)

    def test_flags_read_twice_behind_the_exit(self):
        ops = self.behind(("subsImm", 0, 31, 8, 9, 0), JoinedTests.L(NE, 8, 4), ("csinc", 0, 31, EQ, 31, 6))
        ops[-1:] = [("addShift", 0, 0, 6, 1, 0, 0), ("ret", 30)]
        text = emit_reduction(plan(ops, self.abi))
        self.assertIn("joinedAnd (", text)
        self.assertIn("joinedOr (", text)
        self.assertEqual(text.count("theorem joined"), 2)

    def test_missing_name_is_seen(self):
        rows = listing(*self.behind(("subsImm", 0, 31, 8, 9, 0), JoinedTests.L(NE, 8, 4)), encodings=ENCODINGS)
        texts = modules(rows, analyze(compose(rows, inputs=self.abi.inputs), self.abi))
        given = ("Demo.f.certified",)
        self.assertEqual(unstated(*texts, given=given), {})
        self.assertIn("Demo.f.certified", unstated(*texts))
        for name in ("joinedAnd", "skipPath", "key1", "Head", "steps", "Input.inside0"):
            with self.subTest(name=name):
                cut = [re.sub(rf"\b(theorem|def|abbrev) {re.escape(name)}\b", r"\1 other", t) for t in texts]
                self.assertNotEqual(cut, texts)
                self.assertTrue(any(name.split(".")[-1] in n for n in unstated(*cut, given=given)), name)
        used = texts[1].replace("Exit.pickW", "Exit.pickQ")
        self.assertIn("Exit.pickQ", unstated(texts[0], used, *texts[2:], given=given))
        # The local rule for bounds is let through letter by letter. Another one is read like the rest.
        # Once in each outer namespace, directly behind its first line. Before it, the name of the rule would lie outside of
        # the program (gate C-generic).
        self.assertEqual(re.findall(rf"(?m)^(.*)\n{re.escape(BOUNDS_RULE)}$", texts[0]),
                         ["namespace N", "namespace N", "namespace N.Demo.f"])
        self.assertEqual(texts[0].count(BOUNDS_RULE), 3)
        for new in (BOUNDS_RULE.replace("decide", "decideQ"), BOUNDS_RULE + "\nlocal macro_rules | `(tactic| other) => `(tactic| lemmaQ)"):
            with self.subTest(rule=new):
                self.assertTrue(any(n.endswith("Q") for n in unstated(texts[0].replace(BOUNDS_RULE, new), *texts[1:], given=given)))

    def test_refusals(self):
        L, bad = JoinedTests.L, []
        bad.append((joined(self.K, L(NE, 8, 4), leave=4), "sign or overflow"))
        bad.append((joined(self.K, L(4, 8, 4)), "sign or overflow"))
        bad.append((joined(self.K, L(14, 8, 4)), "condition AL"))
        bad.append((joined(self.K, ("ccmnImm", 0, 0, NE, 8, 4)), "unsupported comparison form"))
        # A comparison with a negative number alone stays outside.
        bad.append((joined(("addsImm", 0, 31, 8, 1, 0)), "unsupported comparison form"))
        # The failed test does not simply pin the last element.
        bad.append(([("movz", 0, 0, 0, 8), *joined(self.K, L(NE, 8, 4), last=("orr", 0, 0, 8, 0, 31, 0))],
                    "independent of the last element"))
        # The count is part of the conditional comparison.
        ops = joined(self.K, ("ccmpReg", 1, 1, NE, 1, 4))
        bad.append((ops, "joins the count"))
        for ops, why in bad:
            with self.subTest(why=why), self.assertRaisesRegex(Gap, why):
                goal(ops, self.abi)

    def test_halves_are_whole_arguments(self):
        """`decide (p)` without parentheses would be two arguments of the lemma."""
        def group(text, at):
            self.assertEqual(text[at], "(", text[at:])
            depth = 0
            for j in range(at, len(text)):
                depth += (text[j] == "(") - (text[j] == ")")
                if not depth:
                    return j + 1
            self.fail("open parenthesis")
        leaves = [Test(rel, "x", "3" if "bit" in rel else "y") for rel in
                  ("eq", "ne", "le", "lt", "sle", "slt", "bit", "nobit")]
        tests = [Joined(op, a, b) for op in ("&&", "||") for a in leaves for b in leaves]
        tests += [Joined(op, a, b) for op in ("&&", "||") for t in tests[:128] for z in leaves[2:4]
                  for a, b in ((t, z), (z, t))]
        for t in tests:
            self.assertEqual(t.negate().negate(), t)
            text = t.opposite()
            for rule in ("Bool.not_or ", "Bool.not_and "):
                at = text.find(rule)
                while at >= 0:
                    end = group(text, at + len(rule))
                    self.assertEqual(text[end], " ")
                    self.assertEqual(text[group(text, end + 1)], ")")
                    at = text.find(rule, end)


def signed_bytes(*middle, leave):
    """One array of signed bytes. The flags of `middle` decide the exit."""
    return joined(*middle, leave=leave, load=("ldrsbPost", 1, 1, 0, 8))


class ExampleTests(unittest.TestCase):
    """The concrete example: scalar arguments, one element that goes on and one that leaves."""
    abi = search(((1, 0),), 1, ((32, 2), (32, 3)))
    K = ("subsShift", 0, 0, 2, 0, 8, 31)

    def check(self, p):
        keys, on, out = exit_witnesses._examples(p)
        hit, s = exit_witnesses._evaluator(p), p.search
        for item, want in ((on, False), (out, True)):
            env = {f"k{j}": exit_witnesses.Bits(k, a.bits) for j, (k, a) in enumerate(zip(keys, s.scalars))}
            env |= {v: exit_witnesses.Bits(z, 8*a.width) for v, z, a in zip("xy", item, s.arrays)}
            self.assertTrue(all(0 <= k < 1 << a.bits for k, a in zip(keys, s.scalars)))
            self.assertEqual(bool(hit(env)), want)
        return keys

    def test_signed_byte(self):
        # 128 is above every signed byte.
        for leave in (10, 12):
            self.assertNotEqual(self.check(plan(signed_bytes(self.K, leave=leave), self.abi)), [128, 129])
        self.check(plan(signed_bytes(self.K, ("ccmpReg", 0, 3, 11, 8, 0), leave=12), self.abi))
        # Only a negative argument lets the loop go on and leave.
        self.check(plan(signed_bytes(self.K, ("ccmpImm", 0, 0, 11, 8, 0), leave=10), self.abi))

    def test_usual_values_first(self):
        self.assertEqual(self.check(plan(joined(self.K), JoinedTests.abi)), [128, 129])

    def test_message_without_scalar_arguments(self):
        # No unsigned number is below zero (LO).
        ops = joined(("subsImm", 0, 31, 8, 0, 0), leave=3, load=("ldrbPost", 1, 0, 8))
        with self.assertRaises(ValueError) as caught:
            exit_witnesses._examples(plan(ops, search(((1, 0),), 1)))
        self.assertEqual(str(caught.exception),
                         "the tool tried some inputs and did not find both an example where the loop leaves early and one where "
                         "it goes on. Such inputs can still exist. This is a limit of the tool, not a fault found in your function.")

    def test_message_names_the_values(self):
        # x < 0 and x >= 5 (signed) never holds.
        p = plan(signed_bytes(("subsImm", 0, 31, 8, 0, 0), ("ccmpImm", 0, 5, 11, 8, 8), leave=10), self.abi)
        self.assertEqual(str(p.hit), "((BitVec.slt x 0#8) && (BitVec.sle 5#8 x))")
        with self.assertRaises(ValueError) as caught:
            exit_witnesses._examples(p)
        self.assertEqual(str(caught.exception),
                         "the tool tried some inputs and did not find both an example where the loop leaves early and one where "
                         "it goes on. Such inputs can still exist. This is a limit of the tool, not a fault found in your function. "
                         "Values tried for the scalar arguments (shown as unsigned numbers): "
                         "0, 1, 5, 7, 128, 129, 4294967288, 4294967294, 4294967295.")
