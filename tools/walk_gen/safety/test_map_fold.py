# SPDX-License-Identifier: Apache-2.0
"""Element-wise writes over renamed, reordered and mutated instruction listings."""
from dataclasses import replace
import unittest

from ..compose_cases import compare, copy, fill, listing
from . import map_spec, write_spec
from .compose import ENCODINGS, Gap, compose
from .map_fold import analyze, emit_reduction, result_term
from .map_spec import Map, Operand


def program(ops, abi):
    inputs = {x.reg: f"arg{x.index}" for x in abi.args} | {abi.bound: "n"}
    return compose(listing(*ops, encodings=ENCODINGS), inputs=inputs,
                   count_reg=None if abi.end else abi.bound)


def plan(ops, abi):
    return analyze(program(ops, abi), abi)


def shape(view, bits, *more, dst=0, bound=2, returns=False, end=False):
    return Map((Operand(0, view, bits, dst), *more), bound, end, returns)


def source(index, bits, reg, same=False):
    return Operand(index, "ro", bits, reg, same)


def xor(buf=0, key=1, n=2, i=3, x=4, y=5):
    """GCC: a fixed base, a growing index and a comparison with the count."""
    return [("cbz", 1, 9, n), ("movz", 1, 0, 0, i), ("ldrbReg", i, 3, 0, buf, x), ("ldrbReg", i, 3, 0, key, y),
            ("eorShift", 0, 0, y, 0, x, x), ("strbReg", i, 3, 0, buf, x), ("addImm", 1, i, i, 1, 0),
            compare(n, i), ("condBranch", -6, 1), ("ret", 30)]


def walk(op, buf=0, n=1, x=8):
    """Clang: a post-indexed cursor and a falling count."""
    return [("cbz", 1, 6, n), ("ldrU", 0, 0, buf, x), ("subsImm", 1, n, n, 1, 0), op(x),
            ("strPost", 0, 4, buf, x), ("condBranch", -4, 1), ("ret", 30)]


def falling(p=0, n=1, cell=31):
    """GCC: store at the decremented count until it is zero."""
    return [("cbz", 1, 4, n), ("subImm", 1, n, n, 1, 0), ("strReg", 0, n, 3, 1, p, cell),
            ("cbnz", 1, -2, n), ("ret", 30)]


XOR = shape("rw", 8, source(1, 8, 1))
WALK = shape("rw", 32, bound=1)


def seven(x):
    return ("addImm", 0, x, x, 7, 0)


class MapTests(unittest.TestCase):
    def refuse(self, ops, abi, reason):
        with self.assertRaisesRegex(Gap, reason):
            plan(ops, abi)

    def test_claims_nothing_about_the_function(self):
        """The first two store a value of the allowed kind that the tool has no term for."""
        limit = [("cbz", 1, 7, 1), ("ldrU", 0, 0, 0, 8), ("subsShift", 0, 0, 2, 0, 8, 31), ("csel", 0, 2, 9, 8, 8),
                 ("strPost", 0, 4, 0, 8), ("subsImm", 1, 1, 1, 1, 0), ("condBranch", -5, 1), ("ret", 30)]
        index = [("cbz", 1, 6, 1), ("movz", 1, 0, 0, 3), ("strReg", 0, 3, 3, 1, 0, 3), ("addImm", 1, 3, 3, 1, 0),
                 compare(1, 3), ("condBranch", -3, 1), ("ret", 30)]
        for name, ops, abi in (
                ("x > m ? m : x", limit, shape("rw", 32, Operand(1, "scalar", 32, 2), bound=1)),
                ("x >> 3, signed", walk(lambda x: ("sbfm", 0, 0, 3, 31, x, x)), WALK),
                ("i", index, shape("wo", 32, bound=1))):
            with self.subTest(name):
                self.refuse(ops, abi, "the tool cannot show that the stored value is computed only from the elements "
                            "of this visit, the number arguments and fixed numbers. If it is, this is a limit of the tool, "
                            "not a fault found in your function")

    def test_values(self):
        for ops, abi, term, down in (
                (xor(), XOR, "List.zipWith (fun e0 e1 => e0 ^^^ e1) l0 l1", False),
                (walk(seven), WALK, "l0.map (fun e0 => e0 + 7#32)", False),
                (walk(lambda x: ("orn", 0, 0, x, 0, 31, x)), WALK, "l0.map (fun e0 => ~~~e0)", False),
                (walk(lambda x: ("ubfm", 0, 0, 4, 31, x, x)), WALK, "l0.map (fun e0 => e0 >>> (4 : Nat))", False),
                (falling(), shape("wo", 32, bound=1), "List.replicate count (0#32 : BitVec 32)", True),
                (copy(), shape("wo", 8, source(1, 8, 6), dst=7, bound=3, returns=True), "l1", False),
                (copy(True), shape("wo", 8, source(1, 8, 6), dst=7, bound=3, returns=True), "l1", False),
                (fill(), shape("wo", 8, Operand(1, "scalar", 8, 3), dst=4, bound=7, returns=True),
                 "List.replicate count (v1 : BitVec 8)", True)):
            with self.subTest(term):
                p = plan(ops, abi)
                self.assertEqual((result_term(p, ""), p.down), (term, down))
                text = emit_reduction(p, abi.lean_abi)
                for part in ("Loop.joinReturn", "StoreLoop.Mapped", "Recorded plan E", "shape = abi",
                             "WriteNormalOK", "path0.finish", "(value : ∀ "):
                    self.assertIn(part, text)
                self.assertNotIn("sorry", text)

    def test_renamed_registers(self):
        base = plan(xor(), XOR)
        moved = shape("rw", 8, source(1, 8, 6), dst=5, bound=0)
        other = plan(xor(5, 6, 0, 9, 11, 12), moved)
        self.assertEqual((base.result, base.down), (other.result, other.down))

    def test_independent_order(self):
        for i, j in ((2, 3), (5, 6)):
            ops = xor()
            ops[i], ops[j] = ops[j], ops[i]
            if (i, j) == (2, 3):
                self.assertEqual(plan(ops, XOR).result, "e0 ^^^ e1")
            else:
                # The index moves before the store, so the store hits the next element.
                self.refuse(ops, XOR, "not element i")

    def test_other_forms_of_a_byte_index(self):
        for at in (2, 5):                               # the load, the store
            for option, shift, reason in ((2, 0, "32-bit index"), (6, 0, "32-bit index"), (7, 0, "not supported in a loop"), (3, 1, "not supported in a loop")):
                ops = xor()
                tag, rm, _, _, rn, rt = ops[at]
                ops[at] = (tag, rm, option, shift, rn, rt)
                with self.subTest(tag, option=option, shift=shift):
                    self.refuse(ops, XOR, reason)

    def test_store_before_load(self):
        ops = xor()
        ops[2], ops[5] = ("strbReg", 3, 3, 0, 0, 5), ("ldrbReg", 3, 3, 0, 0, 4)
        with self.assertRaises(Gap):
            plan(ops, XOR)
        # Order matters for a source that may start at the destination, not for a separate one.
        ops = [("cbz", 1, 9, 2), ("movz", 1, 0, 0, 3), ("ldrbReg", 3, 3, 0, 1, 4), ("strbReg", 3, 3, 0, 0, 4),
               ("ldrbReg", 3, 3, 0, 1, 5), ("addImm", 1, 3, 3, 1, 0), compare(2, 3), ("condBranch", -5, 1),
               ("ret", 30), ("ret", 30)]
        ops[0] = ("cbz", 1, 8, 2)
        for same in (False, True):
            abi = shape("wo", 8, source(1, 8, 1, same))
            if same:
                self.refuse(ops, abi, "load after the store")
            else:
                self.assertEqual(plan(ops, abi).result, "e1")

    def test_mixed_width_cursors(self):
        for src, dst in ((8, 32), (32, 8), (8, 64), (64, 8)):
            read = ("ldrbPost", 1, 1, 8) if src == 8 else ("ldrPost", int(src == 64), src // 8, 1, 8)
            write = ("strbPost", 1, 0, 8) if dst == 8 else ("strPost", int(dst == 64), dst // 8, 0, 8)
            ops = [("cbz", 1, 5, 2), read, ("subsImm", 1, 2, 2, 1, 0), write,
                   ("condBranch", -3, 1), ("ret", 30)]
            a = shape("wo", dst, source(1, src, 1))
            with self.subTest(src=src, dst=dst):
                p = plan(ops, a)
                self.assertEqual(p.result, f"BitVec.setWidth {dst} e1")
                body = emit_reduction(p, a.lean_abi)
                self.assertIn(f"l1 : List (BitVec {src})", body)
                self.assertIn(f"Apart (dest s) ({dst//8} * xs.count) (source1 s) ({src//8} * xs.count)", body)
                self.assertIn(f"lane (source1 s) {src//8} i) {src//8}", body)
                self.refuse(ops, shape("wo", dst, source(1, dst, 1)), "bit access")

    def test_mixed_width_indices(self):
        for src, dst in ((8, 32), (32, 8), (16, 32), (32, 16)):
            def op(prefix, bits, base):
                if bits == 32:
                    return (prefix + "Reg", 0, 3, 3, 1, base, 4)
                return (prefix + ("hReg" if bits == 16 else "bReg"), 3, 3, int(bits == 16), base, 4)
            ops = [("cbz", 1, 7, 2), ("movz", 1, 0, 0, 3), op("ldr", src, 1), op("str", dst, 0),
                   ("addImm", 1, 3, 3, 1, 0), compare(2, 3), ("condBranch", -4, 1), ("ret", 30)]
            a = shape("wo", dst, source(1, src, 1))
            self.assertEqual(plan(ops, a).result, f"BitVec.setWidth {dst} e1")

    def test_wrong_index_or_width(self):
        ops = falling()
        ops[2] = ("strReg", 0, 1, 3, 0, 0, 31)
        self.refuse(ops, shape("wo", 32, bound=1), "not element i")
        self.refuse(falling(), shape("wo", 64, bound=1), "32-bit access, but the header declares 64-bit")
        ops = walk(seven)
        ops[4] = ("strPost", 0, 8, 0, 8)
        self.refuse(ops, WALK, "not element i")

    def test_count_off_by_one(self):
        ops = walk(seven)
        ops[2] = ("subsImm", 1, 1, 1, 2, 0)
        with self.assertRaises(ValueError):
            plan(ops, WALK)
        ops = falling()
        ops[1], ops[2] = ops[2], ops[1]
        self.refuse(ops, shape("wo", 32, bound=1), "not element i")
        ops = xor()
        ops[1] = ("movz", 1, 0, 1, 3)
        with self.assertRaises(ValueError):
            plan(ops, XOR)

    def test_bound_is_the_setup_value(self):
        abi = shape("wo", 8, Operand(1, "scalar", 8, 1), Operand(2, "scalar", 64, 3))
        body = [("cbz", 1, 4, 3), ("subsImm", 1, 3, 3, 1, 0),
                ("strbPost", 1, 0, 1), ("condBranch", -2, 1), ("ret", 30)]
        self.refuse(body, abi, "loop bound disagrees with length x2")
        # X3 as a temporary is fine if the setup copies X2 into it.
        copy_bound = ("orr", 1, 0, 2, 0, 31, 3)
        self.assertEqual(plan([copy_bound, *body], abi).program.skeleton.counter, 3)
        self.refuse(body, replace(abi, end=True), "loop bound disagrees with endAt x2")

    def test_register_from_visit_to_visit(self):
        """X9 is 3 * i, then a constant that each visit sets again, and last the sum of the elements so far."""
        def body(add, store, change):
            return [("cbz", 1, 8, 1), ("movz", 0, 0, 0, 9), ("ldrU", 0, 0, 0, 8), add, ("strPost", 0, 4, 0, store), change,
                    ("subsImm", 1, 1, 1, 1, 0), ("condBranch", -5, 1), ("ret", 30)]
        use, nop = ("addShift", 0, 0, 9, 0, 8, 8), ("movz", 0, 0, 0, 10)
        for name, ops in (("3 * i", body(use, 8, ("addImm", 0, 9, 9, 3, 0))), ("same", body(use, 8, ("movz", 0, 0, 0, 9))),
                          ("sum", body(("addShift", 0, 0, 8, 0, 9, 9), 9, nop))):
            with self.subTest(name):
                self.refuse(ops, WALK, "cannot follow X9 from one visit to the next.* earlier elements is not supported. If "
                            "X9 holds no such value, this is a limit of the tool")

    def test_original_pointer_computed_back(self):
        """The function saves X0 and puts it back, so it does return the pointer."""
        ops = [("cbz", 1, 8, 1), ("orr", 1, 0, 0, 0, 31, 3), ("ldrU", 0, 0, 0, 8), seven(8), ("strPost", 0, 4, 0, 8),
               ("subsImm", 1, 1, 1, 1, 0), ("condBranch", -4, 1), ("orr", 1, 0, 3, 0, 31, 0), ("ret", 30)]
        self.refuse(ops, replace(WALK, returns=True), "cannot show that the function returns the original pointer to the "
                    "array in X0.* If it does, this is a limit of the tool")
        self.assertEqual(result_term(plan(ops, WALK), ""), "l0.map (fun e0 => e0 + 7#32)")

    def test_bits_cleared_in_the_loop(self):
        """The code uses only four bits of X2, which is declared with eight."""
        ops = [("cbz", 1, 7, 1), ("ldrU", 0, 0, 0, 8), ("andImm", 0, 0, 0, 3, 2, 9), ("addShift", 0, 0, 9, 0, 8, 8),
               ("strPost", 0, 4, 0, 8), ("subsImm", 1, 1, 1, 1, 0), ("condBranch", -5, 1), ("ret", 30)]
        self.refuse(ops, shape("rw", 32, Operand(1, "scalar", 8, 2), bound=1),
                    "only the declared 8 bits of X2.* If it does not, this is a limit of the tool")

    def test_conditional_increment(self):
        """CSET is read only as the step of the count. Here it is stored, stored in part, or not stored."""
        def body(x, *ops):
            return [("cbz", 1, 7, 1), ("ldrU", 0, 0, 0, 8), ("subsShift", 0, 0, 2, 0, 8, 31), *ops,
                    ("strPost", 0, 4, 0, x), ("subsImm", 1, 1, 1, 1, 0), ("condBranch", -5, 1), ("ret", 30)]
        abi = shape("rw", 32, Operand(1, "scalar", 32, 2), bound=1)
        for x, op in ((9, ("csinc", 0, 31, 1, 31, 9)), (9, ("csinc", 0, 8, 1, 8, 9)), (8, ("csinc", 0, 31, 1, 31, 9))):
            with self.subTest(op=op, stored=x):
                self.refuse(body(x, op), abi, "can read CSINC .* only in one form, as a part of counting the "
                            "remaining elements down. It cannot read it here: this is a limit of the tool, not a fault")

    def test_sixteen_bit_fill(self):
        """gcc, `for (i < n) d[i] = v` with uint16_t: STRH before the pointer moves by one element."""
        def fill(store):
            return [("andImm", 0, 0, 0, 15, 2, 2), ("cbz", 1, 6, 1), ("orr", 1, 0, 0, 0, 31, 3), ("addShift", 1, 0, 1, 1, 0, 0),
                    store, compare(3, 0), ("condBranch", -2, 1), ("ret", 30)]
        abi = shape("wo", 16, Operand(1, "scalar", 16, 2), bound=1)
        self.assertEqual(result_term(plan(fill(("strhPost", 2, 3, 2)), abi)), "List.replicate xs.count (xs.v1 : BitVec 16)")
        self.assertIn("0#16", result_term(plan(fill(("strhPost", 2, 3, 31))[1:], shape("wo", 16, bound=1))))
        self.refuse(fill(("strhPost", 4, 3, 2)), abi,  # It would leave out every second element.
                    "zero-trip branch does not establish the loop bound")
        self.refuse(fill(("strhPre", 2, 3, 2)), abi, "moves the pointer first")

    def test_end_pointer_counts_bytes(self):
        for size in (4, 8):
            abi = shape("wo", size * 8, Operand(1, "scalar", size * 8, 1), end=True)
            store = ("strPost", int(size == 8), size, 0, 1)
            # A byte countdown by one makes too many stores for a wide element.
            ops = [("subShift", 1, 0, 0, 0, 2, 3), ("cbz", 1, 4, 3),
                   ("subsImm", 1, 3, 3, 1, 0), store, ("condBranch", -2, 1), ("ret", 30)]
            self.refuse(ops, abi, "endAt requires a byte step equal to the element size")
            # Comparing the store cursor to the end covers the same span exactly.
            ops = [compare(2, 0), ("condBranch", 4, 0), store, compare(2, 0),
                   ("condBranch", -2, 1), ("ret", 30)]
            self.assertEqual(plan(ops, abi).program.skeleton.step, size)

    def test_header_must_fit_the_loop(self):
        self.refuse(xor(), shape("wo", 8, source(1, 8, 1)), "declare it rwArray")
        self.refuse(xor(), shape("rw", 8, source(1, 8, 0), dst=1), "store into the source array at X0")
        self.refuse(falling(), shape("rw", 32, bound=1), "declare it woArray")
        self.refuse(walk(seven), replace(WALK, returns=True), "in X0. If the function does not return it, declare returns void")
        self.refuse(copy(), shape("wo", 8, source(1, 8, 6), source(2, 8, 5), dst=7, bound=3),
                    "the source at X5 never reaches the result")

    def test_foreign_values(self):
        # A running total, the counter itself and unspecified high bits are not elements.
        ops = walk(lambda x: ("addShift", 0, 0, x, 0, 9, 9))
        ops = [("movz", 0, 0, 0, 9), ("cbz", 1, 6, 1), *ops[1:4], ("strPost", 0, 4, 0, 9), *ops[5:]]
        self.refuse(ops, WALK, "from one visit to the next")
        self.refuse(falling(cell=1), shape("wo", 32, bound=1), "cannot show that the stored value")
        wide = [("cbz", 1, 4, 1), ("subsImm", 1, 1, 1, 1, 0), ("strPost", 0, 4, 0, 2), ("condBranch", -2, 1),
                ("ret", 30)]
        for bits, ok in ((8, False), (16, False), (32, True), (64, True)):
            abi = shape("wo", 32, Operand(1, "scalar", bits, 2), bound=1)
            if ok:
                self.assertIn("v1", plan(wide, abi).result.replace("xs.", ""))
            else:
                self.refuse(wide, abi, f"only the declared {bits} bits of X2. If the code really uses higher bits, "
                            "declare it BitVec 32")
        masked = [("andImm", 0, 0, 0, 7, 2, 2), *wide]
        abi = shape("wo", 32, Operand(1, "scalar", 8, 2), bound=1)
        self.assertEqual(plan(masked, abi).result, "BitVec.setWidth 32 xs.v1")

    def test_two_stores(self):
        ops = falling()
        ops = [("cbz", 1, 5, 1), *ops[1:3], ops[2], ("cbnz", 1, -3, 1), ("ret", 30)]
        self.refuse(ops, shape("wo", 32, bound=1), "second store")

    def test_stale_plan(self):
        p = plan(xor(), XOR)
        with self.assertRaisesRegex(ValueError, "stale"):
            emit_reduction(replace(p, down=True), XOR.lean_abi)
        with self.assertRaisesRegex(ValueError, "disagrees"):
            emit_reduction(p, XOR.lean_abi.replace(".disjoint", ".disjointOrSame"))


XOR_TEXT = """layout Demo from image using AAPCS64
certify Demo.f (buf : rwArray U8 @ x0 length x2) (key : roArray U8 @ x1 length x2)
  returns void disjoint buf key frame 0 keeps abi
  models f
"""


class HeaderTests(unittest.TestCase):
    def test_dispatch(self):
        self.assertEqual(write_spec.form(XOR_TEXT), "map")
        self.assertEqual(write_spec.form(XOR_TEXT.replace("rwArray", "roArray")), "map")
        text = XOR_TEXT.replace("disjoint", "overlap")
        self.assertEqual(write_spec.form(text), "overlap")
        with self.assertRaisesRegex(ValueError, "32-bit elements only.*disjoint buf key"):
            write_spec.interfaces(text, "overlap")

    def read(self, text):
        return map_spec.interfaces(text)[1]["f"]

    def test_accepted(self):
        self.assertEqual(self.read(XOR_TEXT), XOR)
        self.assertEqual(XOR.lean_abi, "⟨[(.rw 8 0 (.length 2)), (.ro 8 1 (.length 2))], (.void), "
                         "[(.disjoint 0 1)], 0⟩")
        both = self.read(XOR_TEXT.replace("disjoint", "disjointOrSame"))
        self.assertTrue(both.sources[0].same)
        end = self.read(XOR_TEXT.replace(" (key : roArray U8 @ x1 length x2)", "").replace("disjoint buf key ", "")
                        .replace("length x2", "endAt x2"))
        self.assertTrue(end.end)

    def test_mixed_width_separation(self):
        text = XOR_TEXT.replace("roArray U8", "roArray U32")
        self.assertEqual(self.read(text).sources[0].size, 4)
        with self.assertRaisesRegex(ValueError, "unequal element widths require disjoint"):
            self.read(text.replace("disjoint", "disjointOrSame"))

    def test_refusals_name_the_clause(self):
        for old, new, reason in (
                ("disjoint buf key", "", "no relation between buf and key: add disjoint buf key"),
                ("disjoint buf key", "disjoint key buf", "disjoint key buf: expected the written array buf"),
                ("disjoint buf key", "overlap buf key", "overlap belongs to the 32-bit form"),
                ("disjoint buf key", "disjoint buf key disjoint buf key", "second relation for key"),
                ("roArray", "rwArray", "argument key: only the first array can be written"),
                ("rwArray", "roArray", "argument buf: list the written array first"),
                ("x1 length x2", "x1 length x3", "argument key: length x3"),
                ("x1 length x2", "x1", "argument key: add length"),
                ("x1", "x0", "distinct argument registers"), ("x1", "x9", "x0 through x7"),
                ("(key :", "(buf :", "duplicate argument name"),
                ("returns void", "returns ptr key @ x1", "returns ptr key @ x1: expected ptr buf @ x0"),
                ("returns void", "returns x0", "Expected returns void"),
                ("frame 0", "frame 16", "frame 16: expected frame 0"), ("U8", "V8", "unknown array element")):
            with self.subTest(new=new), self.assertRaisesRegex(ValueError, reason):
                self.read(XOR_TEXT.replace(old, new))


if __name__ == "__main__":
    unittest.main()
