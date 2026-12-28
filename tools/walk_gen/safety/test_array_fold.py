# SPDX-License-Identifier: Apache-2.0
"""Exercise the array consumer on synthetic dependent and independent writes."""
import unittest
from dataclasses import replace

from ..test_typed_spec import listing
from .array_fold import analyze, emit, emit_listing
from .compose import compose
from .typed_spec import Interface, emit as contract


ABI = Interface(0, 0, 1)


def program(order, *, op="addShift", stride=8, swap=False, sf=1):
    # Keep the pointer in the original argument and copy the accumulator to
    # the result only on exit. The bypass uses a different return site.
    rn, rm = (4, 7) if swap else (7, 4)
    ops = {"fetch": ("ldrPost", 1, stride, 0, 4),
           "test": ("subsImm", 1, 1, 1, 1, 0),
           "update": (op, 1, 0, rm, 0, rn, 7)}
    body = [ops[name] for name in order]
    rows = listing(("cbz", 1, len(body) + 5, 1), ("movz", sf, 0, 0, 7), *body,
                   ("condBranch", -len(body), 1), ("orr", 1, 0, 7, 0, 31, 0),
                   ("ret", 30), ("movz", sf, 0, 0, 0), ("ret", 30))
    return compose(rows, inputs={0: "ptr", 1: "n"}, count_reg=1)


def empty_branch(*tail, count=5):
    ops = [("cbz", 1, 8, count), ("movz", 1, 0, 0, 7),
           ("ldrPost", 1, 8, 6, 4), ("addShift", 1, 0, 4, 0, 7, 7),
           ("subsImm", 1, count, count, 1, 0), ("condBranch", -3, 1),
           ("orr", 1, 0, 7, 0, 31, 2), ("ret", 30), *tail, ("jump", -1-len(tail))]
    return compose(listing(*ops), inputs={6: "ptr", count: "n"}, count_reg=count)


def indexed(width=8, base=6, index=3, dst=5, opt=3, scale=1, update=1, early=False):
    read = ("ldrReg", int(width == 8), index, opt, scale, base, dst)
    step = ("addImm", 1, index, index, update, 0)
    add = ("addShift", 1, 0, dst, 0, 0, 0)
    body = (step, read, add) if early else (read, add, step)
    rows = listing(("orr", 1, 0, 0, 0, 31, base), ("cbz", 1, 9, 1),
                   ("movz", 1, 0, 0, index), ("movz", 1, 0, 0, 0), *body,
                   ("subsShift", 1, 0, 1, 0, index, 31), ("condBranch", -4, 1),
                   ("ret", 30), ("orr", 1, 0, 1, 0, 31, 0), ("jump", -2))
    return compose(rows, inputs={0: "ptr", 1: "n"}, count_reg=1)


class FoldTests(unittest.TestCase):
    def test_scaled_load_from_fixed_base(self):
        for w in (4, 8):
            for base, ix, dst in ((6, 3, 5), (9, 14, 12), (2, 7, 10)):
                plan = analyze(indexed(w, base, ix, dst), Interface(0, 0, 1, width=w))
                self.assertTrue(plan.indexed)
                text = emit(plan)
                self.assertIn(f"g[{base}] = s.regs.gpr[0]", text)
                self.assertIn(f"g[{ix}] = BitVec.ofNat 64 i", text)
                self.assertIn(f"regOffsetG {ix} 3 {w.bit_length()-1}", text)
                self.assertIn("Loop.returnCost 5 4 (fun _ => 5) (fun _ => 6)", plan.steps)

    def test_reject_unproved_indices(self):
        for args in (dict(opt=2), dict(opt=7), dict(scale=0), dict(dst=3), dict(dst=6),
                     dict(early=True), dict(update=2), dict(width=4)):
            with self.subTest(args=args), self.assertRaises(ValueError):
                analyze(indexed(**args), ABI)

    def test_count_is_zero_only_along_empty_edge(self):
        for count in (1, 5, 10):
            abi = Interface(6, 2, count)
            for via in (count, 3, 9):
                copy = ("orr", 1, 0, count, 0, 31, via)
                ret = ("orr", 1, 0, via, 0, 31, 2)
                p = empty_branch(*([] if via == count else [copy]), ret, count=count)
                plan = analyze(p, abi)
                self.assertTrue(plan.empty_count)
                text = emit(plan)
                self.assertEqual(text.count("have emptyCount"), 1)
                self.assertIn(f"emptyCount : s.regs.gpr[{count}] = 0#64", text)

    def test_constant_kept_in_a_register(self):
        def loop(setup, *extra, write=9, reg=5):
            rows = listing(("cbz", 1, len(setup) + len(extra) + 9, 1), ("movz", 1, 0, 0, 7), *setup,
                           ("ldrPost", 1, 8, 0, 4), ("andShift", 1, 0, reg, 0, 4, write), *extra,
                           ("addShift", 1, 0, write, 0, 7, 7), ("subsImm", 1, 1, 1, 1, 0),
                           ("condBranch", -4 - len(extra), 1), ("orr", 1, 0, 7, 0, 31, 0), ("ret", 30),
                           ("movz", 1, 0, 0, 0), ("ret", 30))
            return compose(rows, inputs={0: "ptr", 1: "n"}, count_reg=1)
        for setup, value in (([("movz", 1, 0, 77, 5)], 77),
                             ([("movz", 1, 0, 0x5678, 5), ("movk", 1, 1, 0x1234, 5)], 0x12345678),
                             ([("movn", 1, 0, 0, 5)], 2**64 - 1), ([("movn", 0, 0, 1, 5)], 2**32 - 2),
                             ([("movz", 1, 0, 77, 6), ("orr", 1, 0, 6, 0, 31, 5)], 77)):
            with self.subTest(value=value):
                plan = analyze(loop(setup), ABI)
                self.assertEqual(plan.view.kept, ((5, f"{value}#64"),))
                self.assertEqual(plan.update("s", "x"), f"s + (x &&& {value}#64)")
                text = emit(plan)
                self.assertIn(f"g[7] = acc ∧ g[5] = {value}#64 ∧ g[1].toNat = n - i", text)
                self.assertEqual(text.count("using harg5"), 1)
        # A register that a visit changes is not constant. Its first value cannot be used.
        with self.assertRaisesRegex(ValueError, "literal-initialized"):
            analyze(loop([("movz", 1, 0, 77, 5)], ("addImm", 1, 5, 5, 1, 0)), ABI)
        # Nor is a register that no path sets.
        with self.assertRaises(ValueError):
            analyze(loop([], reg=6), ABI)

    def test_reject_nonzero_or_clobbered_bypass(self):
        for src in (6, 5):
            ret = ("orr", 1, 0, src, 0, 31, 2)
            tail = [ret] if src == 6 else [("orr", 1, 0, 6, 0, 31, 5), ret]
            with self.assertRaisesRegex(ValueError, "could not establish.*zero fold seed.*skip path") as err:
                analyze(empty_branch(*tail), Interface(6, 2, 5))
            path, = err.exception.paths
            self.assertEqual(path.words, (0, *range(8, 9 + len(tail)), 7))

    def test_orders_values_and_distinct_exits(self):
        for order in (("fetch", "test", "update"), ("test", "fetch", "update"),
                      ("fetch", "update", "test")):
            for swap in (False, True):
                for op, token in (("addShift", "+"), ("eorShift", "^^^")):
                    with self.subTest(order=order, swap=swap, op=op):
                        p = program(order, op=op, swap=swap)
                        plan = analyze(p, ABI)
                        self.assertEqual((plan.accumulator, plan.cursor), (7, 0))
                        self.assertEqual(plan.steps, "Loop.returnCost 3 2 (fun _ => 4) (fun _ => 6) n")
                        self.assertIn(plan.steps, contract(p.rows, ABI, steps=plan.steps))
                        text = emit(plan)
                        self.assertIn(f"(inv p) {token} a", text)
                        self.assertEqual("comm _ _" in text, swap)
                        self.assertIn("Finish.atRet (i := 9)", text)
                        self.assertIn("Finish.atRet (i := 7)", text)
                        self.assertNotIn("inp.read", text.split("theorem foldPath2")[0])
                        for k, edge in enumerate(p.paths):
                            self.assertIn(f"path{k}.body", text)
                            self.assertNotIn(f"namespace path{k}", text)
                            self.assertIn("theorem body", p.render(edge))

    def test_noncommutative_operand_order(self):
        for op, symbol in (("subShift", "-"), ("bic", "&&& ~~~")):
            for swapped in (False, True):
                p = program(("fetch", "test", "update"), op=op, swap=swapped)
                plan = analyze(p, ABI)
                lhs, rhs = ("a", "x") if swapped else ("x", "a")
                self.assertEqual(plan.update("x", "a"), f"{lhs} {symbol} {rhs}")
                self.assertNotIn("comm _ _", emit(plan))

    def test_all_declared_width_mismatches(self):
        for end in (False, True):
            for actual in (1, 2, 4, 8):
                p = (program(("fetch", "test", "update")) if actual == 8 and not end
                     else sized(actual, end, False))
                for declared in (1, 2, 4, 8):
                    with self.subTest(end=end, actual=actual, declared=declared):
                        interface = replace(ABI, width=declared, end=end)
                        if actual == declared:
                            analyze(p, interface)
                        else:
                            with self.assertRaisesRegex(ValueError, "declared element width"):
                                analyze(p, interface)

    def test_sized_views(self):
        for width in (1, 2, 4):
            for endpoint in (True, False):
                for post in ((True, False) if width != 2 else (False,)):
                    with self.subTest(width=width, endpoint=endpoint, post=post):
                        p = sized(width, endpoint, post)
                        a = replace(ABI, width=width, end=endpoint)
                        plan = analyze(p, a)
                        text = emit(plan)
                        self.assertIn(f"List (BitVec {width*8})", text)
                        self.assertIn("IsaWitness.Release.Export.Entry.CallSafety.Transfer.loadW d", text)
                        self.assertIn("(a.setWidth 64)", text)
                        self.assertEqual("Loop.cursorEqSized" in text, endpoint)
                        for path in p.paths:
                            self.assertIn("theorem body", p.render(path))
                        with self.assertRaises(ValueError):
                            analyze(p, replace(a, width=8))

    def test_declared_endpoint_and_length_are_distinct(self):
        from ..compose_cases import pointer_fold, split
        for ops in (pointer_fold(0, 3, 1, 5, 0), split(0, 1, 3, 5)):
            p = compose(listing(*ops), inputs={0: "ptr", 1: "limit"})
            plan = analyze(p, replace(ABI, end=True))
            text = emit(plan)
            self.assertIn("shape : Certify.EndShape", text)
            self.assertIn("inp.endEq", text)
            self.assertNotIn("inp.len", text)
            self.assertNotIn("have scaled", text)
            with self.assertRaises(ValueError):
                analyze(p, ABI)
        with self.assertRaises(ValueError):
            analyze(ascending(True), replace(ABI, end=True))

    def test_guarded_paths_and_early_stop(self):
        for branch, count in ((2, 6), (4, 5)):
            with self.subTest(branch=branch):
                p = guarded(branch)
                plan = analyze(p, ABI)
                self.assertEqual(len(plan.paths), count)
                self.assertEqual(plan.early, branch == 4)
                text = emit(plan)
                self.assertIn("Loop.foldReturn", text)
                self.assertIn("Loop.testAt", plan.steps.expr)
                self.assertIn(plan.steps.expr, contract(p.rows, ABI, steps=plan.steps))
                self.assertEqual("Loop.visits" in plan.steps.expr, branch == 4)
                self.assertEqual("∀ tail" in text, branch == 4)
                self.assertEqual(text.count("Finish.atRet"), 3)
                self.assertEqual(text.count("Loop.countdown64"), count - 3 if plan.early else 4)
                for i, path in enumerate(p.paths):
                    self.assertIn(f"path{i}.body", text)
                    self.assertIn(f"exact foldPath{i} ", text)
                    self.assertIn("theorem body", p.render(path))

    def test_narrow_zero_and_live_flags(self):
        p = program(("test", "fetch", "update"), sf=0)
        text = emit(analyze(p, ABI))
        self.assertIn("Scalar.zeroW", text)
        self.assertIn("condHolds 1#4", text)
        self.assertIn("Loop.countdown64", text)

    def test_separate_pointer_update(self):
        rows = listing(("movz", 1, 0, 0, 3), ("cbz", 1, 6, 1),
                       ("ldrU", 1, 0, 0, 4), ("addImm", 1, 0, 0, 8, 0),
                       ("subsImm", 1, 1, 1, 1, 0), ("addShift", 1, 0, 4, 0, 3, 3),
                       ("condBranch", -4, 1), ("ret", 30))
        plan = analyze(compose(rows, count_reg=1), Interface(0, 3, 1))
        self.assertIn("Transfer.addImm", emit(plan))
        self.assertEqual(plan.paths["back", None].cost, 5)

    def test_ordered_pointer_edges(self):
        text = emit(analyze(ascending(True, ordered=True), ABI))
        for rule in ("cursorLe", "cmpOrdered", "hsFlag", "loFlag"):
            self.assertIn("Loop." + rule, text)

    def test_reversed_pointer_order_rejected(self):
        with self.assertRaises(ValueError):
            analyze(ascending(True, reverse=True, ordered=True), ABI)

    def test_ascending_edges(self):
        for ptr in (True, False):
            for rev in (False, True):
                with self.subTest(pointer=ptr, reverse=rev):
                    p = ascending(ptr, rev)
                    plan = analyze(p, ABI)
                    self.assertEqual((plan.cursor, plan.accumulator), (0, 9))
                    text = emit(plan)
                    self.assertIn("Loop.cmpZero", text)
                    self.assertEqual("Loop.cursorEq" in text, ptr)
                    self.assertEqual("have swap" in text, rev)
                    self.assertNotIn("Loop.countdown64", text)
                    for edge in p.paths:
                        self.assertIn("theorem body", p.render(edge))

    def test_bad_stride_and_missing_input(self):
        with self.assertRaisesRegex(ValueError, "aligned word"):
            analyze(program(("fetch", "update", "test"), stride=16), ABI)
        with self.assertRaisesRegex(ValueError, "unbound"):
            program(("update", "fetch", "test"))

    def test_stale_summary(self):
        p = ascending(True)
        word, = p.windows
        bad = replace(p.windows[word], stride=16)
        for stale in (replace(p, windows={word: bad}), replace(p, writes=frozenset()),
                      replace(p, returns=()), replace(p, paths=p.paths[::-1])):
            with self.subTest(stale=stale), self.assertRaisesRegex(ValueError, "stale path"):
                analyze(stale, ABI)

    def test_element_only_in_a_test(self):
        """Steps that count or multiply. In the first two the element decides, in the last it has no effect."""
        def loop(test, *step):
            k = len(step)
            return [("cbz", 1, k + 8, 1), ("movz", 1, 0, 0, 7), ("ldrPost", 1, 8, 0, 4), test, *step,
                    ("subsImm", 1, 1, 1, 1, 0), ("condBranch", -k - 3, 1), ("orr", 1, 0, 7, 0, 31, 0), ("ret", 30),
                    ("movz", 1, 0, 0, 0), ("ret", 30)]
        one, three = ("addImm", 1, 7, 7, 1, 0), ("addShift", 1, 0, 7, 1, 7, 7)
        for name, ops in (("if", loop(("cbz", 1, 3, 4), one, three)), ("until zero", loop(("cbz", 1, 4, 4), one)),
                          ("count", loop(three, one))):
            with self.subTest(name), self.assertRaisesRegex(ValueError, "cannot show that the running result depends on the "
                    "element.* only in a test. If the result does depend on it, this is a limit of the tool"):
                analyze(compose(listing(*ops), inputs={0: "ptr", 1: "n"}, count_reg=1), ABI)

    def test_calculation_after_the_loop(self):
        ops = [(r.tag, *r.fields) for r in program(("fetch", "update", "test")).rows]
        ops[6] = ("addShift", 1, 0, 7, 0, 7, 0)
        with self.assertRaisesRegex(ValueError, "cannot show that the function returns the running result itself.* If there "
                                    "is none, this is a limit of the tool"):
            analyze(compose(listing(*ops), inputs={0: "ptr", 1: "n"}, count_reg=1), ABI)

    def test_shared_constant_before_guard(self):
        for pointer in (True, False):
            p = ascending(pointer)
            ops = [(r.tag, *r.fields) for r in p.rows]
            ops[0] = ("movz", 0, 0, 1, 9)
            plan = analyze(compose(listing(*ops), count_reg=1, inputs=p.inputs), ABI)
            self.assertEqual(plan.seed, 1)
            self.assertIn("(init : 1 = inv [])", emit(plan))

    def test_reached_literal_on_disjoint_paths(self):
        p = program(("fetch", "update", "test"))
        ops = [(r.tag, *r.fields) for r in p.rows]
        for sf, hw in ((0, 0), (0, 1), (1, 2), (1, 3)):
            with self.subTest(sf=sf, hw=hw):
                ops[1] = ("movz", sf, hw, 65535, 7)
                ops[8] = ("movz", 1, hw, 65535, 0)
                plan = analyze(compose(listing(*ops), count_reg=1, inputs=p.inputs), ABI)
                value = 65535 << (16 * hw)
                self.assertEqual(plan.seed, value)
                text = emit(plan)
                for expected in (f"(Done s {value})", f"(Head s xs.length 0 {value})",
                                 f"(init : {value} = inv [])", f"xs inv f {value} "):
                    self.assertIn(expected, text)
                for bypass in (("movz", 1, hw, 65534, 0), ("movz", 1, hw ^ 1, 65535, 0),
                               ("orr", 1, 0, 1, 0, 31, 0)):
                    ops[8] = bypass
                    with self.assertRaisesRegex(ValueError, f"{value} fold seed.*skip path"):
                        analyze(compose(listing(*ops), count_reg=1, inputs=p.inputs), ABI)

    def test_late_clobber_and_reserved_shift(self):
        p = empty_branch(("movz", 1, 0, 9, 2), ("movz", 0, 0, 8, 2))
        ops = [(r.tag, *r.fields) for r in p.rows]
        ops[1] = ("movz", 0, 0, 9, 7)
        with self.assertRaisesRegex(ValueError, "9 fold seed.*skip path"):
            analyze(compose(listing(*ops), count_reg=5, inputs=p.inputs), Interface(6, 2, 5))
        ops[1] = ("movz", 0, 2, 8, 7)
        with self.assertRaises(ValueError):
            analyze(compose(listing(*ops), count_reg=5, inputs=p.inputs), Interface(6, 2, 5))

    def test_data_and_flags_mutations(self):
        p = ascending(True)
        original = [(r.tag, *r.fields) for r in p.rows]
        for word, op in (
            (1, ("addShift", 1, 0, 1, 2, 0, 6)),  # limit has wrong scale
            (4, ("ldrPost", 0, 8, 0, 4)),    # short read
            (5, ("subsShift", 1, 0, 4, 0, 0, 31)),  # data as limit
            (6, ("addsShift", 1, 0, 4, 0, 9, 9)),  # flags clobbered
            (6, ("addShift", 1, 0, 9, 0, 9, 9)),  # ignores the element
            (8, ("orr", 1, 0, 4, 0, 31, 0)),  # wrong value at return
        ):
            ops = original.copy()
            ops[word] = op
            with self.subTest(word=word, op=op), self.assertRaises(ValueError):
                analyze(compose(listing(*ops), count_reg=1, inputs=p.inputs), ABI)

    def test_wrong_roles_and_missing_exit(self):
        p = program(("test", "fetch", "update"))
        for args in (Interface(5, 0, 1), Interface(0, 6, 1), Interface(0, 0, 5),
                     Interface(0, 0)):
            with self.subTest(args=args), self.assertRaisesRegex(ValueError, "array fold"):
                analyze(p, args)
        with self.assertRaisesRegex(ValueError, "each counted edge"):
            analyze(replace(p, paths=p.paths[:-1]), ABI)


def ascending(pointer, reverse=False, ordered=False):
    # The accumulator and cursor advance separately. Compare before the
    # value update so that the branch must use the original comparison.
    def compare(x, y):
        if reverse:
            x, y = y, x
        return ("subsShift", 1, 0, y, 0, x, 31)
    seed = [("movz", 0, 0, 0, 9)]
    if pointer:
        seed += [("addShift", 1, 0, 1, 3, 0, 6), compare(0, 6)]
        guard = ("condBranch", 5, 2 if ordered else 0)
        body = [("ldrPost", 1, 8, 0, 4), compare(0, 6)]
    else:
        seed += [("movz", 1, 0, 0, 6)]
        guard = ("cbz", 1, 6, 1)
        body = [("addImm", 1, 6, 6, 1, 0), ("ldrPost", 1, 8, 0, 4), compare(6, 1)]
    body.append(("addShift", 1, 0, 4, 0, 9, 9))
    rows = listing(*seed, guard, *body, ("condBranch", -len(body), 3 if ordered else 1),
                   ("orr", 1, 0, 9, 0, 31, 0), ("ret", 30))
    return compose(rows, count_reg=1, inputs={0: "ptr", 1: "n"})


def guarded(branch):
    rows = listing(("orr", 1, 0, 0, 0, 31, 3), ("movz", 1, 0, 0, 0),
                   ("cbz", 1, 6, 1), ("ldrPost", 1, 8, 3, 2), ("cbz", 1, branch, 2),
                   ("addShift", 1, 0, 2, 0, 0, 0), ("subsImm", 1, 1, 1, 1, 0),
                   ("condBranch", -4, 1), ("ret", 30))
    return compose(rows, inputs={0: "ptr", 1: "n"}, count_reg=1)


def sized(width, endpoint, post):
    if post:
        read = ("ldrbPost", 1, 3, 2) if width == 1 else ("ldrPost", 0, 4, 3, 2)
        body = [read]
    else:
        read = {1: ("ldrbU", 0, 3, 2), 2: ("ldrhU", 0, 3, 2),
                4: ("ldrU", 0, 0, 3, 2), 8: ("ldrU", 1, 0, 3, 2)}
        body = [read[width], ("addImm", 1, 3, 3, width, 0)]
    compare = ("subsShift", 1, 0, 1, 0, 3, 31)
    body += [("addShift", 1, 0, 2, 0, 0, 0), compare if endpoint else ("subsImm", 1, 1, 1, 1, 0)]
    guard = ([compare, ("condBranch", len(body)+2, 0)] if endpoint else
             [("cbz", 1, len(body)+2, 1)])
    rows = listing(("orr", 1, 0, 0, 0, 31, 3), ("movz", 1, 0, 0, 0), *guard,
                   *body, ("condBranch", -len(body), 1), ("ret", 30))
    return compose(rows, inputs={0: "ptr", 1: "limit" if endpoint else "n"},
                   count_reg=None if endpoint else 1)


class RecordFoldTests(unittest.TestCase):
    def setUp(self):
        from .record_spec import RecordInterface
        self.interface = RecordInterface(0, 0, 1, 2, ((0, 4), (4, 4), (8, 8)), 16)
        # Test a straight latch, a displaced selector field and an unbiased cursor.
        rows = listing(("orr", 1, 0, 0, 0, 31, 3), ("movz", 1, 0, 0, 0), ("cbz", 1, 10, 1),
                       ("ldrU", 0, 1, 3, 6), ("subsShift", 0, 0, 2, 0, 6, 31),
                       ("condBranch", 4, 1), ("ldrU", 0, 0, 3, 7), ("ldrU", 1, 1, 3, 8),
                       ("madd", 1, 7, 0, 8, 0), ("addImm", 1, 3, 3, 16, 0),
                       ("subsImm", 1, 1, 1, 1, 0), ("condBranch", -8, 1), ("ret", 30))
        self.program = compose(rows, inputs={0: "ptr", 1: "n", 2: "key"}, count_reg=1)

    def test_field_selection_is_shared_by_cost_and_value(self):
        plan = analyze(self.program, self.interface)
        self.assertEqual((plan.view.tag, plan.view.bias), (4, 0))
        self.assertIn("a.f4 == key", plan.steps.expr)
        self.assertIn("d.f4 == key", plan.update("acc", "d"))
        text = emit(plan)
        full = emit_listing(plan, "RecordCase")
        self.assertIn(text, full)
        self.assertNotIn("#print axioms", full)
        self.assertEqual(full.count("theorem finish "), 3)
        self.assertIn("structure Record where", full)
        self.assertIn("IsaWitness.Release.Export.Entry.CallSafety.Transfer.loadW d.f0", text)
        self.assertIn("Transfer.loadX d.f8", text)
        self.assertNotIn("IsaWitness.Release.Export.Entry.CallSafety.Transfer.loadW d (", text)
        self.assertIn("theorem prove (img : BitVec 64) : Spec img model", text)
        for i, path in enumerate(self.program.paths):
            method = "finish" if path.returns else "body"
            self.assertIn(f"path{i}.{method} ", text)
            self.assertIn(f"theorem {method} ", self.program.render(path, finish=True))

    def test_stale_layout_and_selector(self):
        for change in (dict(stride=32), dict(fields=((0, 4), (4, 4))),
                       dict(fields=((0, 4), (4, 2), (8, 8))), dict(selector=7),
                       dict(selector=12), dict(input=4), dict(result=10)):
            with self.subTest(change=change), self.assertRaises(ValueError):
                analyze(self.program, replace(self.interface, **change))

    def variant(self, end, *, seed=1, reverse=False, advance_first=False):
        # Keep tag at offset four and vary both the comparison direction and
        # the register holding the live count. No instruction addresses in the ABI.
        left, right = (2, 6) if reverse else (6, 2)
        compare = ("subsShift", 1, 0, 1, 0, 9, 31)
        tick = ("addImm", 1, 9, 9, 1, 0)
        advance = ("addImm", 1, 3, 3, 16, 0)
        if end:
            init = ("addShift", 1, 0, 1, 4, 3, 5)
            latch = [advance, ("subsShift", 1, 0, 3, 0, 5, 31)]
        else:
            init = ("movz", 1, 0, seed, 9)
            latch = [tick, compare, advance] if advance_first else [compare, tick, advance]
        body = [("ldrU", 0, 1, 3, 6), ("subsShift", 0, 0, right, 0, left, 31),
                ("condBranch", 4, 1), ("ldrU", 0, 0, 3, 7), ("ldrU", 1, 1, 3, 8),
                ("madd", 1, 7, 0, 8, 0), *latch]
        rows = listing(("orr", 1, 0, 0, 0, 31, 3), ("movz", 1, 0, 0, 0),
                       ("cbz", 1, len(body)+3, 1), init, *body,
                       ("condBranch", -len(body), 1 if end else 3), ("ret", 30))
        return compose(rows, inputs=self.program.inputs, count_reg=1)

    def test_end_and_selector_order(self):
        for reverse in (True, False):
            plan = analyze(self.variant(True, reverse=reverse), self.interface)
            self.assertEqual(plan.view.tag, 4)
            proof = emit(plan)
            self.assertIn("Loop.cursorEqSized", proof)
            self.assertEqual("have swapped" in proof, reverse)

    def test_count_origin_and_compare_snapshot(self):
        plan = analyze(self.variant(False), self.interface)
        self.assertEqual(plan.view.index_origin, 1)
        self.assertIn("Loop.cmpOrdered", emit(plan))
        for seed, early in ((0, False), (1, True), (2, False)):
            with self.subTest(seed=seed, early=early), self.assertRaises(ValueError):
                analyze(self.variant(False, seed=seed, advance_first=early), self.interface)
