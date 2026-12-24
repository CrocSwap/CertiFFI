# SPDX-License-Identifier: Apache-2.0
"""Page-one extraction, decoded role binding and rejection cases."""
from dataclasses import replace
import unittest
import re

if __name__ == "__main__" and not __package__:
    import sys
    from pathlib import Path
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    __package__ = "walk_gen"

from .safety.typed_spec import (InputCost, Interface, _ABI, _headers, declarations, emit, emit_common,
                                exact_scalar, interfaces, preserve_from)
from .safety.compose import ENCODINGS
from .encodings import decode


def listing(*ops):
    """Assemble synthetic rows from the same register and immediate fields as the planner."""
    forms = {tag: (base, fields) for tag, base, _, fields in ENCODINGS}
    rows = []
    for i, (tag, *args) in enumerate(ops):
        word, fields = forms[tag]
        for value, (shift, width) in zip(args, fields, strict=True):
            word |= (value % (1 << width)) << shift
        rows.append(decode("test", i, word, ENCODINGS))
    return rows


class Headers(unittest.TestCase):
    layout = "layout UnitTest from Source.image using AAPCS64\n"

    def test_order(self):
        self.assertEqual(declarations(self.layout + """
/- demo /- nested -/
certify UnitTest.hidden (
-/
def msg := "line
certify UnitTest.inString (
"
-- certify UnitTest.missing (
certify UnitTest.z (x : W @ x0) returns x0 frame 0 keeps abi
  models z by rfl
certify /- name -/ UnitTest.a_1(xs : roArray W @ x0 length x1)
  returns x0 frame 0 keeps abi
  loop xs.prefix p => sum p
  models sum by all_goals simp [sum]
"""), ("UnitTest", ("z", "a_1")))

    def test_reject_incomplete_or_ambiguous(self):
        call = "certify UnitTest.f (x : W @ x0)\n"
        for text in ("", call, self.layout, self.layout * 2 + call,
                     self.layout + call * 2, self.layout + "certify f (",
                     self.layout + "certify Other.f (", self.layout + "certify UnitTest.f.g (",
                     self.layout + call + "/-", self.layout + call + '"'):
            with self.subTest(text=text), self.assertRaises(ValueError):
                declarations(text)


    def test_role_headers(self):
        source = self.layout + """
certify UnitTest.inc (x : W @ x2) returns x0 frame 0 keeps abi
certify UnitTest.sum (xs : roArray W @ x0 length x1) returns x0 frame 0 keeps abi
"""
        self.assertEqual(interfaces(source), ("UnitTest", {
            "inc": Interface(2, 0), "sum": Interface(0, 0, 1)}))
        for before, after in (("x2", "x31"), ("x2", "x02"), ("x1", "x0"),
                              ("roArray ", ""), (" length x1", ""), ("frame 0", "frame 8")):
            with self.assertRaises(ValueError):
                interfaces(source.replace(before, after))


    def test_bound_and_width(self):
        for ty, width in [("U8", 1), ("U16", 2), ("U32", 4), ("U", 8)]:
            for bound in ("length", "endAt"):
                line = f"certify UnitTest.f (xs : roArray {ty} @ x3 {bound} x2) returns x0 frame 0 keeps abi"
                _, roles = interfaces(self.layout + line)
                a = Interface(3, 0, 2, end=bound == "endAt", width=width)
                self.assertEqual(roles["f"], a)
                text = emit(listing(("ret", 30)), a, steps=InputCost("1"))
                self.assertIn(f"xs : List (BitVec {8*width})", text)
                self.assertIn(f"(addr s.regs.gpr[3] i) {width} xs[i]", text)
                self.assertIn(f"s.regs.gpr[3].toNat + {width} * xs.length ≤ 2^55", text)
                if a.end:
                    self.assertIn("endEq : s.regs.gpr[2] = addr s.regs.gpr[3] xs.length", text)
                    self.assertIn("shape : Certify.EndShape", text)
                    self.assertNotIn("len :", text)
                else:
                    self.assertIn("len : s.regs.gpr[2].toNat = xs.length", text)
                    self.assertIn("shape : Certify.Shape", text)
                for bad in ("limit x2", "endAt x3", "length x31"):
                    with self.assertRaises(ValueError):
                        interfaces(self.layout + line.replace(bound + " x2", bad))
        for kw in (dict(end=True), dict(width=4), dict(length=1, width=3)):
            with self.assertRaises(ValueError):
                Interface(0, 0, **kw)


    def test_ordered_inputs_and_low_result(self):
        src = self.layout + """
certify UnitTest.f (a : U8 @ x3) (b : BitVec 16 @ x0) (c : (BitVec 32) @ x7)
  returns U32 @ x1 frame 0 keeps abi
  models f
"""
        _, roles = interfaces(src, strict=True)
        a = roles["f"]
        self.assertEqual(a.inputs, (3, 0, 7))
        self.assertEqual(a.scalar_inputs, {3:"x0", 0:"x1", 7:"x2"})
        self.assertEqual(a.input_bits, (8, 16, 32))
        out = emit(listing(("ret", 30)), a)
        self.assertIn("Certify.MultiShape := ⟨[3, 0, 7], 1, 0⟩", out)
        self.assertIn("BitVec 8 → BitVec 16 → BitVec 32 → BitVec 32", out)
        self.assertIn("((g[1]).extractLsb' 0 32) = acc", out)
        self.assertIn("f ((s.regs.gpr[3]).extractLsb' 0 8)", out)
        for before, after in (("x7", "x8"), ("x7", "x3"), ("c :", "a :"),
                              ("returns U32", "returns U13"), ("BitVec 16", "BitVec 13"),
                              ("models f", "loop a.prefix p => p models f")):
            with self.assertRaises(ValueError):
                interfaces(src.replace(before, after), strict=True)

    def test_explicit_width_and_preflight(self):
        src = self.layout + """
certify UnitTest.g (ys : roArray U @ x1 length x0) returns x0 frame 0 keeps abi
  loop ys.prefix p => g p
  models g by all_goals rfl
"""
        for w in (8, 16, 32, 64):
            for ty in (f"BitVec {w}", f"(BitVec {w})", f"( BitVec  {w} )"):
                _, roles = interfaces(src.replace("roArray U", "roArray " + ty), strict=True)
                self.assertEqual(roles["g"].width, w//8)
        for bad in ("Byte", "U64", "BitVec 24", "BitVec"):
            with self.assertRaisesRegex(ValueError, "unknown array element"):
                interfaces(src.replace("roArray U", "roArray " + bad))
        for bad in ("", "-- loop ys.prefix p => g p", "loop xs.prefix p => g p",
                    "loop ys.prefix p =>"):
            with self.assertRaises(ValueError):
                interfaces(src.replace("loop ys.prefix p => g p", bad), strict=True)


class Spec(unittest.TestCase):
    def test_common(self):
        common = emit_common()
        self.assertIn("atSnap s (initial s) s", common)
        self.assertIn("Translate.el0ReadByte? (seeReset s)", common)

    def test_word(self):
        for src, dst, imm in [(0, 0, 1), (0, 0, 9), (2, 7, 4095)]:
            rows = listing(("addImm", 1, dst, src, imm, 0), ("ret", 30))
            abi = Interface(src, dst)
            out = emit(rows, abi)
            self.assertTrue(exact_scalar(rows, abi))
            self.assertIn(f"⟨{src}, none, {dst}, 0⟩", out)
            self.assertIn(f"setIfInBounds {dst} value", out)
            self.assertIn(f"Done s (f s.regs.gpr[{src}]) dst", out)
            self.assertIn("Recorded plan E (fun _ => False) steps", out)
            self.assertIn("At E (site img 0) s", out)
            self.assertIn("s.regs.gpr[30] = E.ret", out)
            self.assertIn("dst.regs._PC = E.ret", out)

    def test_multiple_writes(self):
        rows = listing(("orr", 1, 0, 0, 0, 31, 5), ("subImm", 1, 4, 5, 7, 0),
                       ("eorShift", 1, 0, 5, 0, 4, 0), ("ret", 30))
        abi = Interface(0, 0)
        self.assertFalse(exact_scalar(rows, abi))
        out = emit(rows, abi)
        self.assertIn("steps : Nat := 4", out)
        self.assertIn("Same s g ∧ g[0] = acc", out)
        self.assertIn("6 ≤ j →", out)
        with self.assertRaisesRegex(ValueError, "stale"):
            emit(rows, abi, steps=2)

    def test_unsupported_word(self):
        abi = Interface(0, 0)
        for reg in (18, 19, 29, 30, 31):
            name = "SP" if reg == 31 else f"X{reg}"
            with self.assertRaisesRegex(ValueError, rf"word 0 \(addImm\) writes {name}\. "):
                emit(listing(("addImm", 1, reg, 0, 1, 0), ("ret", 30)), abi)
        with self.assertRaisesRegex(ValueError, "RET X30"):
            emit(listing(("ret", 3)), abi)
        rows = listing(("addImm", 1, 0, 0, 1, 0), ("ret", 30))
        rows[0] = replace(rows[0], word=rows[0].word ^ 1024)
        with self.assertRaisesRegex(ValueError, "decoded row"):
            emit(rows, abi)

    def test_array_roles_and_scope(self):
        for base, cur, count, elem, acc in [(0, 3, 1, 2, 0), (0, 5, 1, 4, 0),
                                             (6, 9, 5, 8, 7)]:
            rows = listing(("orr", 1, 0, base, 0, 31, cur), ("cbz", 1, 3, count),
                           ("ldrPost", 1, 8, cur, elem), ("eorShift", 1, 0, elem, 0, count, acc),
                           ("ret", 30))
            out = emit(rows, Interface(base, acc, count), steps="if n == 0 then 3 else 5")
            self.assertIn(f"⟨{base}, some {count}, {acc}, 0⟩", out)
            self.assertIn(f"s.regs.gpr[{count}].toNat = xs.length", out)
            self.assertIn(f"s.regs.gpr[{base}].toNat + 8 * xs.length ≤ 2^55", out)
            self.assertIn(f"s.regs.gpr[{base}].toNat % 8 = 0", out)
            self.assertIn(f"(addr s.regs.gpr[{base}] i) 8 xs[i]", out)
            self.assertIn("Input s xs →", out)
            self.assertIn("if n == 0 then 3 else 5", out)
            self.assertIn("Recorded plan E (dataScope s xs) (steps xs.length)", out)
            self.assertIn(f"Same s g ∧ g[{acc}] = acc", out)
            boundary = max(cur, elem, acc) + 1
            self.assertEqual(preserve_from(rows), boundary)
            self.assertIn(f"{boundary} ≤ j →", out)

    def test_nonuniform_paths(self):
        rows = listing(("cbz", 1, 2, 1), ("ret", 30), ("movz", 1, 0, 0, 0), ("ret", 30))
        cost = "if n == 0 then 3 else 2"
        self.assertIn(cost, emit(rows, Interface(0, 0, 1), steps=cost))
        with self.assertRaisesRegex(ValueError, "array step"):
            emit(rows, Interface(0, 0, 1))
        with self.assertRaisesRegex(ValueError, "straight-line"):
            emit(rows, Interface(0, 0))

    def test_input_cost(self):
        rows = listing(("cbz", 1, 2, 1), ("ret", 30), ("movz", 1, 0, 0, 0), ("ret", 30))
        abi = Interface(0, 0, 1)
        prelude = "def visits (xs : List (BitVec 64)) := (xs.takeWhile (· != 0)).length"
        text = emit(rows, abi, steps=InputCost("2 + visits xs", prelude))
        self.assertIn(prelude + "\n\nabbrev steps (xs : List (BitVec 64)) : Nat := 2 + visits xs", text)
        for cost, arg in [(InputCost("2 + visits xs", prelude), "xs"), ("2 + n", "xs.length")]:
            out = emit(rows, abi, steps=cost)
            self.assertIn(f"abbrev costFor (xs : List (BitVec 64)) := steps {arg}\n", out)
            self.assertIn(f"Run E (steps {arg}) s dst", out)
            self.assertIn(f"Recorded plan E (dataScope s xs) (steps {arg}) s dst", out)
        for invalid in ("", "1\n2", None):
            with self.assertRaisesRegex(ValueError, "array step"):
                emit(rows, abi, steps=InputCost(invalid))

    def test_indexed_byte_access(self):
        abi = Interface(0, 0, 1)
        for tag in ("ldrbReg", "strbReg"):
            rows = listing((tag, 2, 3, 0, 0, 3), ("ret", 30))
            if tag == "ldrbReg":
                self.assertIn("4 ≤ j →", emit(rows, abi, steps="2"))
            else:
                with self.assertRaisesRegex(ValueError, "read-only"):
                    emit(rows, abi, steps="2")

    def test_reject_effects(self):
        with self.assertRaisesRegex(ValueError, "read-only"):
            emit(listing(("strPost", 1, 8, 0, 3), ("ret", 30)), Interface(0, 0, 1), steps="2")
        with self.assertRaisesRegex(ValueError, "read-only"):
            emit(listing(("ldrPost", 1, 8, 2, 3), ("ret", 30)), Interface(0, 0))
        with self.assertRaisesRegex(ValueError, "edge"):
            emit(listing(("jump", 9), ("ret", 30)), Interface(0, 0, 1), steps="2")


def negative_fixtures(source):
    """Mutate one scalar value equation or one ABI field per public file.

    Reuse the original imports and names. Only the author text changes, so
    the same compiled reduction theorem is responsible for rejecting it.
    """
    layout, symbols = declarations(source)
    lines = source.splitlines(keepends=True)
    cases = {"Positive": source}

    def edit(case, line, span, replacement):
        start, end = span
        old = lines[line]
        modified = old[:start] + replacement + old[end:]
        if old == modified or case in cases:
            raise ValueError(f"invalid mutation: {case}")
        cases[case] = "".join([*lines[:line], modified, *lines[line+1:]])

    def register(case, line, match, group):
        old = match[group]
        # An incorrect but legal GPR isolates shape mismatch from syntax errors.
        other = next(f"x{n}" for n in range(8) if f"x{n}" not in match.groups())
        if not old or not re.fullmatch(r"x\d+", old):
            raise ValueError("expected a GPR")
        edit(case, line, match.span(group), other)

    code = _headers(source).splitlines(keepends=True)
    model = re.compile(r"^\s*models\s+(\w+)\s+by\b")
    for i, line in enumerate(code):
        m = _ABI.match(line)
        if not m or m["symbol"] not in symbols:
            continue
        if m["view"]:
            if "WrongLength" not in cases:
                register("WrongLength", i, m, "length")
            continue
        if "WrongValue" in cases:
            continue
        if i+1 == len(lines) or not (binding := model.match(code[i+1])):
            raise ValueError("expected the scalar models line after certify")
        definition = re.compile(
            rf"^\s*def\s+{re.escape(binding[1])}\b[^=]*:=\s*(?P<rhs>.+?)\s*(?:--.*)?$")
        hits = [(k, d) for k, text in enumerate(code[:i]) if (d := definition.match(text))]
        if len(hits) != 1:
            raise ValueError("expected one single-line scalar model definition")
        k, d = hits[0]
        edit("WrongValue", k, d.span("rhs"), f"({lines[k][slice(*d.span('rhs'))]}) + 1")
        register("WrongInput", i, m, "input")
        register("WrongResult", i, m, "result")
        edit("WrongFrame", i, m.span("frame"), str(int(m["frame"]) + 16))
    if len(cases) != 6 or any(declarations(text) != (layout, symbols) for text in cases.values()):
        raise ValueError("expected scalar and array commands with unchanged symbols")
    return cases


class NegativeFixtures(unittest.TestCase):
    def test_one_change_per_case(self):
        source = """layout UnitTest from img using AAPCS64
/-
def inc (x : W) := x
certify UnitTest.f (x : W @ x0) returns x0 frame 0 keeps abi
-/
def inc (x : W) : W := x + 8 -- keep comment
certify UnitTest.f (x : W @ x0) returns x0 frame 0 keeps abi
  models inc by rfl
def reduce (xs : List W) := xs.foldl (· + ·) 0
certify UnitTest.g (xs : roArray W @ x0 length x1) returns x0 frame 0 keeps abi
  loop xs.prefix p => reduce p
  models reduce by all_goals simp [reduce, List.foldl_append]
"""
        cases = negative_fixtures(source)
        self.assertEqual(cases.pop("Positive"), source)
        self.assertEqual(len(set(cases.values())), 5)
        for text in cases.values():
            self.assertEqual(sum(a != b for a, b in zip(text.splitlines(), source.splitlines())), 1)
        self.assertIn(":= (x + 8) + 1 -- keep comment", cases["WrongValue"])
        self.assertIn("@ x1) returns x0", cases["WrongInput"])
        self.assertIn("@ x0) returns x1", cases["WrongResult"])
        self.assertIn("@ x0 length x2", cases["WrongLength"])
        self.assertIn("frame 16", cases["WrongFrame"])
        with self.assertRaises(ValueError):
            negative_fixtures(source.split("def reduce")[0])


if __name__ == "__main__":
    import argparse
    from pathlib import Path

    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--source", required=True, type=Path)
    parser.add_argument("--out-dir", required=True, type=Path)
    opts = parser.parse_args()
    fixtures = negative_fixtures(opts.source.read_bytes().decode("utf-8"))
    opts.out_dir.mkdir(parents=True, exist_ok=False)
    for name, text in fixtures.items():
        dest = opts.out_dir / f"{name}.lean"
        with dest.open("xb") as stream:
            stream.write(text.encode("utf-8"))
        print(dest)
