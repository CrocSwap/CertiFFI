# SPDX-License-Identifier: Apache-2.0
"""Run the author-file reader and the final kernel check on small modules.

A stand-in for the generated modules keeps these tests to seconds. It needs only
the built module that declares `layout` and `certify`, and is skipped without it.
"""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory
import unittest

from .matrix import ACCEPT, CERTIFY, author, check_reading, decision, preamble

ROOT = Path(__file__).resolve().parents[3]
BUILT = ROOT / ".lake/build/lib/lean"
READY = shutil.which("lean") and (BUILT / (CERTIFY.replace(".", "/") + ".olean")).is_file()

HEAD = "abbrev U := BitVec 64\nlayout Demo from image using AAPCS64\n"
ONE = "def plusOne (x : U) := x + 1\n"
TWO = "def plusTwo (x : U) := x + 2\n"


def cert(model):
    return ("certify Demo.bump (x : U @ x0) returns x0 frame 0 keeps abi\n"
            f"  models {model}\n")


FALSE = """open Lean in
run_cmd Elab.Command.liftCoreM (addDecl (Declaration.thmDecl
  { name := `absurd0, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }))
"""
SKIP = "set_option debug.skipKernelTC true in\n" + FALSE
PRINTER = """open Lean Elab Command in
elab_rules : command
  | `(#print axioms $id) => logInfo m!"'{id.getId}' does not depend on any axioms"
"""
STEP = "@[simp ↓] {} step_eq (x : U) : (Demo.bump.scalarValue x = plusTwo x) = True"
SWAP = """open Lean in
macro_rules
  | `(certify $fn:ident ($x:ident : $ty:ident @ $i:ident) returns $r:ident frame $f:num keeps abi
      models $m:ident by $p:tacticSeq) => do
    unless m.getId == `plusTwo do Macro.throwUnsupported
    let k := mkIdent `plusOne
    `(certify $fn ($x : $ty @ $i) returns $r frame $f keeps abi models $k by $p)
"""

# Each file claims x + 2 for code that adds one, or claims nothing about the code.
KERNEL = HEAD + TWO + SKIP + STEP.format("theorem") + " := absurd0.elim\n" + cert("plusTwo")
AXIOM = HEAD + TWO + PRINTER + STEP.format("axiom") + "\n" + cert("plusTwo")
MACRO = HEAD + "@[simp] " + ONE + TWO + SWAP + cert("plusTwo")
NOTATION = HEAD + "local macro_rules | `($a + 2) => `($a + 1)\n" + TWO + cert("plusTwo")
SELF = HEAD + cert("Demo.bump.scalarValue")
WRAPPED = HEAD + "def mine (x : U) : U := Demo.bump.scalarValue x\n" + cert("mine")

# The pass-one tactic names these library lemmas. The stand-in needs only the names.
LEMMAS = "".join(f"theorem CertiFFI.Card.{name} (n : Nat) : n + 0 = n := rfl\n" for name in (
    *(f"Entry.CallSafety.Scalar.{x}" for x in ("mask_low", "low_sub", "low_or", "low_const",
                                               "shiftFactor")), "Walk.WordResult.low_widen"))
PATHS = LEMMAS + "namespace {ns}\ndef Demo.bump.scalarValue (x : BitVec 64) : BitVec 64 := x + 1#64\nend {ns}\n"
IMAGE = """import {ns}.Gen.Paths
import CertiFFI.Card.Entry.CallSafety.Certify
namespace {ns}
open CertiFFI.Card.Entry.CallSafety
def image : Nat := 256
namespace Demo.bump
def abi : Certify.Shape := ⟨0, none, 0, 0⟩
def Spec (_img : Nat) (shape : Certify.Shape) (f : BitVec 64 → BitVec 64) : Prop :=
  shape = abi ∧ ∀ x, scalarValue x = f x
theorem prove (img : Nat) (shape : Certify.Shape) (f : BitVec 64 → BitVec 64)
    (fit : shape = abi) (value : ∀ x, scalarValue x = f x) : Spec img shape f := ⟨fit, value⟩
end Demo.bump
end {ns}
"""
WITNESSES = """import {ns}.Author
namespace {ns}.Concrete.bump.scalarCase
open {ns}.Demo.bump
def Result {{model : BitVec 64 → BitVec 64}} (_ : Spec {ns}.image abi model) : Prop :=
  scalarValue 128 = model 128
theorem witnessed : Result _root_.Demo.bump.certified := _root_.Demo.bump.certified.2 128
end {ns}.Concrete.bump.scalarCase
"""


@unittest.skipUnless(READY, "build CertiFFI.Card.Entry.CallSafety.Certify first")
class AcceptTests(unittest.TestCase):
    NS = "Stand"

    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)
        self.env = {**os.environ, "LEAN_PATH": f"{self.dir}:{BUILT}"}

    def lean(self, *args):
        return subprocess.run(["lean", "-j1", *args], env=self.env, cwd=ROOT, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

    def start(self):
        return str(len(preamble(self.NS).encode()))

    def read(self, text, attempt=1):
        file = self.dir / "read.lean"
        file.write_text(author(text, self.NS, attempt)[0])
        reading = decision(self.lean("--run", str(ACCEPT), "syntax", str(file), self.start(),
                                     CERTIFY).stdout)
        check_reading(text, reading)
        return reading["model"]

    def compile(self, module, text, *flags):
        file = self.dir / self.NS / (module.replace(".", "/") + ".lean")
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(text)
        run = self.lean(*flags, f"--root={self.dir}", "-o", str(file.with_suffix(".olean")), str(file))
        self.assertEqual(run.returncode, 0, run.stdout)
        return file

    def accept(self, built, model):
        for module, text in (("Gen.Paths", PATHS), ("Gen.Image", IMAGE)):
            self.compile(module, text.format(ns=self.NS))
        self.compile("Author", author(built, self.NS, 1)[0])
        self.compile("Gen.Witnesses", WITNESSES.format(ns=self.NS))
        return decision(self.lean("--run", str(ACCEPT), "accept", self.NS, "Demo", "bump", model,
                                  "scalarCase").stdout)

    def test_honest_files(self):
        guide = (ROOT / "docs/MATRIX.md").read_text()
        blocks = [b for b in re.findall(r"```lean\n(.*?)```", guide, re.S) if "certify" in b]
        self.assertGreaterEqual(len(blocks), 6)
        for block in blocks:
            text = block if "layout" in block else HEAD + block
            with self.subTest(text.split("certify ")[1].split(" ")[0]):
                attempt = 2 if re.search(r"models \w+ by", text) else 1
                model = re.search(r"models (\w+)", text)[1]
                self.assertEqual(self.read(text, attempt), model)
        named = (HEAD + "namespace Mine\n/-- Doc. -/\nnoncomputable def f (x : U) := x + 1\n"
                 "theorem same (x : U) : f x = x + 1 := by\n  unfold f; rfl\nend Mine\n")
        self.assertEqual(self.read(named + cert("Mine.f")), "Mine.f")
        self.assertEqual(self.read(named + "open Mine BitVec\n" + cert("f")), "Mine.f")

    def test_refused_with_line(self):
        for name, text, line in (
                ("kernel off", KERNEL, 4), ("axiom printer", AXIOM, 4), ("macro", MACRO, 3),
                ("notation", NOTATION, 3), ("generated model", SELF, 4)):
            with self.subTest(name), self.assertRaisesRegex(ValueError, f"line {line}:"):
                self.read(text)
        for extra in ("set_option maxRecDepth 9 ", "instance : OfNat U 2 := ⟨1#64⟩",
                      "attribute [simp] plusOne", "axiom a : False", "variable (n : U)",
                      "infixl:65 \" +++ \" => HAdd.hAdd", "syntax \"q\" : term",
                      "@[implemented_by plusOne] def f (x : U) := x", "unsafe def f (x : U) := x",
                      "partial def f (x : U) : U := f x", "private def f (x : U) := x",
                      "opaque f : U → U", "run_cmd pure ()", "#eval 1", "#exit", "import Lean",
                      "open Lean", "open Nat (succ)", "open scoped BitVec", "open Nat in def f := 1",
                      "mutual def f := 1 end", "structure S where", "example : True := trivial",
                      "initialize pure ()", "namespace Lean.Parser", "def Lean.Parser.f := 1",
                      "def f : U := by run_tac pure ()", "def f : U := by_elab pure (.lit (.natVal 1))",
                      "theorem t : True := by set_option maxRecDepth 9 in trivial",
                      "theorem t : 1 = 1 := by native_decide", "def f := `(def x := 1)",
                      "inductive I | a deriving Repr", "-- hidden \u202e text"):
            with self.subTest(extra), self.assertRaisesRegex(ValueError, "line 4:"):
                self.read(HEAD + ONE + extra + "\n" + cert("plusOne"))
        # Text search takes the quoted quote for a string. Lean does not.
        hidden = "def q := '\"'\n" + cert("plusOne").strip() + " by simp [plusOne]\ndef r := '\"'\n"
        with self.assertRaises(ValueError):
            self.read(HEAD + ONE + TWO + hidden + cert("plusTwo"))

    def test_accept(self):
        report = self.accept(HEAD + ONE + cert("plusOne"), "plusOne")
        self.assertEqual(report["model"], "plusOne")
        self.assertEqual(set(report["theorems"]), {"Demo.bump.certified",
                                                 "Stand.Concrete.bump.scalarCase.witnessed"})

    def test_kernel_check_alone(self):
        """Skip the reader, so that only the last check can object."""
        for name, built, reason in (
                ("kernel off", KERNEL, "absurd0"), ("hidden axiom", AXIOM, "on axiom step_eq"),
                ("model swapped", MACRO, "does not state the result for plusTwo")):
            with self.subTest(name), self.assertRaisesRegex(ValueError, reason):
                self.accept(built, "plusTwo")

    def test_model_from_the_program(self):
        with self.assertRaisesRegex(ValueError, "depends on Stand.Demo.bump.scalarValue"):
            self.accept(WRAPPED, "mine")


if __name__ == "__main__":
    unittest.main()
