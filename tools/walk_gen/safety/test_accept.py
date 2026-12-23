# SPDX-License-Identifier: Apache-2.0
"""Run the author-file reader and the final kernel check on small modules.

A stand-in for the generated modules keeps these tests to seconds. It needs only
the built modules that declare `layout` and `certify`, and is skipped without them.
"""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory
import unittest

from .matrix import ACCEPT, CERTIFY, READERS, author, check_reading, decision, form, offset

ROOT = Path(__file__).resolve().parents[3]
BUILT = ROOT / ".lake/build/lib/lean"
READY = shutil.which("lean") and all((BUILT / (m.replace(".", "/") + ".olean")).is_file()
                                     for m in (CERTIFY, *READERS.values()))

HEAD = "abbrev U := BitVec 64\nlayout Demo from image using AAPCS64\n"
ONE = "def plusOne (x : U) := x + 1\n"
TWO = "def plusTwo (x : U) := x + 2\n"


def rendered(text, ns):
    return author(text, ns, 2 if re.search(r"models \w+ by\b", text) else 1)[0]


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


@unittest.skipUnless(READY, "build CertiFFI.Card.Entry.CallSafety.ExitCertify first")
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

    def read(self, text, attempt=1):
        file = self.dir / "read.lean"
        source = author(text, self.NS, attempt)[0]
        file.write_text(source)
        reading = decision(self.lean("--run", str(ACCEPT), "syntax", str(file), str(offset(source, text)),
                                     READERS.get(form(text), CERTIFY)).stdout)
        check_reading(text, reading)
        return reading["model"]

    def compile(self, module, text, *flags):
        file = self.dir / self.NS / (module.replace(".", "/") + ".lean")
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(text)
        run = self.lean(*flags, f"--root={self.dir}", "-o", str(file.with_suffix(".olean")), str(file))
        self.assertEqual(run.returncode, 0, run.stdout)
        return file

    def build(self, built):
        for module, text in (("Gen.Paths", PATHS), ("Gen.Image", IMAGE)):
            self.compile(module, text.format(ns=self.NS))
        self.compile("Author", rendered(built, self.NS))

    def accept(self, built, model, shape='["BoundShape.mk", false, 0, ["none"], 0, 0]'):
        self.build(built)
        self.compile("Gen.Witnesses", WITNESSES.format(ns=self.NS))
        return decision(self.lean("--run", str(ACCEPT), "accept", self.NS, "Demo", "bump", model, shape,
                                  "scalarCase").stdout)

    def meaning(self, built, shown=None):
        """Inspect the compiled model. Show the reader another text to test this step alone."""
        self.build(built)
        file = self.dir / "shown.lean"
        source = rendered(shown or built, self.NS)
        file.write_text(source)
        return decision(self.lean("--run", str(ACCEPT), "model", str(file),
                                  str(offset(source, shown or built)),
                                  self.NS).stdout)["model"]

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
        self.assertEqual(self.read(named + "open Mine Nat\n" + cert("f")), "Mine.f")

    def test_search_reading_has_precedence(self):
        # These tokens also form a record fold. Two readings would be a refused choice.
        text = HEAD + ("abbrev U32 := BitVec 32\ndef f (xs : List U32) (k : U32) : U := BitVec.ofNat 64 (xs.idxOf k)\n"
                       "certify Demo.a (xs : roArray U32 @ x0 length x1) (k : U32 @ x2) "
                       "returns x0 frame 0 keeps abi\n  models f\n")
        self.assertEqual(self.read(text), "f")
        with self.assertRaisesRegex(ValueError, "'axiom' is not allowed"):
            self.read(text.replace("def f", "axiom g : False\ndef f"))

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
                      "theorem t : False := sorry", "theorem t : False := by sorry",
                      "theorem t : False := by admit", "theorem t : 1 = 1 := by decide +native",
                      "theorem t : 1 = 1 := by decide (config := { native := true })",
                      "theorem t : 1 = 1 := by bv_decide",
                      "inductive I | a deriving Repr", "-- hidden \u202e text", "-- \ufe0f",
                      "-- \u200b", "-- \u00a0", "-- \u3164", "-- \u034f", "-- \U000e0041", "-- \t"):
            with self.subTest(extra), self.assertRaisesRegex(ValueError, "line 4:"):
                self.read(HEAD + ONE + extra + "\n" + cert("plusOne"))
        # Text search takes the quoted quote for a string. Lean does not.
        hidden = "def q := '\"'\n" + cert("plusOne").strip() + " by simp [plusOne]\ndef r := '\"'\n"
        with self.assertRaises(ValueError):
            self.read(HEAD + ONE + TWO + hidden + cert("plusTwo"))

    def test_namespaces(self):
        """Library namespaces can switch on notation, instances or numerals."""
        for name in ("BitVec", "Int", "List", "Fin", "Nat", "Lean", "Std"):
            for text in (f"namespace {name}\nend {name}", f"theorem {name}.mine : True := trivial"):
                with self.subTest(text), self.assertRaisesRegex(ValueError, "line 4: .*library"):
                    self.read(HEAD + ONE + text + "\n" + cert("plusOne"))
        for name in ("BitVec", "Int", "List", "Fin", "Std", "Unknown"):
            with self.subTest(name), self.assertRaisesRegex(ValueError, "line 4: .*namespace"):
                self.read(HEAD + ONE + f"open {name}\n" + cert("plusOne"))
        # Lean also looks for the opened name below the namespaces opened earlier.
        nested = "namespace A.Nat\nend A.Nat\nopen A\nopen Nat\n"
        self.assertEqual(self.read(HEAD + ONE + nested + cert("plusOne")), "plusOne")
        scoped = HEAD + "def plusOne (x : U) := x + 1#'(by decide)\n" + cert("plusOne")
        with self.assertRaisesRegex(ValueError, "line 3: does not parse"):
            self.read(scoped)

    def test_existential_binders(self):
        for prop in ("∃ x : U, x = 0", "∃ (x : U) (y : U), x = y"):
            self.assertEqual(self.read(HEAD + f"def ok : Prop := {prop}\n" + ONE + cert("plusOne")),
                             "plusOne")
        for prop in ("∃ x : U, letI : OfNat U 2 := ⟨1#64⟩; x = 2",
                     "∃ x : (letI : OfNat U 2 := ⟨1#64⟩; U), x = 2"):
            with self.assertRaisesRegex(ValueError, "not supported in a def"):
                self.read(HEAD + f"def bad : Prop := {prop}\n" + ONE + cert("plusOne"))

    def test_definitions_use_a_positive_list(self):
        for body in ("letI : OfNat U 2 := ⟨1#64⟩\n  x + 2", "haveI : OfNat U 2 := ⟨1#64⟩\n  x + 2",
                     "x + @OfNat.ofNat U 2 ⟨1#64⟩", "x + OfNat.ofNat (self := ⟨1#64⟩) 2",
                     "(fun [OfNat U 2] => x + 2)", "Id.run do return x", "x + inferInstanceAs U"):
            with self.subTest(body), self.assertRaisesRegex(ValueError, "not supported in a def"):
                self.read(HEAD + f"def plusTwo (x : U) : U :=\n  {body}\n" + cert("plusTwo"))
        with self.assertRaisesRegex(ValueError, "line 3: .*not supported in a def"):
            self.read(HEAD + "def two [OfNat U 2] : U := 2\n" + TWO + cert("plusTwo"))

    def test_instances_in_the_elaborated_model(self):
        plain = HEAD + TWO + cert("plusTwo")
        self.assertEqual(self.meaning(HEAD + ONE + cert("plusOne")), "plusOne")
        two = "def plusTwo (x : U) : U :=\n  "
        fake = "⟨1#64⟩"
        attacks = {
            # The reader allows the first four.
            "let": two + f"let _i : OfNat U 2 := {fake}\n  x + 2\n",
            "let operator": two + "let _i : HAdd U U U := ⟨fun a _ => a + 1#64⟩\n  x + 2\n",
            "binder": two + f"(fun (_i : OfNat U 2) => x + 2) {fake}\n",
            "helper": f"def two (_i : OfNat U 2) : U := 2\n{two}x + two {fake}\n",
            "letI": two + f"letI : OfNat U 2 := {fake}\n  x + 2\n",
            "haveI": two + f"haveI : OfNat U 2 := {fake}\n  x + 2\n",
            "explicit": two + f"x + @OfNat.ofNat U 2 {fake}\n",
            "operator": two + "@HAdd.hAdd U U U ⟨fun a _ => a + 1#64⟩ x 2\n",
            "named": two + f"x + OfNat.ofNat (self := {fake}) 2\n",
            "own instance": f"instance mine : OfNat U 2 := {fake}\n{two}x + 2\n",
            "author constant": f"abbrev mine : OfNat U 2 := {fake}\n{two}x + @OfNat.ofNat U 2 mine\n",
        }
        for i, (name, body) in enumerate(attacks.items()):
            text = HEAD + body + cert("plusTwo")
            text = text.replace("models plusTwo\n", "models plusTwo by\n    intros; rfl\n")
            with self.subTest(name), self.assertRaisesRegex(ValueError, "(?s)usual meaning.*"
                                                            "(local instance|not the library's)"):
                self.meaning(text, text if i < 4 else plain)

    def test_ordinary_models_keep_their_instances(self):
        text = HEAD + """def clamp {n : Nat} (x y : BitVec n) : BitVec n := if x < y then x else y
def pick (x : U) : U := if x == 3 && x ≠ 4 then x - 1 else x * 2 ^^^ (x >>> 3)
def len : List U → Nat
  | [] => 0
  | _ :: xs => len xs + 1
def halve (n : Nat) : Nat := if h : n < 2 then n else halve (n / 2) + 1
termination_by n
decreasing_by omega
def fold (xs : List U) : U := (xs.map (· &&& 0xff#64)).foldl (fun a b => max a b + b) 0
def word (x : U) : U := let y := x + 0; match y.toNat with
  | 0 => 1
  | n + 1 => BitVec.ofNat 64 (n + 2)
theorem word_eq (x : U) : word x = x + 1 := by
  apply BitVec.eq_of_toNat_eq
  unfold word
  have := x.isLt
  simp only [BitVec.add_zero]
  split <;> simp_all [BitVec.toNat_add] <;> omega
def all (x : U) : U :=
  if clamp x x + pick x + fold [x] + BitVec.ofNat 64 (len [x] + halve 9) = 0 then word x else word x
""" + cert("all").replace("models all\n", "models all by\n    simp [Demo.bump.scalarValue, all, word_eq]\n")
        self.assertEqual(self.meaning(text), "all")

    def test_record_order(self):
        # The model ignores both fields. The certificate alone therefore
        # cannot reveal a transposition of these equal-width projections.
        from .matrix import declared_shape
        from .record_spec import interfaces

        text = """layout Demo from image using AAPCS64 record Row stride 8 [tag : U32 @ 0, weight : U32 @ 4]
def zeroFold (_ : List Row) (_ : BitVec 32) := 0#64
certify Demo.bump (rs : roArray Row @ x0 length x1)
  (k : U32 @ x2) returns x0 frame 0 keeps abi models zeroFold
"""
        a = interfaces(text)[1]["bump"]
        shape = json.dumps(declared_shape(a))
        self.compile("Gen.Paths", "def unused := 0")
        image = f"""import {self.NS}.Gen.Paths
import CertiFFI.Card.Entry.CallSafety.Certify
namespace {self.NS}
open CertiFFI.Card.Entry.CallSafety
def image := 256
namespace Demo.bump
abbrev Record := BitVec 32 × BitVec 32
abbrev Record.f0 (r : Record) := r.1
abbrev Record.f4 (r : Record) := r.2
def abi : Certify.RecordShape := {a.lean_abi}
def Spec (_ : Nat) (s : Certify.RecordShape) (f : List Record → BitVec 32 → BitVec 64) :=
  s = abi ∧ ∀ xs k, 0 = f xs k
theorem prove (img : Nat) (s : Certify.RecordShape) (f : List Record → BitVec 32 → BitVec 64)
    (fit : s = abi) (eq : ∀ xs k, 0 = f xs k) : Spec img s f := ⟨fit, eq⟩
end Demo.bump
end {self.NS}
"""
        for swap in ("neither", "author", "machine"):
            with self.subTest(swap=swap):
                body = image if swap != "machine" else image.replace("r.1", "r.2")
                self.compile("Gen.Image", body)
                source = rendered(text, self.NS)
                if swap == "author":
                    # Simulate an incorrect layout expansion. The ABI remains identical.
                    source = source.replace(text.splitlines()[0], """layout Demo from image using AAPCS64
abbrev Row := BitVec 32 × BitVec 32
abbrev Row.tag (r : Row) := r.2
abbrev Row.weight (r : Row) := r.1
abbrev Row.recordABI : Nat × List CertiFFI.Card.Entry.CallSafety.Certify.RecordField :=
  (8, [⟨"tag", "U32", 0⟩, ⟨"weight", "U32", 4⟩])""")
                self.compile("Author", source)
                self.compile("Gen.Witnesses", f"import {self.NS}.Author")
                answer = self.lean("--run", str(ACCEPT), "accept", self.NS, "Demo", "bump",
                                   "zeroFold", shape).stdout
                if swap == "neither":
                    self.assertEqual(decision(answer)["model"], "zeroFold")
                else:
                    with self.assertRaisesRegex(ValueError, "is not projection 0"):
                        decision(answer)

    def test_accept(self):
        report = self.accept(HEAD + ONE + cert("plusOne"), "plusOne")
        self.assertEqual(report["model"], "plusOne")
        self.assertEqual(set(report["theorems"]), {"Demo.bump.certified",
                                                 "Stand.Concrete.bump.scalarCase.witnessed"})

    def test_kernel_check_alone(self):
        """Skip the reader, so that only the last check can object."""
        for name, built, reason in (
                ("kernel off", KERNEL, "absurd0"), ("hidden axiom", AXIOM, "on axiom step_eq"),
                ("unused axiom", HEAD + ONE + "axiom spare : False\n" + cert("plusOne"), "axiom spare"),
                ("model swapped", MACRO, "does not state the result for plusTwo")):
            with self.subTest(name), self.assertRaisesRegex(ValueError, reason):
                self.accept(built, "plusOne" if name == "unused axiom" else "plusTwo")

    def test_declared_interface_is_stated_apart(self):
        """The kernel compares the certify line itself, not a constant of the generated module."""
        for shape in ('["BoundShape.mk", false, 1, ["none"], 0, 0]',
                      '["BoundShape.mk", false, 0, ["some", 1], 0, 0]',
                      '["WriteShape.mk", ["list", "Arg"], ["Result.void"], ["Relation.single"], 0]'):
            with self.subTest(shape), self.assertRaisesRegex(ValueError, "does not state the result"):
                self.accept(HEAD + ONE + cert("plusOne"), "plusOne", shape)

    def test_writable_headers(self):
        copy = ("abbrev U8 := BitVec 8\nlayout Demo from image using AAPCS64\n{}"
                "certify Demo.o01 (dst : woArray U8 @ x0 length x2) (src : roArray U8 @ x1 length x2)\n"
                "  returns ptr dst @ x0 disjoint dst src frame 0 keeps abi\n  models f\n")
        good = "def f (_n : Nat) (xs : List U8) := xs\n"
        self.assertEqual(self.read(copy.format(good)), "f")
        for text in ("set_option maxHeartbeats 2000000\n" + good,
                     "def f (_n : Nat) (xs : List U8) :=\n  letI : Append (List U8) := ⟨fun a _ => a⟩\n  xs ++ xs\n",
                     "local macro \"f\" : term => `(id)\n"):
            with self.subTest(text), self.assertRaisesRegex(ValueError, "line [34]:"):
                self.read(copy.format(text))

    def test_model_from_the_program(self):
        with self.assertRaisesRegex(ValueError, "depends on Stand.Demo.bump.scalarValue"):
            self.accept(WRAPPED, "mine")


if __name__ == "__main__":
    unittest.main()
