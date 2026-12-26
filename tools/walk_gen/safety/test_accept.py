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
from unittest.mock import patch

from . import user_text
from .matrix import (ACCEPT, CERTIFY, READERS, author, check_reading, decision, form, pass_two,
                     unread_names)
from .test_user_text import proofs

ROOT = Path(__file__).resolve().parents[3]
BUILT = ROOT / ".lake/build/lib/lean"
PACKAGES = [p for d in (ROOT / ".lake/packages").glob("*") for p in
            (d / ".lake/build/lib/lean", d / "model/.lake/build/lib/lean") if p.is_dir()]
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


def stated(text):
    return text.replace("  models plusTwo\n", "  models plusTwo by\n    simp only [step_eq]\n")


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
                                               "shiftFactor")),
    *(f"Entry.CallSafety.CompareValue.{x}" for x in ("lowWord", "lowValue", "lowExtend", "lowSub",
                                                     "oneBit", "signFill")),
    *(f"Entry.CallSafety.BranchValue.{x}" for x in ("shiftedOne", "shiftedMask", "listBits", "fieldValue",
                                                    "maskValue", "getBit", "lowCount", "subIf",
                                                    "addIf")),
    "Walk.WordResult.low_widen"))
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
CASES = """import {ns}.Gen.Image
namespace {ns}.Concrete.bump.scalarCase
open {ns}.Demo.bump
def Result {{model : BitVec 64 → BitVec 64}} (_ : Spec {ns}.image abi model) : Prop :=
  scalarValue 128 = model 128
end {ns}.Concrete.bump.scalarCase
"""
WITNESSES = """import {ns}.Gen.Cases
import {ns}.Author
theorem {ns}.Concrete.bump.scalarCase.witnessed :
    {ns}.Concrete.bump.scalarCase.Result _root_.Demo.bump.certified := _root_.Demo.bump.certified.2 128
"""


@unittest.skipUnless(READY, "build CertiFFI.Card.Entry.CallSafety.ExitCertify first")
class AcceptTests(unittest.TestCase):
    NS = "Stand"

    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)
        self.env = {**os.environ, "LEAN_PATH": ":".join(map(str, (self.dir, BUILT, *PACKAGES)))}

    def lean(self, *args):
        return subprocess.run(["lean", "-j1", *args], env=self.env, cwd=ROOT, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

    def readings(self, text, attempt=1):
        """The models of all certify lines, in file order."""
        file = self.dir / "read.lean"
        source = author(text, self.NS, attempt)[0]
        file.write_text(source)
        reading = decision(self.lean("--run", str(ACCEPT), "syntax", str(file), str(user_text.begin(text.encode(), source.encode(), self.NS, attempt)),
                                     READERS.get(form(text), CERTIFY)).stdout)
        check_reading(text, reading)
        # Every file that a test here accepts is also compared with the text that Lean got.
        user_text.compiled(text.encode(), source.encode(), self.NS, attempt, reading["proofs"])
        return reading["models"]

    def read(self, text, attempt=1):
        model, = self.readings(text, attempt)
        return model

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
        self.compile("Gen.Cases", CASES.format(ns=self.NS))
        self.compile("Gen.Witnesses", WITNESSES.format(ns=self.NS))
        return self.ask("bump", model, shape, "scalarCase")

    def ask(self, symbol, model, shape, *cases, interrupted=False):
        request = json.dumps([dict(symbol=symbol, model=model, shape=json.loads(shape), cases=cases,
                                   interrupted=interrupted, code="not compared")])
        return decision(self.lean("--run", str(ACCEPT), "accept", self.NS, "Demo", request).stdout)

    def meaning(self, built, shown=None):
        """Inspect the compiled model. Show the reader another text to test this step alone."""
        self.build(built)
        return self.shown(shown or built)

    def shown(self, text):
        return self.answer(text)["models"][0]

    def answer(self, text):
        """Inspect a model of the file built last."""
        file = self.dir / "shown.lean"
        source = rendered(text, self.NS)
        file.write_text(source)
        return decision(self.lean("--run", str(ACCEPT), "model", str(file),
                                  str(user_text.begin(text.encode(), source.encode(), self.NS, 1)), self.NS).stdout)

    @unittest.skipUnless((BUILT / "CertiFFI/Card/Entry/CallSafety/ValueLoop.olean").is_file(),
                         "build ValueLoop for the induction test")
    def test_value_reduction(self):
        # The stand-in has a real decreasing transition and an unconditional
        # specification. Only the abstract trace replaces the machine.
        self.compile("Gen.Paths", "namespace Stand\ndef marker := 0\nend Stand\n")
        self.compile("Gen.Image", """import Stand.Gen.Paths
import CertiFFI.Card.Entry.CallSafety.Certify
import CertiFFI.Card.Entry.CallSafety.ValueJoin
namespace Stand
open CertiFFI.Card.Entry.CallSafety
def image := 0
namespace Demo.count
abbrev Word := BitVec 64
def visit : Nat → Word ⊕ Nat
  | 0 => .inl 0
  | v+1 => .inr v
inductive Trace : Nat → Word → Nat → Prop where
  | done : Trace 0 0 3
  | next {v y n} : Trace v y n → Trace (v+1) y (3+n)
def shape : Certify.ValueShape := ⟨[.scalar 64 0],0,0⟩
def Spec (_ : Nat) (abi : Certify.ValueShape) (m : Word → Word) :=
  abi = shape ∧ ∀ x, ∃ n, Trace x.toNat (m x) n
structure Goals (x y : Word) (inv : Nat → Prop) (rank : Nat → Nat) : Prop where
  init : inv x.toNat
  preserve : ∀ v, inv (v+1) → inv v
  decrease : ∀ v, inv (v+1) → rank v < rank (v+1)
  finish : inv 0 → 0 = y
theorem prove (i : Nat) (abi : Certify.ValueShape) (m : Word → Word) (fit : abi = shape)
    (inv : Word → Nat → Prop) (rank : Word → Nat → Nat)
    (goals : ∀ x : Word, Goals x (m x) (inv x) (rank x)) :
    Spec i abi m := by
  have laws (x : Word) : ValueLoop.Laws visit x.toNat (m x) (inv x) (rank x) := by
    refine ⟨(goals x).init, ?_, ?_, ?_⟩
    · intro v w h e
      cases v <;> simp [visit] at e
      subst w
      exact (goals x).preserve _ h
    · intro v w h e
      cases v <;> simp [visit] at e
      subst w
      exact (goals x).decrease _ h
    · intro v y h e
      cases v <;> simp [visit] at e
      subst y
      exact (goals x).finish h
  refine ⟨fit, fun x => ⟨_, ValueLoop.run (laws x) (fun _ => 3) Trace ?_ ?_⟩⟩
  · intro v y _ h
    cases v <;> simp [visit] at h
    subst y
    exact .done
  · intro v w y n _ h t
    cases v <;> simp [visit] at h
    subst w
    exact .next t
end Demo.count
end Stand
""")
        text = HEAD + """def answer (_ : U) : U := 0
certify Demo.count (x : U @ x0) returns x0 frame 0 keeps abi
  loop (v) invariant (v ≤ x.toNat) decreases (v)
  models answer
"""
        self.compile("Author", rendered(text, self.NS), "-EhasSorry")
        proof = text.rstrip() + " by constructor <;> intros <;> first | rfl | omega\n"
        self.compile("Author", rendered(proof, self.NS), "-EhasSorry")
        self.compile("Gen.Cases", """import Stand.Gen.Image
namespace Stand.Concrete.count
open Stand.Demo.count
""" + "".join(f"""
namespace {kind}Case
def Result {{model : Word → Word}} (_ : Spec image shape model) : Prop :=
  ∃ n, Trace {x} (model {x}) n
theorem concrete_run {{model : Word → Word}} (cert : Spec image shape model) : Result cert := cert.2 {x}
end {kind}Case
""" for kind, x in (("zero", 0), ("scalar", 128))) + "end Stand.Concrete.count\n")
        self.compile("Gen.Witnesses", "import Stand.Gen.Cases\nimport Stand.Author\n" + "".join(f"""
theorem Stand.Concrete.count.{kind}Case.witnessed :
    Stand.Concrete.count.{kind}Case.Result _root_.Demo.count.certified :=
  Stand.Concrete.count.{kind}Case.concrete_run _root_.Demo.count.certified
""" for kind in ("zero", "scalar")))
        from . import matrix, value_loop
        abi = value_loop.interfaces(text)[1]["count"]
        shape = json.dumps(matrix.declared_shape(abi))
        def check(desc, *cases):
            return self.ask("count", "answer", desc, *cases)
        cases = ("zeroCase", "scalarCase")
        self.assertEqual(len(check(shape, *cases)["theorems"]), 3)
        for bad in (shape.replace("64, 0", "32, 0"), shape.replace("64, 0", "64, 1")):
            with self.subTest(shape=bad), self.assertRaisesRegex(ValueError, "does not state"):
                check(bad, *cases)
        with self.assertRaisesRegex(ValueError, "does not state"):
            check(shape, *cases, "missingCase")
        for original, invalid in [("decreases (v)", "decreases (0)"),
                                  ("v ≤ x.toNat", "False"), ("U := 0", "U := 1")]:
            with self.subTest(invalid=invalid):
                file = self.dir / "Bad.lean"
                file.write_text(rendered(text.replace(original, invalid), self.NS))
                run = self.lean("-EhasSorry", str(file))
                self.assertNotEqual(run.returncode, 0, run.stdout)
                self.assertIn("unsolved goals", run.stdout)
                if invalid == "decreases (0)":
                    from .matrix import loop_goals
                    self.assertIn("case decrease", loop_goals(run.stdout))

    def test_value_annotations(self):
        from .test_value_loop import SOURCE
        self.assertEqual(self.read(SOURCE), "result")
        self.assertEqual(self.read(HEAD + ONE + cert("plusOne")), "plusOne")
        self.assertEqual(self.read(SOURCE.replace("(xs : roArray U32 @ x0 length x1)",
                                                  "(n : U @ x0)").replace("xs.length", "n.toNat")),
                         "result")

    def test_honest_files(self):
        guide = (ROOT / "docs/MATRIX.md").read_text()
        blocks = [b for b in re.findall(r"```lean\n(.*?)```", guide, re.S) if "certify" in b]
        self.assertGreaterEqual(len(blocks), 6)
        for block in blocks:
            text = block if "layout" in block else HEAD + block
            with self.subTest(text.split("certify ")[1].split(" ")[0]):
                attempt = 2 if re.search(r"models \w+ by", text) else 1
                models = re.findall(r"models (\w+)", text)
                self.assertEqual(len(models), len(re.findall(r"(?m)^certify ", text)))
                self.assertEqual(self.readings(text, attempt), models)
        named = (HEAD + "namespace Mine\n/-- Doc. -/\ndef f (x : U) := x + 1\n"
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

    # What stands before the certify line, or in the place of its proof, and a word of the refusal.
    NOT_BY_HAND = {
        "decide +native": (": 2 + 2 = 4 := by decide +native", "."), "simp +decide": (": 2 + 2 = 4 := by simp +decide", r"\+kernel"),
        "decide +revert": (": 2 + 2 = 4 := by decide +revert", r"\+kernel"),
        "kernel := true": (": 2 + 2 = 4 := by decide (kernel := true)", "list"),
        "config": (": 2 + 2 = 4 := by decide (config := { kernel := true })", "list"),
        "native_decide": (": 2 + 2 = 4 := by native_decide", "native_decide"), "sorry": (": 2 + 2 = 4 := by sorry", "sorry"),
        "sorry term": (": 2 + 2 = 4 := sorry", "sorry"), "admit": (": 2 + 2 = 4 := by admit", "admit"),
        "bv_decide": ("(x : U) : x + 0 = x := by bv_decide", "bv_decide"), "grind": (": 1 = 1 := by grind", "grind"),
        "conv": ("(a b : Nat) : a + b = b + a := by conv => lhs; rw [Nat.add_comm]", "conv"),
        "exact?": (": 1 = 1 := by exact?", "list"), "simp?": (": 1 = 1 := by simp?", "list"),
        "run_tac": (": 1 = 1 := by run_tac return", "run_tac"), "by_elab": (": 1 = 1 := by_elab return default", "by_elab"),
        "open in": (": 1 = 1 := by open Nat in rfl", "open"), "open in, term": (": 1 = 1 := open Nat in rfl", "open"),
        "set_option in": (": 1 = 1 := by set_option maxRecDepth 9 in rfl", "set_option"),
        "do": (": 1 = 1 := (do rfl)", "list"), "trace": (': 1 = 1 := by trace "x"; rfl', "trace"),
        "dbg_trace": (': 1 = 1 := by dbg_trace "x"; rfl', "dbg_trace"),
        "included file": (': (include_str "x").length = 1 := by rfl', "include_str"),
        "quotation": (": 1 = 1 := by exact `(x)", "."), "native inside": (": 1 = 1 := by first | native_decide | rfl", "native_decide"),
    }
    NOT_A_COMMAND = ("open Nat", "open Demo", "open scoped BitVec", "open Nat in theorem s : 1 = 1 := rfl", "attribute [simp] plusOne",
                     "@[simp] theorem s : 1 = 1 := rfl", "@[csimp] theorem s : plusOne = plusOne := rfl",
                     "unsafe def s : Nat := 0", "instance : Add Bool := ⟨or⟩", "local instance : Add Bool := ⟨or⟩",
                     'macro "zap" : tactic => `(tactic| rfl)', 'notation "zap" => (0 : Nat)', "axiom s : False",
                     "set_option maxRecDepth 9", "set_option maxRecDepth 9 in theorem s : 1 = 1 := rfl", "#eval 1",
                     'elab "zap" : tactic => return', "theorem Demo.bump.certified : True := trivial")
    BY_HAND = (
        "(n : Nat) : n = 0 ∨ 0 < n := by\n  cases n\n  · left; rfl\n  · rename_i k; right; omega",
        "(a b : Nat) (h : a + 0 = b) : a + 0 = b + 0 := by\n  simp only [Nat.add_zero] at h ⊢\n  exact h", ": 2 + 3 = 3 + 2 := Nat.add_comm ..",
        ": ∀ j < 3, j ≤ 2 := fun j h => by omega", ": ∃ j ≤ 3, j ≠ 0 := ⟨1, by omega, by omega⟩", ": ∀ j ≠ 0, 0 < j := fun j h => by omega",
        ": 2 + 2 = 4 := by decide +kernel", "(a : Nat) : a + 0 = a := calc a + 0 = a := Nat.add_zero a",
        "(p q : Prop) (hp : p) (hq : q) : p ∧ q ∨ q := by\n  first | (left; constructor <;> assumption) | (right; assumption)",
        "(a b : Nat) (h : a + 0 = b) : b = a := by\n  simp only [Nat.add_zero] at h\n  exact h.symm",
        "(n : Nat) : n = 0 ∨ 0 < n := by\n  cases n with\n  | zero => left; rfl\n  | succ k => right; omega",
        "(n : Nat) : 0 + n = n := by\n  induction n with\n  | zero => rfl\n  | succ k ih => rw [← Nat.add_assoc, ih]",
        "(a : Nat) : a = a := by\n  suffices h : a = a from h\n  rfl", "(f : Nat → Nat) : (fun x => f x) = f := by\n  funext x\n  rfl",
        "(a b : Nat) (h : a = b) (k : b = 3) : a = 3 := by rwa [← h] at k", ": ∃ n : Nat, n = 3 := by exists 3",
        "(n : Nat) : n = n := match n with\n  | 0 => rfl\n  | _ + 1 => rfl",
        ": ∀ p q : Prop, p ∧ q → q := by\n  rintro p q ⟨_, h⟩\n  exact h", "(a b : U) (h : a < b) : a ≠ b := by bv_omega",
        "(a : Nat) (h : a + 0 = 1) : a = 1 := by simpa using h",
        "(p q : Prop) (h : p ∨ q) : q ∨ p := by\n  cases h\n  case inl h => exact Or.inr h\n  case inr h => exact Or.inl h")

    def test_proof_by_hand(self):
        """`proofForms` is trusted. With --by-hand each text of the first two lists is refused, and each of the third is read."""
        def file(before):
            return HEAD + ONE + before + "\n" + cert("plusOne by\n    intro x\n    rfl")
        cases = [(name, file("theorem t " + text), word) for name, (text, word) in self.NOT_BY_HAND.items()]
        cases += [(text, file(text), ".") for text in self.NOT_A_COMMAND]
        cases += [("proof: " + word, file("").replace("    rfl\n", f"    {word}\n"), ".") for word in ("sorry", "grind", "conv => rfl", "exact?")]
        cases += [(text, file("theorem t " + text), None) for text in self.BY_HAND] + [("nothing before", file(""), None)]
        # One Lean process reads several files. Each answer is one line, as from the program itself.
        text = ACCEPT.read_text()
        (self.dir / "accepting.lean").write_text(text[:text.rindex("unsafe def main := ")])
        run = self.lean(f"--root={self.dir}", "-o", str(self.dir / "accepting.olean"), str(self.dir / "accepting.lean"))
        self.assertEqual(run.returncode, 0, run.stdout)
        (self.dir / "all.lean").write_text("import accepting\nunsafe def main (args : List String) : IO Unit := do\n"
                                 "  for a in args do discard <| PageOne.main (a.splitOn \"|\")\n")
        asked = []
        for i, (_, text, _) in enumerate(cases):
            source = author(text, self.NS, 2)[0]
            (self.dir / f"case{i}.lean").write_text(source)
            begin = user_text.begin(text.encode(), source.encode(), self.NS, 2)
            asked.append(f"syntax|{self.dir}/case{i}.lean|{begin}|{CERTIFY}|hand")
        lines = []
        for i in range(0, len(asked), 5):  # Lean keeps every environment that it has read: ten files need up to 15 GB.
            run = self.lean("--run", str(self.dir / "all.lean"), *asked[i:i+5])
            self.assertEqual(run.returncode, 0, run.stdout)
            lines += run.stdout.splitlines()
        self.assertEqual(len(lines), len(cases), lines[-3:])
        for (name, _, word), line in zip(cases, lines, strict=True):
            with self.subTest(name):
                answer = json.loads(line)
                self.assertNotIn("failed", answer)
                if word is None:
                    self.assertNotIn("refused", answer)
                else:
                    self.assertRegex(str(answer.get("refused", "")), word)

    def test_axioms_by_name(self):
        """The reader sees only a name here. The walk over the axioms refuses it, also in a lemma that nothing uses."""
        with self.assertRaisesRegex(ValueError, "depend on axiom sorryAx"):
            self.accept(HEAD + ONE + "theorem t : 1 = 2 := sorryAx (1 = 2) false\n" + cert("plusOne"), "plusOne")

    def test_types_in_brackets(self):
        array = "(a : roArray (BitVec {}) @ x0 length x1) returns U32 @ x0"
        for line in (*(array.format(n) for n in (8, 16, 32, 64)),
                     "(a : roArray (BitVec 32) @ x0 length x1) (k : (BitVec 32) @ x2) returns U32 @ x0",
                     "(a : roArray (BitVec 32) @ x0 endAt x1) (b : roArray (BitVec 32) @ x2 sameLength a) returns U32 @ x0",
                     "(d : woArray (BitVec 8) @ x0 length x2) (a : roArray (BitVec 8) @ x1 length x2) returns void disjoint d a",
                     "(d : rwArray (BitVec 32) @ x0 fixed 4) returns void", "(x : (BitVec 64) @ x0) returns x0"):
            with self.subTest(line):
                text = HEAD + ONE + f"abbrev U32 := BitVec 32\ncertify Demo.a {line} frame 0 keeps abi\n  models plusOne\n"
                self.assertEqual(self.read(text), "plusOne")

    def test_refused_with_line(self):
        for name, text, line in (
                ("kernel off", KERNEL, 4), ("axiom printer", AXIOM, 4), ("macro", MACRO, 3),
                ("notation", NOTATION, 3), ("generated model", SELF, 4),
                ("fixpoint", HEAD + ONE + "def f (x : U) : Option U := f x\npartial_fixpoint\n" + cert("plusOne"), 5)):
            with self.subTest(name), self.assertRaisesRegex(ValueError, f"line {line}:"):
                self.read(text)
        for extra in ("set_option maxRecDepth 9 ", "instance : OfNat U 2 := ⟨1#64⟩",
                      "attribute [simp] plusOne", "axiom a : False", "variable (n : U)",
                      "infixl:65 \" +++ \" => HAdd.hAdd", "syntax \"q\" : term",
                      "@[implemented_by plusOne] def f (x : U) := x", "unsafe def f (x : U) := x",
                      "partial def f (x : U) : U := f x", "private def f (x : U) := x",
                      "noncomputable def f (x : U) := x", "/-- Doc. -/ noncomputable abbrev f : U := 5",
                      "noncomputable section", "open Classical", "set_option compiler.small 0",
                      "opaque f : U → U", "run_cmd pure ()", "#eval 1", "#exit", "import Lean",
                      "open Lean", "open Nat (succ)", "open scoped BitVec", "open Nat in def f := 1",
                      "mutual def f := 1 end", "alias f := plusOne", "structure S where", "example : True := trivial",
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
        for word, more in (("noncomputable", ". With this word a value could be chosen from a proof, and the pass message would "
                            "not show it. Write the value itself."), ("private", "")):
            with self.assertRaises(ValueError) as caught:
                self.read(HEAD + ONE + f"{word} def f (x : U) := x\n" + cert("plusOne"))
            self.assertIn(f"modifier '{word}' is not allowed{more}\n", f"{caught.exception}\n")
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

    def test_numeric_projections(self):
        for body in ("(p : U × U) : U := p.1", "(p : U × U) : U := p.2",
                     "(p : U × U × U) : U := p.2.1", "(p : U × U) : U := (p.2, p.1).1"):
            with self.subTest(body):
                self.assertEqual(self.read(HEAD + f"def part {body}\n" + ONE + cert("plusOne")),
                                 "plusOne")
        with self.assertRaisesRegex(ValueError, "line 3: .*not supported in a def"):
            self.read(HEAD + "def part (x : U) : U := (letI : OfNat U 2 := ⟨1#64⟩; (x + 2, x)).1\n"
                      + ONE + cert("plusOne"))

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

    def test_numbers_that_do_not_fit(self):
        advice = "Write a number below 256 or compare x.toNat"
        refused = (
            ("U8", "if x < 256 then 1 else 0", "256 does not fit BitVec 8, it would mean 0. " + advice),
            ("U8", "if x < 300 then 1 else 0", "300 does not fit BitVec 8, it would mean 44"),
            ("U8", "if x < 0x1_00 then 1 else 0", "256 does not fit BitVec 8"),
            ("U8", "if x = 256#8 then 1 else 0", "256 does not fit BitVec 8"),
            ("U8", "if x = BitVec.ofNat 8 256 then 1 else 0", "256 does not fit BitVec 8"),
            ("U8", "if (3 : Fin 3) = 1 then 1 else x.setWidth 64", "3 does not fit Fin 3, it would mean 0"),
            ("U8", "match x with | 7 => 1 | 300 => 300 | _ => 0", "300 does not fit BitVec 8, it would mean 44"),
            ("U8", "match x.toNat, x with | 256, 256#8 => 1 | _, _ => match x with | 257 => 1 | _ => 0",
             "257 does not fit BitVec 8, it would mean 1"),
            ("U8", "if let 256 := x then 1 else 0", "256 does not fit BitVec 8, it would mean 0"),
            ("U8", "if x matches 7 | 257 then 1 else 0", "257 does not fit BitVec 8, it would mean 1"),
            # Another match keeps the same number for a good reason, before or after.
            ("U8", "(match x with | 256 => 1 | _ => 0) + (match x.toNat with | 256 => 0 | _ => 0)",
             "256 does not fit BitVec 8, it would mean 0. " + advice),
            ("U8", "(match x.toNat with | 256 => 0 | _ => 0) + (match x with | 0 => 1 | _ => 0) + "
             "match x with | 256 => 1 | _ => 0", "256 does not fit BitVec 8"),
            ("U8", "(match x.toNat with | 256 => 0 | _ => 0) + match x with | 256#8 => 1 | _ => 0", "256 does not fit BitVec 8"),
            ("U8", "(match x.toNat with | 256 => 0 | _ => 0) + match x with | .ofNat 8 256 => 1 | _ => 0", "256 does not fit"),
            ("U8", "(match x.toNat with | 256 => 0 | _ => 0) + match x with | (256 : U8) => 1 | _ => 0", "256 does not fit"),
            ("U8", "if let 256 := x then 1 else if let 256 := x.toNat then 1 else 0", "256 does not fit BitVec 8"),
            ("U8", "if x matches 7 | 256 then 1 else if x.toNat matches 256 then 1 else 0", "256 does not fit BitVec 8"),
            ("U8", "match x.toNat, some x with | 256, _ => 1 | _, some 256 => 2 | _, _ => 0", "256 does not fit BitVec 8"),
            ("U8", "match (x, x.toNat) with | (256, 256) => 1 | _ => 0", "256 does not fit BitVec 8"),
            ("U8", "(fun | 256 => 1 | _ => (0 : U)) x + match x.toNat with | 256 => 0 | _ => 0", "256 does not fit BitVec 8"),
            ("U16", "if x < 65536 then 1 else 0", "65536 does not fit BitVec 16"),
            ("U32", "if x < 4294967296 then 1 else 0", "4294967296 does not fit BitVec 32"),
            ("U", "if x < 18446744073709551616 then 1 else 0", "18446744073709551616 does not fit BitVec 64"),
            ("U", "if x < 2 ^ 64 then 1 else 0", r"2 \^ 64 does not fit BitVec 64"),
            # Lean shifts on Nat first, unless the text gives the type of the left number.
            ("U8", "if x < 1 <<< 8 then 1 else 0", "1 <<< 8 does not fit BitVec 8 and would wrap around. " + advice),
            ("U8", "if x < (1 : U8) <<< 8 then 1 else 0", "1 <<< 8 does not fit BitVec 8"),
            ("U8", "if x < 1#8 <<< 8 then 1 else 0", "1 <<< 8 does not fit BitVec 8"),
            ("U8", "if x < 3 <<< 7 then 1 else 0", "3 <<< 7 does not fit BitVec 8"),
            ("U32", "if x < 0xFF00 <<< 17 then 1 else 0", "65280 <<< 17 does not fit BitVec 32"),
            ("U", "if x < 1 <<< 5000 then 1 else 0", "1 <<< 5000 does not fit BitVec 64"),
            ("U8", "if x < ((256 : Nat) : U8) then 1 else 0", "256 does not fit BitVec 8, it would mean 0. " + advice),
            ("U8", "if x < (300 : Nat) then 1 else 0", "300 does not fit BitVec 8, it would mean 44"),
            ("U8", "if x < ((2 ^ 8 : Nat) : U8) then 1 else 0", r"2 \^ 8 does not fit BitVec 8"),
            ("U8", "if x < ((256 : Int) : U8) then 1 else 0", "256 does not fit BitVec 8, it would mean 0"),
            ("U8", "if x < BitVec.shiftLeft 1 8 then 1 else 0", "1 shifted left by 8 does not fit BitVec 8"),
            ("U8", "if x < BitVec.twoPow 8 8 then 1 else 0", "1 shifted left by 8 does not fit BitVec 8"),
            ("U8", "if x < (UInt8.ofNat 256).toBitVec then 1 else 0", "256 does not fit UInt8, it would mean 0"),
            ("U8", "if x < -200 then 1 else 0", "this calculation gives -200. -200 does not fit BitVec 8, it would mean 56. "
             "Write a number from -128 to 255"),
            ("U8", "if x < 0 - 200 then 1 else 0", "this calculation gives -200. -200 does not fit BitVec 8"),
            ("U8", "if x < BitVec.ofInt 8 (-200) then 1 else 0", "a number here has the value -200. -200 does not fit BitVec 8"),
            ("U8", "if x < ((-129 : Int) : U8) then 1 else 0", "a number here has the value -129. -129 does not fit BitVec 8"),
            ("U8", "if x < BitVec.ofInt 8 (-(LIMIT : Int) + 100) then 1 else 0", "a number here has the value -156", 1),
            # The number stands in the call, the conversion in the function.
            ("U8", "if x < toU8 256 then 1 else 0", "256 does not fit BitVec 8, it would mean 0"),
            ("U8", "let n := 256; if x < toU8 n then 1 else 0", "a number here has the value 256. 256 does not fit"),
            ("U8", "if x < again (limit 3) then 1 else 0", "a number here has the value 385. 385 does not fit", 1),
            ("U8", "if x < capped 300 + toU8 257 then 1 else 0", "257 does not fit BitVec 8, it would mean 1"),
            ("U8", "if x < (256#16).setWidth 8 then 1 else 0", "a number here has the value 256. 256 does not fit BitVec 8"),
            ("U8", "if x < low 300 then 1 else 0", "a number here has the value 300. 300 does not fit BitVec 8, it would mean 44"),
            ("U8", "if x < 200 + 56 then 1 else 0", "this calculation gives 256. 256 does not fit BitVec 8, it would mean 0", 1),
            ("U8", "if x < 2 * 3 * 50#8 then 1 else 0", "this calculation gives 300. 300 does not fit BitVec 8", 1),
            ("U8", "if x < BitVec.ofNat 8 LIMIT then 1 else 0", "a number here has the value 256. 256 does not fit BitVec 8, it would mean 0", 1),
            ("U8", "if x < (LIMIT : U8) then 1 else 0", "a number here has the value 256. 256 does not fit BitVec 8", 1),
            ("U8", "if x < (limit 3 : U8) then 1 else 0", "a number here has the value 384. 384 does not fit BitVec 8, it would mean 128", 1),
            ("U8", "let n := 200; if x < BitVec.ofNat 8 (n + 100) then 1 else 0", "a number here has the value 300. 300 does not fit BitVec 8", 1),
            ("U8", "if x < BitVec.ofInt 8 (-(LIMIT : Int) - 1) then 1 else 0", "a number here has the value -257. -257 does not fit BitVec 8", 1),
            ("U8", "if x < ((-300 : Int) : U8) then 1 else 0", "a number here has the value -300. -300 does not fit BitVec 8, it would mean 212"),
            ("U8", "if x < BitVec.ofInt 8 256 then 1 else 0", "256 does not fit BitVec 8"),
            ("U8", "if x < BitVec.ofNat 8 (1 <<< 8) then 1 else 0", "1 <<< 8 does not fit BitVec 8"))
        allowed = (
            ("U8", "if x < toU8 255 then 1 else 0"), ("U8", "if x < capped 256 then 1 else 0"),
            ("U8", "(toU8 (x.toNat + 256)).setWidth 64"), ("U8", "if x < (-1 : U16).setWidth 8 then 1 else 0"),
            ("U8", "((x.setWidth 16).setWidth 8).setWidth 64"), ("U8", "if x < low 200 then 1 else 0"),
            ("U8", "if x < BitVec.twoPow 8 7 + (UInt8.ofNat 9).toBitVec then 1 else 0"),
            ("U8", "if x < 200 + 55 then 1 else 0"), ("U8", "if x = 0 - 1 then 1 else 0"),
            ("U8", "if x = -128 then 1 else 0"), ("U8", "if x = BitVec.ofInt 8 (-128) then 1 else 0"),
            ("U8", "if x < BitVec.ofNat 8 (LIMIT % 256) then 1 else 0"), ("U8", "if x < (LIMIT - 1 : Nat) then 1 else 0"),
            ("U16", "if x < (limit 3 : U16) then 1 else 0"), ("U8", "BitVec.ofNat 64 (x.toNat + LIMIT)"),
            ("U8", "BitVec.ofNat 8 (x.toNat + LIMIT) |>.setWidth 64"), ("U8", "if x < slow 4000000 then 1 else 0"),
            ("U8", "if x < 255 then 1 else 0"), ("U8", "if x ≤ 0xff#8 then 1 else 0"),
            ("U16", "if x < 65535 then 1 else 0"), ("U32", "if x < 4294967295 then 1 else 0"),
            ("U", "if x < 18446744073709551615 then 1 else 0"), ("U", "x &&& 18446744073709551600#64"),
            ("U", "x &&& -1 ^^^ ~~~0"), ("U", "2 ^ 63 + x"), ("U", "if x >>> 64 = 0 then 1 else 0"),
            ("U8", "if x.toNat < 256 then 1 else 0"), ("U8", "if x.toNat < 300 then 1 else 0"),
            ("U8", "if x.toNat < 2 ^ 64 then 1 else 0"), ("U8", "BitVec.ofNat 64 (x.toNat + 2 ^ 64)"),
            ("U8", "if let 255 := x then 256 else 0"), ("U8", "if x matches 0 | 255 then 256 else 0"),
            ("U8", "x.setWidth 64 + 256"), ("U8", "match x with | 255 => 256 | 0 => 1 | _ => 0"),
            ("U8", "match x.toNat, x with | n + 256, 0 => BitVec.ofNat 64 n | _, _ => 0"),
            ("U8", "match x with | 0 => if h : x.toNat < 9 then BitVec.ofNat 64 (⟨x.toNat, by exact "
             "(match x.toNat, h with | 256, h => h | _, h => h)⟩ : Fin 9).val else 0 | _ => 1"),
            ("U8", "match x.toNat, x with | 256, 0 => 1 | 300, 44 => 2 | n + 2, _ => 3 | _, _ => 0"),
            ("U8", "(match x with | 0 => 1 | _ => 0) + (match x.toNat with | 256 => 1 | _ => 0)"),
            ("U8", "(match x with | 0 => 1 | _ => 0) + (match x.setWidth 16 with | 256#16 => 1 | 512 => 2 | _ => 0)"),
            ("U8", "match (x, x.toNat) with | (0, 256) => 1 | (255, n + 256) => BitVec.ofNat 64 n | _ => 0"),
            ("U8", "if x < 1 <<< 7 then 1 else 0"), ("U8", "if x < 1#8 <<< 7 then 1 else 0"),
            ("U8", "if x < 0 <<< 9 then 1 else 0"), ("U8", "if x.toNat < 1 <<< 8 then 1 else 0"),
            ("U32", "if x < 0xFF00 <<< 8 then 1 else 0"), ("U32", "if x < 0xFFFF <<< 16 then 1 else 0"),
            ("U", "x ^^^ 1 <<< 63"), ("U", "x &&& -1 <<< 4"), ("U", "x * 0x9E3779B97F4A7C15"), ("U", "x <<< 65"),
            ("U8", "if x < ((255 : Nat) : U8) then 1 else 0"), ("U8", "if x = ((-1 : Int) : U8) then 1 else 0"),
            ("U8", "if x = BitVec.ofInt 8 (-1) then 1 else 0"), ("U8", "BitVec.ofInt 64 (Int.ofNat x.toNat - 256)"),
            # Numbers in a proof cannot change what the model says.
            ("U8", "if h : x.toNat < 9 then BitVec.ofNat 64 "
             "(⟨x.toNat, by have : (256 : U8) = 0 := (by decide); omega⟩ : Fin 9).val else 0"))
        text = HEAD + "abbrev U8 := BitVec 8\nabbrev U16 := BitVec 16\nabbrev U32 := BitVec 32\n"
        text += ("abbrev LIMIT : Nat := 256\ndef limit (n : Nat) : Nat := n * LIMIT / 2\n"
                 "def toU8 (n : Nat) : U8 := BitVec.ofNat 8 n\ndef again (n : Nat) : U8 := toU8 (n + 1)\n"
                 "def capped (n : Nat) : U8 := if n < 256 then toU8 n else 255\ndef low (x : U16) : U8 := x.setWidth 8\n"
                 "def slow : Nat → Nat\n  | 0 => 0\n  | n + 1 => slow n\n")
        lines = {}
        for i, (ty, term, *rest) in enumerate((*refused, *allowed)):
            # A named or computed number does not stand in the text. The declaration does.
            lines[i] = text.count("\n") + (1 if rest[1:] else 2)
            text += f"def f{i} (x : {ty}) : U :=\n  {term}\n"
        every = " + ".join(f"f{i} (x.setWidth _)" for i in range(len(refused), len(lines)))
        text += f"def every (x : U) : U := {every}\n"
        self.build(text + ONE + cert("plusOne"))
        for i, (_, term, why, *_) in enumerate(refused):
            with self.subTest(term), self.assertRaisesRegex(ValueError, f"line {lines[i]}: {why}"):
                self.shown(text + cert(f"f{i}"))
        answer = self.answer(text + cert("every"))
        self.assertEqual(answer["models"], ["every"])
        self.assertRegex(" ".join(answer["unsure"]), r"^line \d+: `f\d+` converts a number to BitVec 8, but computing it "
                         r"here is too costly. Check that it is below 256$")

    def test_a_doubtful_number_in_a_namespace(self):
        text = (HEAD + "namespace A\ndef f (x : BitVec 8) : U := (match x with | 0 => 1 | _ => 0) + match x.toNat with | 256 => 1 | _ => 0\n"
                "def g (x : U) : U := f (x.setWidth 8)\nend A\n")
        self.build(text + ONE + cert("plusOne"))
        self.assertEqual(self.shown(text + cert("A.g")), "A.g")
        # The compiled file and the text differ here. A second reading with an error never excuses a number.
        with self.assertRaisesRegex(ValueError, "second reading failed. Report this to the tool owner"):
            self.shown(text.replace("A\ndef f", "A\ndef e : U := nothing\ndef f") + cert("A.g"))

    def test_names_that_hide_the_library(self):
        text = (HEAD + "abbrev Money := U\nnamespace Bank\n"
                "def BitVec.ofNat (w _n : Nat) : BitVec w := (0 : BitVec w)\n"
                "def max (x y : U) : U := x + y\n"
                "def _root_.Money.toNat (_x : Money) : Nat := 0\n"
                "def limit (x : U) : U := x + 1\n"
                "def one (x : U) : U := BitVec.ofNat 64 (x.toNat + 1)\n"
                "def two (x : U) : U := max x 1\n"
                "def three (x : Money) : U := if x.toNat = 0 then 1 else 0\n"
                "def four (first second : U) : U := limit (first - second)\n"
                "end Bank\n")
        self.build(text + ONE + cert("plusOne"))
        for model, line, why in (
                ("one", 5, "Bank.BitVec.ofNat hides BitVec.ofNat of the library, and the model uses it"),
                ("two", 6, "Bank.max hides max of the library"),
                ("three", 7, "Money.toNat hides BitVec.toNat of the library")):
            with self.subTest(model), self.assertRaisesRegex(ValueError, f"line {line}: {why}"):
                self.shown(text + cert(f"Bank.{model}"))
        # The model itself may be called like a library definition.
        self.assertEqual(self.shown(text + cert("Bank.max")), "Bank.max")
        # `four` hides nothing. The three names above do not matter to it.
        answer = self.answer(text + cert("Bank.four"))
        self.assertEqual((answer["models"], answer["parameters"]), (["Bank.four"], [["first", "second"]]))

    def named(self, text, *models):
        """The answers for several models of one compiled file."""
        self.build(text + ONE + cert("plusOne"))
        return [self.answer(text + cert(m)) for m in models]

    def test_two_meanings(self):
        """N1: a name is refused if a definition of the author that Lean does not take is in sight, in a namespace around the place
        or in an opened one. It does not matter which one Lean takes, nor where the other one stands."""
        case = "match x with\n  | 0 => {0} 0\n  | y => {0} y\n".format
        text = HEAD + f"""def step (x : U) : U := x + 7
def Fast.step (x : U) : U := x + 1
def Fast.start (x : U) : U := {case("step")}
def Fast.plain (x : U) : U := x |> step
def Fast.fine (x : U) : U := {case("Fast.step")}
def hides (x : U) : U := (fun step => step + 1) x
def full (x : U) : U := {case("Fast.step")}
def outside (x : U) : U := {case("step")}
namespace Late
def early (x : U) : U := {case("step")}
def step (x : U) : U := x + 1
def use (x : U) : U := Late.step (Late.early x)
end Late
namespace A
def top (x : U) : U := x + 1
namespace B
def top (x : U) : U := x + 2
def inner (x : U) : U := {case("top")}
end B
def beside (x : U) : U := {case("top")}
end A
def A.C.outer (x : U) : U := {case("top")}
namespace Two
def rows : List U → U
  | [] => 0
  | r :: rest => r + rows rest
end Two
def rows (x : U) : U := x
namespace Low
def move (x : U) : U := x + 1
def run (x : U) : U := {case("move")}
end Low
namespace High
def move (x : U) : U := x + 2
def run (x : U) : U := {case("move")}
end High
def gear (x : U) : U := x + 7
def Wide.gear (x : U) : BitVec 8 := x.setWidth 8
section
open Wide
def opened (x : U) : U := {case("gear")}
def named (x : U) : U := (Wide.gear x).setWidth 64
end
def closed (x : U) : U := {case("gear")}
namespace Ring
def deep (x : U) : U := x + 1
def twice (x : U) : U := x + 1
def leaf (x : U) : U := x + 1
namespace Mid
namespace End
def leaf (x : U) : U := x + 2
def once (x : U) : U := {case("deep")}
def both (x : U) : U := {case("twice")}
end End
def above (x : U) : U := {case("leaf")}
def twice (x : U) : U := x + 2
end Mid
end Ring
namespace Long
def Fast.step (x : U) : U := x + 3
def taken (x : U) : U := {case("Fast.step")}
end Long
def LIMIT : U := 5
def Dot.first (x : U) : U := match x with
  | 0 => 0
  | y => y + BitVec.ofNat 64 LIMIT.toNat
def Dot.LIMIT : U := 6
def Small.max (_ _ : BitVec 8) : BitVec 8 := 1
section
open Small
def larger (x : U) : U := match x with
  | 0 => 0
  | y => max y 3
end
"""
        self.build(text + ONE + cert("plusOne"))
        lines = text.split("\n")
        at = lambda words: next(i for i, line in enumerate(lines, 1) if line.startswith(words))
        step, fast = f"`step` (line {at('def step')})", f"`Fast.step` (line {at('def Fast.step')})"
        within = lambda space, words: at("namespace " + space) + next(
            i for i, line in enumerate(lines[at("namespace " + space):], 1) if line.startswith(words))
        for model, name, line, a, b, taken in (
                ("Fast.start", "step", at("def Fast.start") + 1, step, fast, "Fast.step"),
                ("Fast.plain", "step", at("def Fast.plain"), step, fast, "Fast.step"),
                # Lean takes the outer one, because the other one stands below.
                ("Late.use", "step", within("Late", "def early") + 1, step, f"`Late.step` (line {within('Late', 'def step')})", "step"),
                ("Ring.Mid.End.both", "twice", within("End", "def both") + 1, f"`Ring.twice` (line {at('def twice')})",
                 f"`Ring.Mid.twice` (line {within('End', 'def twice')})", "Ring.twice"),
                ("A.B.inner", "top", at("def inner") + 1, f"`A.top` (line {at('def top')})",
                 f"`A.B.top` (line {within('B', 'def top')})", "A.B.top"),
                ("Two.rows", "rows", at("  | r :: rest"), f"`Two.rows` (line {at('def rows')})",
                 f"`rows` (line {at('def rows (x')})", "Two.rows"),
                # Lean chooses by the type.
                ("opened", "gear", at("def opened") + 1, f"`gear` (line {at('def gear')})", f"`Wide.gear` (line {at('def Wide.gear')})", "gear"),
                ("Long.taken", "Fast.step", at("def taken") + 1, fast, f"`Long.Fast.step` (line {within('Long', 'def Fast.step')})",
                 "Long.Fast.step"),
                ("Dot.first", "LIMIT", at("def Dot.first") + 2, f"`LIMIT` (line {at('def LIMIT')})",
                 f"`Dot.LIMIT` (line {at('def Dot.LIMIT')})", "LIMIT")):
            with self.subTest(model):
                with self.assertRaises(ValueError) as caught:
                    self.answer(text + cert(model))
                self.assertEqual(str(caught.exception).split("\n")[0],
                                 f"`{name}` in line {line} of the author file can mean two things: {a} or {b}. Lean takes `{taken}` here, "
                                 "and a reader can take the other. Give one of the two another name and run the tool again.")
        with self.subTest("a name of the library"), self.assertRaisesRegex(ValueError, "Small.max hides max of the library"):
            self.answer(text + cert("larger"))
        for model in ("Fast.fine", "hides", "full", "outside", "A.beside", "A.C.outer", "Low.run", "High.run", "named", "closed",
                      "Ring.Mid.End.once", "Ring.Mid.above"):
            with self.subTest(model):
                self.assertEqual(self.answer(text + cert(model))["models"], [model])
        # The certify line stands outside every namespace, so only `open` counts.
        self.assertEqual(self.answer(text + cert("gear"))["models"], ["gear"])
        with self.subTest("certify line"), self.assertRaisesRegex(
                ValueError, "^`gear` in line [0-9]+ of the author file can mean two things: .* Lean takes `gear` here"):
            self.answer(text + "open Wide\n" + cert("gear"))
        with self.subTest("open in"), self.assertRaisesRegex(ValueError, r"'\.\.\. in' before a command is not allowed"):
            self.answer(text + "open Wide in\ndef other (x : U) : U := gear x\n" + cert("gear"))

    def test_two_names_of_a_type(self):
        """N1 behind a dot: `Count` is a second name of `U`, and both have a `next`. Then the type decides, which nobody sees."""
        text = HEAD + """abbrev Count := U
def U.next (x : U) : U := x + 1
def Count.next (x : Count) : U := x + 7
def Count.only (x : Count) : U := x + 7
def count (x : U) : Count := x
def viaCount (x : U) : U := match x with | 0 => 0 | y => (count y).next
def viaU (x : U) : U := match x with | 0 => 0 | y => y.next
def ascribed (x : U) : U := match x with | 0 => 0 | y => (y : Count).next
def piped (x : U) : U := match x with | 0 => 0 | y => count y |>.next
def fullName (x : U) : U := match x with | 0 => 0 | y => Count.next y
def single (x : U) : U := match x with | 0 => 0 | y => (count y).only
def Small := BitVec 8
abbrev Byte := Small
def Octet := Byte
def Small.wide (x : Small) : U := BitVec.setWidth 64 (x : BitVec 8)
def Octet.wide (x : Octet) : U := Small.wide x + 1
def octet (x : U) : Octet := BitVec.setWidth 8 x
def chain (x : U) : U := match x with | 0 => 0 | y => (octet y).wide
def U.reverse (x : U) : U := x + 1
def library (x : U) : U := match x with | 0 => 0 | y => (y.setWidth 64).reverse
abbrev Few (_ : Nat) := List U
def Few.first (_ : Few 3) : U := 1
abbrev Three := Few 3
def Three.first (_ : Three) : U := 2
def three (x : U) : Three := [x]
def family (x : U) : U := match x with | 0 => 0 | y => (three y).first
abbrev Short := BitVec 16
def Short.only (x : Short) : U := x.setWidth 64
def widths (x : U) : U := match x with | 0 => 0 | y => (count y).only + Short.only (y.setWidth 16)
"""
        self.build(text + ONE + cert("plusOne"))
        lines = text.split("\n")
        place = lambda name: next(i for i, line in enumerate(lines, 1) if line.startswith(f"def {name} "))
        mine = lambda name: f"`{name}` (line {place(name)})"
        both = mine("U.next") + " or " + mine("Count.next")
        for model, name, two, taken in (
                ("viaCount", "next", both, "Count.next"), ("viaU", "next", both, "U.next"), ("ascribed", "next", both, "U.next"),
                ("piped", "next", both, "Count.next"),
                ("family", "first", mine("Few.first") + " or " + mine("Three.first"), "Three.first"),
                ("chain", "wide", mine("Small.wide") + " or " + mine("Octet.wide"), "Octet.wide")):
            with self.subTest(model):
                with self.assertRaises(ValueError) as caught:
                    self.answer(text + cert(model))
                self.assertEqual(str(caught.exception).split("\n")[0],
                                 f"`{name}` in line {place(model)} of the author file can mean two things: {two}. Lean takes `{taken}` "
                                 "here, and a reader can take the other. Give one of the two another name and run the tool again.")
        with self.subTest("library"), self.assertRaisesRegex(ValueError, "U.reverse hides BitVec.reverse of the library"):
            self.answer(text + cert("library"))
        for model in ("fullName", "single", "widths"):
            with self.subTest(model):
                self.assertEqual(self.answer(text + cert(model))["models"], [model])

    def test_a_new_meaning(self):
        """A `let` or a `fun` gives the name of an argument a new meaning, which uses another argument."""
        text = HEAD + """def lambda (a b : U) : U := (fun (b a : U) => a - b) a b
def pair (a b : U) : U := let (a, b) := (b, a); a - b
def one (a b : U) : U :=
  let c := a + 1
  let a := b + c
  a - b
def left (a b : U) : U := (fun b a => a - b) a <| b
def right (a b : U) : U := b |> (fun b a => a - b) a
def dollar (a b : U) : U := (fun (b : U) (a : U) => a - b) a $ b
def equations : U → U → U
  | 0, _ => 0
  | a, b => let a := b; a - b
def inner (a b : U) : U := match a with | 0 => 0 | _ => let b := a; b + 1
def named : U → U → U := fun a b => let a := b; a + 1
def usual (a b : U) : U :=
  let a := a + 1
  let c := a + b
  (fun a => a + b + c) a
def plain (a b : U) : U := let a := a + 1; a - b
def fresh (a b : U) : U := let x := b; a - x
def mapped (a : U) (xs : List U) : List U := xs.map fun x => x + a
def parts (a b : U) : U := let (a, b) := (a + 1, b + 2); a - b
def later (a : U) (xs : List U) : U := xs.foldl (fun b a => b + a) a
def turned (a b : U) : U := let c := a; let a := b; let b := c; a - b
def early (a b : U) : U := let a := a + 1; let b := a; a - b
def cross (a b : U) : U := match b, a with | a, b => a - b
def cased (a b : U) : U := (fun | b, a => a - b) a b
def more (a b : U) : U := (fun | 0, _ => 0 | b, a => a - b) a b
def alone (a : U) (xs : List U) : List U := xs.map fun | 0 => a | a => a + 1
def same (a b : U) : U := (fun | 0, _ => 0 | a, b => a - b) a b
def orZero (a : U) (x : Option U) : U := (fun | some x => x + a | none => 0) x
def fold (a : U) (xs : List U) : U := xs.foldl (fun | r, x => r + x) a
"""
        self.build(text + ONE + cert("plusOne"))
        at = lambda name: next(i for i, line in enumerate(text.split("\n"), 1) if line.startswith(f"def {name} "))
        for model, line, names in (("lambda", 3, "ba"), ("pair", 4, "ab"), ("one", 7, "a"), ("left", 9, "ba"), ("right", 10, "ba"),
                                   ("dollar", 11, "ba"), ("equations", 14, "a"), ("inner", 15, "b"), ("named", 16, "a"),
                                   ("turned", at("turned"), "ab"), ("early", at("early"), "b")):
            with self.subTest(model):
                self.assertEqual(self.answer(text + cert(model))["rebound"], [{"in": model, "line": line, "names": list(names)}])
        for model in ("usual", "plain", "fresh", "mapped", "parts", "later", "same", "orZero", "fold"):
            with self.subTest(model):
                self.assertEqual(self.answer(text + cert(model))["rebound"], [])
        for model, name in (("cross", "a"), ("cased", "b"), ("more", "b"), ("alone", "a")):
            with self.subTest(model), self.assertRaisesRegex(ValueError, f"in this pattern, `{name}` is a new variable that fits every value"):
                self.answer(text + cert(model))

    def test_arguments_without_a_name(self):
        """N2: Lean calls such an argument `x`, which the author never wrote. An `x` of the author stays."""
        text = HEAD + """abbrev Op := U → U → U
def cases : U → U → U
  | 0, _ => 1
  | a, b => a - b
def holes (_ : U) (_ : U) : U := 1
def funs : U → U → U := fun _ _ => 1
def beyond (b a : U) : U := a - b
def turned : U → U → U := flip beyond
def short : Op := beyond
def half (a : U) : U → U := beyond a
def mixed (_ : U) (x : U) : U := x
def under (_b _a : U) : U := 1
def typed : (b : U) → (a : U) → U := fun b a => a - b
def sum : List U → U → U
  | [], k => k
  | x :: rest, k => sum rest (k + x)
"""
        wanted = dict(cases=["_", "_"], holes=["_", "_"], funs=["_", "_"], turned=["_", "_"], short=["_", "_"], half=["a", "_"],
                      mixed=["_", "x"], under=["_b", "_a"], typed=["b", "a"], sum=["_", "_"])
        for model, answer in zip(wanted, self.named(text, *wanted)):
            with self.subTest(model):
                self.assertEqual(answer["parameters"], [wanted[model]])
                self.assertEqual(answer["shown"][0]["unused"], dict(holes=["#1", "#2"], funs=["#1", "#2"], mixed=["#1"],
                                                                    under=["_b", "_a"]).get(model, []))

    def test_calls_with_exchanged_names(self):
        """N3: every call with its place, also in a match, in a recursion and in a `where` helper."""
        from .matrix import exchanged
        text = HEAD + """def beyond (b a : U) : U := a - b
def over (a b : U) : U := beyond a b
def right (a b : U) : U := beyond b a
def inside (a b : U) : U := match a with
  | 0 => 0
  | _ => 1 + (beyond a
      b)
def turn (a b : U) : Nat → U
  | 0 => a
  | n + 1 => turn b a n
def gcd (a b : U) : Nat → U
  | 0 => a
  | n + 1 => gcd b (a % b) n
def helped (a b : U) : U := go a b
where go (b a : U) : U := a - b
def under (_a _b : U) : U := beyond _a _b
def letters (a b : U) : U := let c := a; beyond c b
def three (x y z : U) : U := x - y - z
def round (x y z : U) : U := three y z x
def piped (a b : U) : U := b |> beyond a
def left (a b : U) : U := beyond a <| b
def dollar (a b : U) : U := beyond a $ b
def nested (a b : U) : U := id <| (b |> beyond a) + 0
def twice (a b : U) : U := (b |> beyond a) + (beyond a <| b)
def inParens (a b : U) : U := (beyond a) <| (b)
"""
        wanted = dict(over=[(4, "beyond a b")], right=[], inside=[(8, "beyond a b")], turn=[(12, "turn b a n")], gcd=[],
                      helped=[(16, "go a b")], under=[(18, "beyond _a _b")], letters=[], round=[(21, "three y z x")],
                      # Once, with the words of the author.
                      piped=[(22, "b |> beyond a")], left=[(23, "beyond a <| b")], dollar=[(24, "beyond a $ b")],
                      nested=[(25, "b |> beyond a")], twice=[(26, "b |> beyond a"), (26, "beyond a <| b")],
                      inParens=[(27, "(beyond a) <| (b)")])
        for model, answer in zip(wanted, self.named(text, *wanted)):
            with self.subTest(model):
                self.assertEqual([(c["line"], c["text"]) for c in answer["calls"] if exchanged(c)], wanted[model])

    def test_numbers_in_two_lines(self):
        text = (HEAD + "def small (x : BitVec 8) (n : Nat) : U := if n = 256 then 1 else\n"
                "  if x < 256 then 1 else 0\n"
                "def plusOne (x : U) : U := x + 1 + 0 * small (x.setWidth 8) 3\n"
                + cert("plusOne").replace("plusOne\n", "plusOne by\n    simp [Demo.bump.scalarValue, plusOne]\n"))
        with self.assertRaisesRegex(ValueError, r"line 3: 256 does not fit .*also in line 4\)"):
            self.meaning(text)

    def test_signed_comparisons_out_of_range(self):
        text = HEAD + """def small (x : BitVec 8) (y : BitVec 32) : Bool :=
  x.slt 128 ||
  (255#8).sle x ||
  decide (x.toInt < 128) ||
  decide (-200 ≤ x.toInt) ||
  x.slt 127 || y.slt 128 || decide (y.toInt > -100) || decide (x.toInt < y.toInt) || x.slt (-1) || x.ult 200
def plusOne (x : U) : U := if small (x.setWidth 8) (x.setWidth 32) then x + 1 else x + 1
""" + cert("plusOne").replace("plusOne\n", "plusOne by\n    simp [Demo.bump.scalarValue, plusOne]\n")
        self.build(text)
        found = self.answer(text)["unsure"]
        self.assertEqual([w.split(". ")[0] for w in found], [
            "line 4 or 6 or 8: 128 counts as -128 in this signed comparison on BitVec 8",
            "line 5: 255 counts as -1 in this signed comparison on BitVec 8",
            "line 4 or 6 or 8: toInt on BitVec 8 lies between -128 and 127, so the comparison with 128 always gives the same answer",
            "line 7 or 8: toInt on BitVec 8 lies between -128 and 127, so the comparison with -200 always gives the same answer"])

    def test_signed_comparisons_with_a_calculated_number(self):
        """Row 74 (D4131): the number is a calculation, a name or the argument of a function."""
        always = "toInt on BitVec 32 lies between -2147483648 and 2147483647, so the comparison with {} always gives the same answer"
        counts = "{} counts as {} in this signed comparison on BitVec 32"
        ends = "BitVec 32 as a signed number lies between -2147483648 and 2147483647, so the comparison with {} always gives the same answer"
        big, small = 2 ** 31, -2 ** 31
        said = [("x.toInt < 2 ^ 31", always.format(big)), ("x.toInt ≥ 65536 * 32768", always.format(big)),
                ("x.toInt < ((1 <<< 31 : Nat) : Int)", always.format(big)), ("x.toInt < LIMIT", always.format(big)),
                ("-(2 ^ 31) - 1 < x.toInt", always.format(small - 1)), ("let m : Int := 2 ^ 31; x.toInt < m", always.format(big)),
                ("let v := x.toInt; v < 2147483648", always.format(big)), ("below x.toInt (2 ^ 31)", always.format(big)),
                ("x.toInt < 2 ^ 40", always.format(2 ** 40)), ("x.slt (2 ^ 31)", counts.format(big, small)),
                ("x.slt (1 <<< 31)", counts.format(big, small)), ("x.sle TOP", counts.format(big, small)),
                ("x.toInt ≤ 2147483647", always.format(big - 1)), ("x.toInt > 2 ^ 31 - 1", always.format(big - 1)),
                ("2147483647 ≥ x.toInt", always.format(big - 1)), ("2147483647 < x.toInt", always.format(big - 1)),
                ("x.toInt < -2147483648", always.format(small)), ("x.toInt ≥ -(2 ^ 31)", always.format(small)),
                ("-2147483648 > x.toInt", always.format(small)), ("-2147483648 ≤ x.toInt", always.format(small)),
                ("x.slt (65536 * 65535)", counts.format(65536 * 65535, -65536)),
                ("x.sle 2147483647", ends.format(big - 1)), ("x.sle (2 ^ 31 - 1)", ends.format(big - 1)),
                ("(2147483647#32).slt x", ends.format(big - 1)), ("x.slt (-(2 ^ 31))", ends.format(small)),
                ("BitVec.sle (-2147483648) x", ends.format(small))]
        silent = ["x.toInt < 2 ^ 31 - 1", "x.toInt < 2 ^ 30", "x.toInt ≥ 2147483647", "2147483647 > x.toInt",
                  "2147483647 ≤ x.toInt", "x.toInt ≤ 2147483646", "x.toInt > 2147483646", "x.toInt ≤ 127", "x.toInt > 127",
                  "x.toInt ≤ -2147483648", "x.toInt > -2147483648", "-2147483648 < x.toInt", "-2147483648 ≥ x.toInt",
                  "x.toInt < -2147483647", "x.toInt ≥ -2147483647", "x.toInt ≥ -128", "x.toInt < -128", "x.toInt + 1 < 2 ^ 31", "x.toNat < 2 ^ 31",
                  "x.slt 2147483647", "(2147483647#32).sle x", "x.sle (-(2 ^ 31))", "BitVec.slt (-2147483648) x",
                  "x.sle 2147483646", "(2147483646#32).slt x", "x.slt (-1)", "x.slt (1 <<< 30)", "x.slt LESS", "x.slt (0 - 5)", "x.ult (2 ^ 31)",
                  "x.toInt < y.toInt", "below x.toInt 7", "(x.signExtend 64).toInt < 2 ^ 31"]
        text = (HEAD + "abbrev U32 := BitVec 32\ndef LIMIT : Int := 2 ^ 31\ndef TOP : U32 := 1 <<< 31\ndef LESS : U32 := -5\n"
                "def below (a b : Int) : Bool := a < b\n")
        terms = [t for t, _ in said] + silent
        first = text.count("\n") + 1
        text += "".join(f"def f{i} (x y : U32) : Bool := {t}\n" for i, t in enumerate(terms))
        text += "def get {α : Type} (_ : α) : U := 0\ndef every (x : U) : U := x" + "".join(
            f" + get f{i}" for i in range(len(terms))) + "\n"
        self.build(text + ONE + cert("plusOne"))
        found = {}
        for warning in self.answer(text + cert("every"))["unsure"]:
            line, why = warning.removeprefix("line ").split(": ", 1)
            found.setdefault(terms[int(line) - first], []).append(why.split(". ")[0])
        self.assertEqual(found, {term: [why] for term, why in said})

    def test_a_long_chain_below_a_signed_comparison(self):
        """The search for the number ends, also if each name uses the one before twice (R1 7612)."""
        HUGE = ("(let b := A ^ 4096; b ^ 4096)", "(if 1 < 2 then B ^ 4096 else 0)", "(max (B ^ 4096) 1)", "(Nat.succ (B ^ 4096))",
                "(((B : Int) ^ 4096).toNat)", "(-(B : Int) ^ 4096).natAbs")
        # The same forms with a small number.
        small = {"(let b := 2 ^ 16; b * 32768)": 2 ** 31, "(if 1 < 2 then 2 ^ 31 else 0)": 2 ** 31, "(max (2 ^ 31) 1)": 2 ** 31,
                 "(Nat.succ (2 ^ 31))": 2 ** 31 + 1, "(((2 : Int) ^ 31).toNat)": 2 ** 31, "(-(2 : Int) ^ 32).natAbs": 2 ** 32,
                 "(if 2 < 1 then B ^ 4096 else 2 ^ 31)": 2 ** 31, "((3 - 5 + 2 ^ 31 : Nat) : Int)": 2 ** 31}
        names = lambda first, step: f"let t0 : U32 := {first}\n  " + "".join(
            f"let t{i + 1} := {step.format(f't{i}')}\n  " for i in range(60))
        text = (HEAD + "abbrev U32 := BitVec 32\ndef HUGE : U32 := 2 ^ 4096\ndef MORE : U32 := HUGE ^ 4096\n"
                f"def f (x y : U32) : Bool :=\n  {names('x', '{0} + {0}')}y.slt t60\n"
                f"def g (x y : U32) : Bool :=\n  {names('1', '{0} + {0}')}y.slt t60\n"
                "def h (y : U32) : Bool := y.slt (MORE ^ 4096)\n"
                "def get (_ : Bool) : U := 0\n"
                "def A : Nat := 2 ^ 4096\ndef B : Nat := A ^ 4096\ndef pow (n : Nat) : Nat := n ^ 4096\n"
                "def i (y : U32) : Bool := y.toInt < B ^ 4096\n"
                "def l (y : U32) : Bool := y == BitVec.ofNat 32 (A ^ 20)\n"
                "def W : BitVec 16 := BitVec.ofNat 16 (B ^ 4096)\n"
                "def o (y : U32) : Bool := y.setWidth 8 == (BitVec.ofNat 16 (B ^ 4096)).setWidth 8\n"
                "def p (y : U32) : Bool := y.setWidth 8 == W.setWidth 8\n"
                "def q (y : U32) : Bool := y.setWidth 8 == (BitVec.ofNat 16 (B ^ 4096) + 1).setWidth 8\n"
                "def r (y : U32) : Bool := y.setWidth 8 == (BitVec.ofNat 16 300 + 1).setWidth 8\n"
                "def j (y : U32) : Bool := y == BitVec.ofNat 32 (B ^ 4096)\n"
                "def k (y : U32) : Bool := y.toInt < pow (pow (pow 2))\n"
                + "".join(f"def m{k} (y : U32) : Bool := y.toInt < {big}\ndef mm{k} (x : U) : U := x + get (m{k} (x.setWidth 32))\n"
                          for k, big in enumerate(HUGE)) +
                "def every (x : U) : U := x + get (f (x.setWidth 32) 1) + get (g (x.setWidth 32) 1)\n"
                + "".join(f"def {n}{n} (x : U) : U := x + get ({n} (x.setWidth 32))\n" for n in "hijklopqr"))
        text += "".join(f"def n{k} (y : U32) : Bool := y.toInt < {n}\n" for k, n in enumerate(small))
        text += f"def low (x : U) : U := x + {' + '.join(f'get (n{k} (x.setWidth 32))' for k in range(len(small)))}\n"
        self.build(text + ONE + cert("plusOne"))
        said = [re.search(r"the comparison with (\d+) always", w)[1] for w in self.answer(text + cert("low"))["unsure"]]
        self.assertEqual(sorted(said), sorted(str(n) for n in small.values()))
        self.assertEqual(self.answer(text + cert("every"))["unsure"], [])
        # A number above the limits is refused (D4141).
        for model in ("ii", "kk", *(f"mm{k}" for k in range(len(HUGE)))):
            with self.subTest(model), self.assertRaisesRegex(ValueError, f"`{model[1:]}` compares toInt on BitVec 32 with a "
                                                             "number, but computing it here is too costly. The tool refuses this. Write"):
                self.shown(text + cert(model))
        with self.assertRaisesRegex(ValueError, "`j` converts a number to BitVec 32, but computing it here is too costly. The "
                                    "tool refuses this. Write the number in a shorter way, for example as its value"):
            self.shown(text + cert("jj"))
        with self.assertRaisesRegex(ValueError, "2 \\^ 4096 does not fit BitVec 32"):
            self.shown(text + cert("hh"))
        # The number stands below a word that is cut.
        for model in ("oo", "pp", "qq"):
            with self.subTest(model), self.assertRaisesRegex(ValueError, "computing it here is too costly. The tool refuses this"):
                self.shown(text + cert(model))
        with self.assertRaisesRegex(ValueError, "a number here has the value 301. 301 does not fit BitVec 8"):
            self.shown(text + cert("rr"))
        # Lean can compute this one, so it is refused as before.
        with self.assertRaisesRegex(ValueError, f"a number here has the value {2 ** 81920 // 10 ** 24600}"):
            self.shown(text + cert("ll"))

    def test_what_the_message_shows(self):
        one = "/-- Adds one. -/\ndef plusOne (x : U) : U :=\n  helper x + 1 <<< 0  -- shift first"
        text = ("abbrev U := BitVec 64\ndef helper (x : U) : U := x\ndef other (x : U) : U := x + 7\n"
                "theorem helper_eq (x : U) : helper x = x := rfl\n" + one + "\n" + HEAD.split("\n", 1)[1]
                + cert("plusOne").replace("plusOne\n", "plusOne by\n    simp [Demo.bump.scalarValue, plusOne, helper]\n"))
        self.build(text)
        part, = self.answer(text)["shown"]
        self.assertEqual((part["layout"], part["certify"]), ("", cert("plusOne").strip()))
        self.assertEqual([d["name"] for d in part["definitions"]], ["U", "helper", "plusOne"])
        self.assertEqual(part["definitions"][2]["text"], one.removesuffix("  -- shift first"))
        self.assertEqual([d["printed"] for d in part["definitions"]],
                         [None, "fun (x : U) => x", "fun (x : U) => ((helper x) + (↑(1 <<< 0) : U))"])
        self.assertEqual(part["unused"], [])
        self.assertEqual([d["helpers"] for d in part["definitions"]], [[], [], []])
        # Row 67: a `where` helper is named, so that the message can say that its print is not shown. A match is not.
        helped = HEAD + "def f (x : U) : U := step (match x with | 0 => x | y => y)\nwhere step (x : U) : U := x + 1\n" + cert("f")
        self.build(helped)
        part, = self.answer(helped)["shown"]
        self.assertEqual([(d["name"], d["helpers"]) for d in part["definitions"]], [("U", []), ("f", ["f.step"])])
        # Matches have compiled names. Their text is shown without a print. Unused parameters are named.
        self.compile("Gen.Paths", PATHS.replace("x + 1#64", "1#64").format(ns=self.NS))
        self.compile("Gen.Image", IMAGE.format(ns=self.NS))
        text = HEAD + """def len : List U → Nat
  | [] => 0
  | _ :: xs => len xs + 1
def fixed (x : U) : U := BitVec.ofNat 64 (len [3])
""" + cert("fixed").replace("fixed\n", "fixed by\n    intros; rfl\n")
        self.compile("Author", rendered(text, self.NS))
        part, = self.answer(text)["shown"]
        self.assertEqual([(d["name"], d["printed"] is None) for d in part["definitions"]],
                         [("U", True), ("len", True), ("fixed", False)])
        self.assertEqual([d["type"] for d in part["definitions"]], [True, False, False])
        self.assertEqual((part["unused"], part["letters"]), (["x"], []))

    def test_a_letter_in_a_character(self):
        text = HEAD + "def char (x : U) : U := x + BitVec.ofNat 64 'а'.toNat\n"
        self.build(text + ONE + cert("plusOne"))
        part, = self.answer(text + cert("char"))["shown"]
        self.assertEqual(part["letters"], ["`'а'` has the letter а (U+0430)"])

    def test_what_the_compiled_definitions_mean(self):
        text = HEAD + """abbrev U32 := BitVec 32
def inside (xs : List U32) (k : U32) : Nat := (xs.filter fun x =>
  x < k).length
def exact (x y : U32) : Bool := (x.signExtend 64 - y.signExtend 64).toInt < 0
def sign : List U32 → U32 → U32
  | [], b => b
  | x :: xs, b => if (x - b).toInt > 0 then sign xs x else sign xs b
def longer (xs : List U32) : U := (xs.map fun x => if x.toInt < 0 then x.setWidth 64 else 0).sum
def rounds (a : U32) : Int := (a.toInt - 32) * 5 / 9
def zero (a b : U32) : Int := a.toInt.tdiv b.toInt
def mean (xs : List U32) : Int := (xs.map fun x => x.toInt).sum / 4
def count (xs : List U32) : Nat := (xs.filter fun x => x.toInt < 0).length / 2
def part (a b : U) : U := (a * b % 65521 + (a >>> 16)) &&& 7
def half (xs : List U32) : Nat := xs.length / 2
def arrow (a b : U32) : Bool := decide (a < b → a ≠ b)
def every (xs : List U32) (k : U32) : Bool := xs.all fun x => decide (x < k → x ≠ 0)
def third (a b : U32) : Bool := decide (a / b = 3 → a ≠ b)
def get {α : Type} (_ : α) : U := 0
"""
        uses = {name: f"def use_{name} (x : U) : U := x + get {name}\n" for name in
                ("inside", "exact", "sign", "longer", "rounds", "zero", "half", "mean", "count", "part", "arrow", "every", "third")}
        text += "".join(uses.values())
        self.build(text + ONE + cert("plusOne"))
        def facts(name):
            return self.answer(text + cert("use_" + name))["meaning"][0]
        self.assertEqual(facts("inside")["words"], ["<"])
        self.assertEqual([facts(name)["words"] for name in ("arrow", "every", "third")], [["<"], ["<"], ["/"]])
        self.assertTrue(facts("third")["divides"])
        self.assertEqual([(t["model"], t["exact"]) for t in facts("exact")["tests"]], [("exact", True)])
        self.assertEqual([(t["model"], t["less"], t["a"], t["b"], t["width"], t["exact"]) for t in facts("sign")["tests"]],
                         [("sign", True, "b", "x", 32, False)])
        self.assertEqual(facts("longer")["longer"], [dict(model="longer", text="x", bits=64, known=32)])
        self.assertEqual([(f["divides"], f["rounds"]) for f in map(
            facts, ("rounds", "zero", "half", "mean", "count", "part"))],
                         [(False, True), (True, False), (False, False), (False, True), (False, False), (False, False)])

    def test_what_a_reader_cannot_see(self):
        many = " + ".join(["x"] * 90)
        text = HEAD + f"""namespace A
def k (y : U) : U := y
end A
namespace B
def k (y : U) : U := y + 1
end B
def sum (ο x₁ : U) : U := ο + x₁
def both (x : U) : U := A.k x + B.k x + sum x 1
def many (x : U) : U := {many}
theorem five : ∃ n : U, n = 5 := ⟨5, rfl⟩
def size (n : Nat) (h : 0 < n) : U := BitVec.ofNat 64 n
theorem more : 0 < 3 := by decide
def used (x : U) : U := x + size 3 more
namespace C
def pair : (5 = 5) ∧ True := ⟨rfl, trivial⟩
end C
def boxed : PLift (6 = 6) := ⟨rfl⟩
def alias := boxed
def get {{n : Nat}} (_ : n = n) : Nat := n
open C
def first (x : U) : U := x + BitVec.ofNat 64 (get pair.1)
def second (x : U) : U := x + BitVec.ofNat 64 (get (alias).down)
def third (x : U) : U := x + BitVec.ofNat 64 (get (by exact C.pair.left))
def fourth (x : U) : U := x + BitVec.cast (C.pair.right |> fun _ => rfl) x
-- Lean shares proofs of one statement, so the compiled models below hold no name of a theorem.
def decoy : Nat := get (by rfl : 7 = 7)
theorem seven : (7 = 7) ∧ True := ⟨rfl, trivial⟩
def named (x : U) : U := x + BitVec.ofNat 64 (get seven.1)
def exact (x : U) : U := x + BitVec.ofNat 64 (get (by exact seven.1))
def have_ (x : U) : U := x + BitVec.ofNat 64 (get (by have := seven.1; assumption))
def solved (x : U) : U := x + BitVec.ofNat 64 (get (by solve_by_elim [seven.1]))
def eight : 8 = 8 := rfl
def search (x : U) : U := x + BitVec.ofNat 64 (get (by exact? : 8 = 8))
-- Lean shares matches too. The model `good` has nothing to do with `wrong`.
def wrong (x : BitVec 8) : U := match x with | 256 => 1 | _ => 0
def good (x : U) : U := match x.setWidth 8 with | 0 => 1 | _ => 0
abbrev U32 := BitVec 32
def cash (x : BitVec 32) : BitVec 32 := x
"""
        self.build(text + ONE + cert("plusOne"))
        part, = self.answer(text + cert("both"))["shown"]
        self.assertEqual([(d["name"], d["written"]) for d in part["definitions"]],
                         [("U", "U"), ("A.k", "k"), ("B.k", "k"), ("sum", "sum"), ("both", "both")])
        self.assertEqual(part["letters"], ["`ο` has the letter ο (U+03BF)"])
        part, = self.answer(text + cert("many"))["shown"]
        printed = part["definitions"][-1]["printed"]
        self.assertEqual((printed.count("+"), "⋯" in printed), (89, False))
        # Lean keeps the proof and drops the name. The number stands only in the statement.
        for model, names in (("first", ["C.pair", "get"]), ("second", ["boxed", "alias", "get"]),
                             ("fourth", ["C.pair"])):
            part, = self.answer(text + cert(model))["shown"]
            self.assertEqual([d["name"] for d in part["definitions"]], ["U", *names, model])
        # Here the proof decides which number `get` returns, and a tactic chooses the proof.
        with self.assertRaisesRegex(ValueError, "here Lean chooses a value with a tactic"):
            self.shown(text + cert("third"))
        for model in ("named", "exact", "have_", "solved"):
            with self.subTest(model), self.assertRaisesRegex(ValueError, "contains the name seven, and seven is a theorem of this file"):
                self.shown(text + cert(model))
        # A tactic found `eight`. The statement stands in the text of the model.
        self.assertEqual([d["name"] for d in self.answer(text + cert("search"))["shown"][0]["definitions"]],
                         ["U", "get", "eight", "search"])
        self.assertEqual(self.shown(text + cert("good")), "good")
        # A proof in pass 2 may name a theorem. It says nothing about what the model is.
        self.assertEqual(self.shown(text + cert("good").replace("good\n", "good by\n    exact absurd seven.1 (by simp [more])\n")), "good")
        part, = self.answer(text + cert("cash").replace("x : U @ x0) returns x0", "x : U32 @ x0) returns U32 @ x0"))["shown"]
        self.assertEqual([d["name"] for d in part["definitions"]], ["U32", "cash"])
        with self.assertRaisesRegex(ValueError, "the text of the model or of the certify line contains the name more, and more is a "
                                    "theorem of this file. The pass message shows only definitions, so a reader could not see "
                                    "what the model takes from it. Use definitions only. If you mean something else with this "
                                    "name, rename the theorem"):
            self.shown(text + cert("used"))
        # The symbol and the arguments are new names. A definition or a theorem called the same is not meant.
        line = cert("good").replace("Demo.bump", "Demo.more").replace("x : U @", "seven : U @")
        self.assertIn("certify Demo.more (seven : U @ x0)", line)
        plain, part = (self.answer(text + x)["shown"][0]["definitions"] for x in (cert("good"), line))
        self.assertEqual(part, plain)
        array = ("certify Demo.more (d : rwArray U @ x0 length x2) (seven : U @ x1) returns void frame 0 keeps abi\n"
                 "  models good\n")
        self.assertEqual(self.shown(text + array), "good")
        # In every other place of the line a name still counts, also when an argument has it.
        part, = self.answer(text + cert("cash").replace("x : U @ x0) returns x0", "U32 : U32 @ x0) returns x0"))["shown"]
        self.assertEqual([d["name"] for d in part["definitions"]], ["U32", "cash"])

    def test_sections(self):
        one = "section\nopen Nat\ndef plusOne (x : U) := x + 1\nend\n"
        for text in (one, "section A\nsection\nend\n" + ONE + "end A\n"):
            self.assertEqual(self.read(HEAD + text + cert("plusOne")), "plusOne")
        for text in ("section A\nend\n", "section\nend A\n", "section A\nend B\n"):
            with self.subTest(text), self.assertRaisesRegex(ValueError, "end does not match the innermost scope"):
                self.read(HEAD + ONE + text + cert("plusOne"))

    def test_names_below_a_certified_function(self):
        begins = "contains the name of the certified function Demo.bump. The tool puts its own names there"
        for name in ("Demo.bump.extra", "Demo.bump.Spec", "Demo.bump.certified", "Demo.bump"):
            why = (f"the name {name} {begins}" if name != "Demo.bump" else
                   "Demo.bump is the name of the certified function, and the tool uses it itself")
            for text in (f"def {name} : U := 7\n" + ONE + cert("plusOne"), ONE + cert("plusOne") +
                         f"theorem {name} : True := trivial\n" + cert("plusOne").replace("bump", "next")):
                with self.subTest(text), self.assertRaisesRegex(ValueError, why + ". Choose another name"):
                    self.read(HEAD + text)
        with self.assertRaisesRegex(ValueError, "line 4: the name Demo.bump.deep.one " + begins):
            self.read(HEAD + "namespace Demo.bump.deep\ndef one := 1\nend Demo.bump.deep\n" + ONE + cert("plusOne"))
        for name in ("Mine.Demo.bump.x", "Mine.Demo.bump", "A.B.Demo.bump.prove"):
            with self.subTest(name), self.assertRaisesRegex(ValueError, f"the name {name} {begins}"):
                self.read(HEAD + f"theorem {name} : True := trivial\n" + ONE + cert("plusOne"))
        for text, why in ((HEAD + "private theorem Demo.bump.prove : True := trivial\n" + ONE + cert("plusOne"), "'private' is not"),
                          (HEAD + "variable (Demo : Nat)\n" + ONE + cert("plusOne"), "'variable' is not"),
                          (HEAD + ONE + "namespace Other\ntheorem Demo.next.prove : True := trivial\n" + cert("plusOne") +
                           "end Other\n" + cert("plusOne").replace("bump", "next"), "certify belongs outside")):
            with self.subTest(text), self.assertRaisesRegex(ValueError, why):
                self.read(text)
        for name in ("Demo.bumpy", "Demo.bump2", "Demo.other", "Demo.x.bump", "bump.x"):
            with self.subTest(name):
                self.assertEqual(self.read(HEAD + f"def {name} : U := 7\n" + ONE + cert("plusOne")), "plusOne")
        # The same name, declared in other ways. The last one is seen only in the compiled file.
        for text in ("theorem _root_.Demo.bump.prove : True := trivial\n", "theorem «Demo».«bump».prove : True := trivial\n",
                     "namespace Demo\ntheorem bump.prove : True := trivial\nend Demo\n"):
            with self.subTest(text), self.assertRaisesRegex(ValueError, "line 4: the name Demo.bump.prove " + begins
                                                            if "namespace" in text else "line 3: the name Demo.bump.prove"):
                self.read(HEAD + text + ONE + cert("plusOne"))
        local = HEAD + "def Demo (x : U) : U := x\n  where bump.extra : True := trivial\n" + ONE + cert("plusOne")
        self.assertEqual(self.read(local), "plusOne")
        self.build(local)
        with self.assertRaisesRegex(ValueError, "line 3: the name Demo.bump.extra " + begins):
            self.shown(local)

    def test_equations_of_generated_definitions(self):
        """A proof in the author's file makes Lean add `Demo.bump.scalarValue.eq_1` to this file. It is not the
        author's name. Good tables and loops of fixed length were refused for it on ea164c17."""
        text = HEAD + ONE + ("theorem value (x : U) : Demo.bump.scalarValue x = x + 1 := by simp only [Demo.bump.scalarValue]; rfl\n"
                             "theorem same (x : U) : plusOne x = x + 1 := by simp only [plusOne]\n") + cert("plusOne")
        self.build(text)
        file = self.dir / "names.lean"
        file.write_text(f"import {self.NS}.Author\nopen Lean in\nrun_meta do\n  let env ← getEnv\n"
                        f"  let at? := env.getModuleIdxFor? `{self.NS}.Demo.bump.scalarValue.eq_1\n"
                        "  logInfo m!\"{at?.map fun i => env.header.moduleNames[i.toNat]!}\"\n")
        self.assertIn(f"{self.NS}.Author", self.lean(str(file)).stdout)
        self.assertEqual(self.shown(text), "plusOne")

    def test_certificate_uses_the_generated_theorem(self):
        # Without the reader, Lean takes the author's theorem for the generated one. The certificate shows it.
        own = ("theorem Demo.bump.prove (img) (shape) (f : U → U) (fit : shape = Stand.Demo.bump.abi)\n"
               "    (value : ∀ x, Stand.Demo.bump.scalarValue x = f x) : Stand.Demo.bump.Spec img shape f :=\n"
               "  Stand.Demo.bump.prove img shape f fit value\n")
        with self.assertRaisesRegex(ValueError, "proof of Demo.bump.certified does not use the theorem Stand.Demo.bump.prove"):
            self.accept(HEAD + own + ONE + cert("plusOne"), "plusOne")
        # The head of the proof stays the same, whatever the author's proof begins with.
        for proof in ("have h : x = x := rfl\n    let y := x\n    rfl", "simp [Demo.bump.scalarValue, plusOne]",
                      "revert x\n    exact fun _ => rfl", "calc\n      Demo.bump.scalarValue x = x + 1 := rfl\n      _ = plusOne x := rfl"):
            with self.subTest(proof):
                text = (HEAD + ONE + cert("plusOne")).rstrip() + f" by\n    {proof}\n"
                self.assertIn("Demo.bump.certified", self.accept(text, "plusOne")["theorems"])
        good = rendered(HEAD + ONE + cert("plusOne"), self.NS)
        self.compile("Author", good[:good.index("certify ")] + "axiom Demo.bump.certified : "
                     "Stand.Demo.bump.Spec Demo.placement Stand.Demo.bump.abi plusOne\n")
        self.compile("Gen.Witnesses", WITNESSES.format(ns=self.NS))
        with self.assertRaisesRegex(ValueError, "finds no proof in Demo.bump.certified. This is a fault of the tool, not of your file. Report"):
            self.ask("bump", "plusOne", '["BoundShape.mk", false, 0, ["none"], 0, 0]', "scalarCase")

    def test_lean_warns_about_names_in_patterns(self):
        text = HEAD + """inductive K | nil | b
def ctor (k : K) (y : U) : U := match k, y with | nil, 0 => 1 | _, _ => 0
def first (x y : U) : U := match x, y with | z, 0 => 1 | _, _ => 0
def fine (x : U) : U := match some x, x.toNat with | .none, _ => 0 | .some y, n + 1 => y + BitVec.ofNat 64 n | _, 0 => 7
theorem one (h : 1 = 1) : True := trivial
""" + ONE + cert("plusOne") + "def last (x y : U) : U := x\n"
        text += cert("last").replace("Demo.bump", "Demo.next")
        self.build(HEAD + ONE + cert("plusOne"))  # Nothing was generated for Demo.next. Lean still warns.
        source, file = rendered(text, self.NS), self.dir / "Author.lean"
        file.write_text(source)
        log = self.lean(str(file)).stdout
        # The checker does not allow `inductive`, so it cannot say where the proofs and the theorem stand.
        start = source.encode().index(b"theorem one")
        place = user_text.lines(text.encode(), source.encode(), self.NS, 1, proofs(source.encode(), text.count("certify ")),
                                [(start, source.encode().index(b"\n", start))])
        with self.assertRaises(ValueError) as caught:
            unread_names(log, text, place)
        self.assertEqual(str(caught.exception).split("\n")[0], "author file line 4: in this pattern, nil fits every value, "
                         "because Lean takes it for a new variable. It does not mean the constructor K.nil. Write .nil")
        log = "\n".join(line for line in log.splitlines() if "resembles" not in line)
        self.assertEqual(unread_names(log, text, place), [
            f"author file line {line}: the name {name} is not used here. In a pattern, such a name fits every value. "
            "Check that you mean this" for line, name in ((4, "nil"), (5, "z"),
                                                          (text[:text.index("def last")].count("\n") + 1, "y"))], log)

    def test_lean_warnings_behind_every_name(self):
        """Lean says where a theorem stands. A search in the text missed `été`, `«below»` and a second one in a line."""
        self.build(HEAD + ONE + cert("plusOne"))
        body = " (x y : U) : U := match compare x.toNat 100, y with | lt, 0 => 1 | _, _ => 0\n"
        for before, name, bad in (("theorem start : True := trivial\n", "«below»", True), ("", "été", True),
                                  ("theorem start : True := trivial\n", "été", True),
                                  ("theorem start : True := trivial ", "below", True),
                                  ("", "theorem été (h : 1 = 1) : True := trivial\n", False),
                                  ("", "theorem «two» (h : 1 = 1) : True := trivial\n", False)):
            with self.subTest(before + name):
                text = HEAD + ONE + before + (f"def {name}{body}" if bad else name) + cert("plusOne")
                source, file = rendered(text, self.NS), self.dir / "Author.lean"
                file.write_text(source)
                log = self.lean(str(file)).stdout
                self.assertIn("is not explicitly referenced", log)
                reading = decision(self.lean("--run", str(ACCEPT), "syntax", str(file), str(user_text.begin(
                    text.encode(), source.encode(), self.NS, 1)), CERTIFY).stdout)
                place = user_text.lines(text.encode(), source.encode(), self.NS, 1, reading["proofs"], reading["theorems"])
                if bad:
                    with self.assertRaisesRegex(ValueError, r"line \d: in this pattern, lt fits every value, .* "
                                                r"constructor Ordering\.lt\. Write \.lt"):
                        unread_names(log, text, place)
                else:
                    self.assertEqual(unread_names(log, text, place), [])

    def test_what_a_pattern_and_a_tactic_hide(self):
        """Both files passed on 3c957f75. The message showed a LIMIT and a cap that the model does not use."""
        text = HEAD + """abbrev U32 := BitVec 32
def LIMIT : U := 100
def cap (x : U32) : U32 := if x < 100 then x else 100
namespace Demo2
def limit : U := 7
end Demo2
def named (x : U) : U := match x, x + 1 with | LIMIT, 0 => 1 | _, _ => 0
def used (x : U) : U := match x, x + 1 with | LIMIT, 0 => LIMIT | _, _ => 0
def inner (x : U) : U := match x, x + 1 with | limit, 0 => 1 | _, _ => 0
def some_ (x : U) : U := match some x, x with | some LIMIT, 0 => 1 | _, _ => 0
def iflet (x : U) : U := if let (LIMIT, 0) := (x, x) then 1 else 0
def matches_ (x : U) : U := if (x, x) matches (LIMIT, 0) then 1 else 0
def equations : U → U → U | LIMIT, 0 => 1 | _, _ => 0
def viaEquations (x : U) : U := equations x x
def library (x : U) : U := match x, x + 1 with | max, 0 => 1 | _, _ => 0
namespace Demo3
open Nat
def opened (x : U) : U := match x, x + 1 with | pred, 0 => 1 | _, _ => 0
end Demo3
def tactic (x : U) : U := match x with | 0 => 0 | _ => by first | exact cap x | exact x
def assumed (x : U) : U := match x with | 0 => 0 | _ => ‹U›
def helped (x : U) : U := x + (by exact 5)
def viaHelped (x : U) : U := helped x
def fine (x : U) : U := match x, x + 1 with | y, 0 => y | _, z => z
def constructors (x : U) : U := match some x, x == 0 with | none, _ => 0 | some y, true => y | _, false => 1
def dotted (x : U) : U := match some x with | .none => 0 | .some y => y
def numbers (x : U) : U := match x.toNat, x with | 0, _ => 0 | 7, 255#64 => 1 | n + 1, _ => BitVec.ofNat 64 n
def pairs (x : U) : U := match (x, x + 1) with | (fst, snd) => fst + snd
def byIf (x : U) : U := if x = LIMIT then 1 else 0
def proof (x : U) : U := BitVec.ofNat 64 (⟨x.toNat % 9, by exact Nat.mod_lt _ (by simp)⟩ : Fin 9).val
def nested (x : U) : U := BitVec.ofNat 64 (⟨x.toNat % 9, by exact Nat.mod_lt _ (by decide)⟩ : Fin 9).val
def steps (x : U) : U := go x.toNat where
  go (n : Nat) : U := if h : n = 0 then 0 else go (n - 1) + 1
  termination_by n
  decreasing_by omega
def match_1 (x : U) : U := match x, x + 1 with | LIMIT, 8 => 1 | _, _ => 0
def _hidden (x : U) : U := x + (by exact 5)
def eq_1 (x : U) : U := _hidden x
namespace holder
def foo (x : U) : U := _go x x where _go : U → U → U | LIMIT, 0 => 1 | _, _ => 0
end holder
namespace holder.foo
def user (x : U) : U := _go x x
end holder.foo
open holder.foo
def viaLocal (x : U) : U := user x
def shared (x y : U) : U := match x, y with | z, 0 => z | _, _ => 0
def argument (x bound y : U) : U := match x, y with | bound, 0 => bound | _, _ => bound
def byLet (x y : U) : U := let limit2 : U := 100; match x, y with | limit2, 0 => limit2 | _, _ => limit2
def byWhere (x y : U) : U := match x, y with | most, 0 => most | _, _ => most where most : U := 100
def ifArgument (x limit3 : U) : U := if let (limit3, 0) := (x, limit3) then limit3 else 0
def matchesArgument (x limit3 : U) : U := if (x, limit3) matches (limit3, 0) then limit3 else 0
def swapped (x limit3 : U) : U := match x, limit3 with | limit3, 0 => limit3 | _, y => y
def under (x y : U) : U := match some (x + y) with | some x => x | none => 0
def quoted (x y : U) : U := match x, y with | «Demo2.limit», 0 => «Demo2.limit» | _, _ => Demo2.limit
def hole (x y : U) : U := match y with
  | 0 => 0
  | _ =>
    let amount : U := _
    let _checked : amount = amount := by first | exact (rfl : amount = (cap (x.setWidth 32) : U32)) | exact (rfl : amount = x)
    amount
def same {v : U} : U := v
def implicit (x y : U) : U := match y with
  | 0 => 0
  | _ =>
    let amount : U := same
    let _checked : amount = amount := by exact (rfl : amount = x)
    amount
def assumption (x : U) : U :=
  let amount : U := _
  let _start : x = x := rfl
  let _checked : amount = amount := ‹amount = amount›
  amount
def list (xs : List U) : U := match xs with | [] => 0 | x :: xs => x + list xs
def pair (x y : U) : U := match (x, y) with | (x, y) => x + y
def proofs (x : U) : U :=
  let h : x.toNat % 9 < 9 := by exact Nat.mod_lt _ (by decide)
  let k : x.toNat % 9 < 10 := by exact Nat.lt_succ_of_lt h
  BitVec.ofNat 64 (⟨x.toNat % 9, by exact k⟩ : Fin 10).val
def helper (xs : List U) : U := go xs 0 where
  go : List U → U → U
    | [], acc => acc
    | x :: xs, acc => go xs (acc + x)
def honest (x : U) : U := list [x] + shared x x + pair x x + proofs x + fine x + constructors x + dotted x + numbers x + pairs x + byIf x + proof x + nested x + steps x
"""
        self.build(text + ONE + cert("plusOne"))
        lines = {line.split()[1]: i for i, line in enumerate(text.splitlines(), 1) if line.startswith("def ")}
        for model, place, name, meant in (
                ("named", "named", "LIMIT", "your definition LIMIT"), ("used", "used", "LIMIT", "your definition LIMIT"),
                ("inner", "inner", "limit", "your definition Demo2.limit"), ("some_", "some_", "LIMIT", "your definition LIMIT"),
                ("iflet", "iflet", "LIMIT", "your definition LIMIT"), ("matches_", "matches_", "LIMIT", "your definition LIMIT"),
                ("viaEquations", "equations", "LIMIT", "your definition LIMIT"),
                ("match_1", "match_1", "LIMIT", "your definition LIMIT"),
                ("viaLocal", "foo", "LIMIT", "your definition LIMIT"),
                ("library", "library", "max", "the library's Max.max"),
                ("Demo3.opened", "opened", "pred", "the library's Nat.pred")):
            with self.subTest(model):
                with self.assertRaises(ValueError) as caught:
                    self.shown(text + cert(model))
                self.assertIn(f"line {lines[place]}: in this pattern, {name} fits every value, because Lean takes it for a "
                              f"new variable. It does not mean {meant}. Write the value itself, or compare with `if`\n",
                              str(caught.exception))
        for model, place in (("tactic", "tactic"), ("assumed", "assumed"), ("viaHelped", "helped"), ("eq_1", "_hidden")):
            with self.subTest(model), self.assertRaisesRegex(
                    ValueError, f"line {lines[place]}: here Lean chooses a value with a tactic .`by` or `‹ ›`., and the pass "
                    "message would not show which one. Write the value itself. In a definition, a tactic may only prove something, "
                    "and it may not fix a value that you left open before, for example with `_`"):
                self.shown(text + cert(model))
        for model, name in (("argument", "bound"), ("byLet", "limit2"), ("byWhere", "most"), ("ifArgument", "limit3"),
                            ("matchesArgument", "limit3"), ("swapped", "limit3"), ("under", "x")):
            with self.subTest(model):
                with self.assertRaises(ValueError) as caught:
                    self.shown(text + cert(model))
                self.assertIn(f"line {lines[model]}: in this pattern, `{name}` is a new variable that fits every value. It is "
                              f"not the `{name}` that you already have there. If you mean that one, compare with `if`. "
                              "Otherwise choose another name\n",
                              str(caught.exception))
        with self.assertRaisesRegex(ValueError, f"line {lines['quoted']}: in this pattern, `«Demo2.limit»` is a new variable"):
            self.shown(text + cert("quoted"))
        for model, below in (("hole", 5), ("implicit", 5), ("assumption", 3)):
            with self.subTest(model), self.assertRaisesRegex(
                    ValueError, f"line {lines[model] + below - (model != 'assumption' and 1)}: here Lean chooses a value"):
                self.shown(text + cert(model))
        self.assertEqual(self.answer(text + cert("honest"))["unsure"], [])
        self.assertEqual(self.answer(text + cert("helper"))["unsure"], [
            f"line {lines['helper'] + 3}: in this pattern, `xs` is a new variable that fits every value. It is not the `xs` "
            "that you already have there. Check that you mean this"])
        self.assertEqual(self.shown(text + cert("honest")), "honest")

    def test_a_compiled_match_used_by_hand(self):
        """R1's case. The text shown has `| LIMIT, 0`, and the model used the match that Lean had compiled from it."""
        hand = "(fun _ _ => U) x y (fun _ => 1) (fun _ _ => 0)\n"
        text = (HEAD + "def LIMIT : U := 100\nnamespace holder\n"
                "def foo (x y : U) : U := match x, y with | LIMIT, 0 => 1 | _, _ => 0\nend holder\n"
                "def full (x y : U) : U := holder.foo.match_1 " + hand + "namespace holder.foo\n"
                "def inside (x y : U) : U := match_1 " + hand + "end holder.foo\nopen holder.foo\n"
                "def opened (x y : U) : U := match_1 " + hand + "def via (x y : U) : U := inside x y\n"
                "def shared (x y : U) : U := match x, y with | z, 0 => z | _, _ => 0\n")
        self.build(text + ONE + cert("plusOne"))
        for model in ("full", "holder.foo.inside", "opened", "via"):
            with self.subTest(model), self.assertRaisesRegex(ValueError, "line 5: in this pattern, LIMIT fits every value"):
                self.shown(text + cert(model))
        # Lean itself uses the same compiled match again. This says nothing about the author's text.
        self.assertEqual(self.shown(text + cert("shared")), "shared")

    def test_a_helper_with_a_dot_in_its_name(self):
        """The tester's case. The helper looked like the compiled match of `holder.foo`, and no check read its pattern."""
        text = (HEAD + "def LIMIT : U := 100\ndef holder.foo (x : U) : U := x\nnamespace holder.foo\n"
                "def other (x : U) : U := x\nend holder.foo\ndef holder (x : U) : U := NAME x true\n"
                "HOW NAME : U → Bool → U | FIRST, true => FIRST + 3 | _, _ => 0\nopen holder.foo\n"
                "def f (x _y : U) : U := USED x true\n")

        def file(how, name, used, first):
            body = text.replace("USED", used).replace("HOW", how).replace("NAME", name).replace("FIRST", first)
            return body + ONE + cert("plusOne"), body + cert("f")
        for name in ("foo.match_1", "foo.go"):
            with self.subTest(name):
                built, asked = file("where", name, name.split(".")[1], "LIMIT")
                self.build(built)
                with self.assertRaisesRegex(ValueError, f"line 9: the helper `{name}` has a dot in its name"):
                    self.shown(asked)
        # Also in a definition that the model does not use. Only `where` makes a helper, `let rec` is not supported.
        body = (HEAD + "namespace N\ndef g (x : U) : U := foo.go x\nwhere foo.go (z : U) : U := z\nend N\n"
                "def f (x _y : U) : U := x\n")
        self.build(body + ONE + cert("plusOne"))
        with self.assertRaisesRegex(ValueError, "line 5: the helper `foo.go` has a dot in its name"):
            self.shown(body + cert("f"))
        built, asked = file("where", "go", "holder.go", "z")
        self.build(built)
        self.assertEqual(self.shown(asked), "f")

    def test_known_gaps_of_the_guide(self):
        """These files pass although a reader can take them for something else; the guide and the CHANGELOG say so.

        If you close a gap, this test fails. Then take out the sentences on `xs[i]`, or on `let (a, b)` and `fun (a, b)`, too.
        """
        text = (HEAD + "def LIMIT : U := 100\ndef cap (x : U) : U := if x < 100 then x else 100\n"
                "def index (x y : U) : U := match y with\n  | 0 => 0\n  | _ =>\n    let _second : 0 < 2 := by decide\n"
                "    let i : Nat := _\n    [x, cap x][i]\n"
                "def same {n : Nat} : Nat := n\ndef implicit (x y : U) : U := match y with\n  | 0 => 0\n  | _ =>\n"
                "    let _second : 0 < 2 := by decide\n    let i : Nat := same\n    [x, cap x][i]\n"
                "def pair (x y : U) : U :=\n  let (a, LIMIT) := (x, y)\n  if a = LIMIT then 1 else 0\n"
                "def fits (x y : U) : U := (fun (a, LIMIT) => if a = LIMIT then 1 else 0 : U × U → U) (x, y)\n")
        self.build(text + ONE + cert("plusOne"))
        for model in ("index", "implicit", "pair", "fits"):
            with self.subTest(model):
                self.assertEqual(self.shown(text + cert(model)), model)

    def test_no_value_comes_out_of_a_fact(self):
        # Our reader refuses the word `noncomputable`, and Lean compiles none of these without it.
        facts = """theorem thm : ∃ n : U, n = 5 := ⟨5, rfl⟩
def fact : ∃ n : U, n = 5 := ⟨5, rfl⟩
abbrev short : ∃ n : U, n = 5 := ⟨5, rfl⟩
def Says : Prop := ∃ n : U, n = 5
def named : Says := ⟨5, rfl⟩
def both : (∃ n : U, n = 5) ∧ True := ⟨⟨5, rfl⟩, trivial⟩
def given (m : U) : ∃ n : U, n = m := ⟨m, rfl⟩
def lifted : PLift (∃ n : U, n = 5) := ⟨⟨5, rfl⟩⟩
def pair : PProd Nat (∃ n : U, n = 5) := ⟨0, ⟨5, rfl⟩⟩
def sub : {n : U // ∃ k : U, k = n + 5} := ⟨0, ⟨5, rfl⟩⟩
def some : Nonempty {n : U // n = 5} := ⟨⟨5, rfl⟩⟩
theorem width : ∃ n : Nat, n = 64 := ⟨64, rfl⟩
def size {n : Nat} (_ : BitVec n) : Nat := n
def Wide : Type := BitVec width.choose
def Is (x : U) : Prop := x = fact.choose
def isFive (x : U) : Decidable (Is x) := decidable_of_iff (x = 5) (by unfold Is; rw [fact.choose_spec])
def one (x : U) : U := match isFive x with | .isTrue _ => 1 | .isFalse _ => 0
"""  # Lean compiles the last four. A type and a proposition compute nothing, and `isFive` computes `x = 5` as written.
        values = ("thm.choose", "fact.choose", "short.choose", "named.choose", "both.1.choose", "(given 5).choose",
                  "lifted.down.choose", "pair.2.choose", "sub.property.choose", "Classical.choose fact",
                  "(Classical.choice some).val", "(Classical.indefiniteDescription _ fact).val",
                  "Classical.epsilon (fun n : U => n = 5)", "(⟨5, rfl⟩ : ∃ n : U, n = 5).choose",
                  "(let h : ∃ n : U, n = 5 := ⟨5, rfl⟩; h.choose)", "(by exact fact.choose)",
                  "(let y : U := fact.choose; y)", "h where h : U := fact.choose",
                  "(0 : BitVec width.choose).setWidth 64", "BitVec.ofNat 64 (size (0 : BitVec width.choose))",
                  "(match Classical.propDecidable (∃ n : U, n = x) with | .isTrue _ => 1 | .isFalse _ => 0)",
                  "@Classical.ofNonempty U ⟨5⟩", "(Classical.inhabited_of_nonempty ⟨x⟩).default",
                  "(if 0 < 1 then 5 else fact.choose)")
        text = HEAD + facts + "".join(f"def v{i} (x : U) : U := x + {v}\n" for i, v in enumerate(values))
        file = self.dir / "Facts.lean"
        file.write_text(text.replace("layout Demo from image using AAPCS64\n", ""))
        found = re.findall(r"Facts\.lean:(\d+):\d+: error(?:\(([\w.]+)\))?", self.lean(str(file)).stdout)
        first = len((HEAD + facts).splitlines())  # One line is left out above.
        self.assertEqual(sorted(set(found), key=lambda x: int(x[0])),
                         [(str(first + i), "lean.dependsOnNoncomputable") for i in range(len(values))])
        with self.assertRaisesRegex(ValueError, "model fact.choose is not a definition in this file"):
            self.read(HEAD + facts + cert("fact.choose"))

    def test_a_request_must_speak_of_the_code(self):
        item = dict(symbol="bump", model="plusOne", shape=["BoundShape.mk", False, 0, ["none"], 0, 0], cases=[])
        with self.assertRaisesRegex(ValueError, "does not say which code the program file holds"):
            decision(self.lean("--run", str(ACCEPT), "accept", self.NS, "Demo", json.dumps([item])).stdout)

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
                self.compile("Gen.Cases", f"import {self.NS}.Gen.Image")
                self.compile("Gen.Witnesses", f"import {self.NS}.Author")
                if swap == "neither":
                    self.assertEqual(self.ask("bump", "zeroFold", shape)["certificates"][0]["model"], "zeroFold")
                else:
                    with self.assertRaisesRegex(ValueError, "is not projection 0"):
                        self.ask("bump", "zeroFold", shape)

    def test_accept(self):
        report = self.accept(HEAD + ONE + cert("plusOne"), "plusOne")
        self.assertEqual(report["certificates"], [{"theorem": "Demo.bump.certified", "model": "plusOne"}])
        self.assertEqual(set(report["theorems"]), {"Demo.bump.certified",
                                                 "Stand.Concrete.bump.scalarCase.witnessed"})

    # The witnesses of a scalar case name the library through `open`, as the real generator does.
    LIBRARY = """namespace Walk
structure Env where
  ret : Nat
namespace Platform.Linked
def imageEnv (n : Nat) : Env := ⟨n⟩
def state (n : Nat) : BitVec 64 := .ofNat 64 n
theorem ret (n : Nat) : (imageEnv n).ret = n := rfl
end Platform.Linked
end Walk
"""
    OPENED = """import {ns}.Author
namespace {ns}.Concrete
open {ns}.Walk
abbrev machine := Platform.Linked.imageEnv 3
namespace bump
open {ns}.Demo.bump
abbrev start := Platform.Linked.state 128
namespace scalarCase
def Full.Result {{model : BitVec 64 → BitVec 64}} (_ : Spec {ns}.image abi model) : Prop :=
  machine.ret = 3 ∧ scalarValue start = model 128
theorem full {{model : BitVec 64 → BitVec 64}} (h : Spec {ns}.image abi model) : Full.Result h :=
  ⟨by exact Platform.Linked.ret 3, h.2 128⟩
def Result {{model : BitVec 64 → BitVec 64}} (_ : Spec {ns}.image abi model) : Prop :=
  scalarValue 128 = model 128
theorem concrete_run {{model : BitVec 64 → BitVec 64}} (h : Spec {ns}.image abi model) : Result h := h.2 128
theorem witnessed : Result _root_.Demo.bump.certified := concrete_run _root_.Demo.bump.certified
end scalarCase
end bump
end {ns}.Concrete
"""

    def opened(self, text, model="plusOne"):
        self.compile("Gen.Paths", (PATHS + "namespace {ns}\n" + self.LIBRARY + "end {ns}\n").format(ns=self.NS))
        self.compile("Gen.Image", IMAGE.format(ns=self.NS))
        self.compile("Author", rendered(text, self.NS))
        self.compile("Gen.Cases", f"import {self.NS}.Gen.Image\n")
        # The generator writes this part into Gen.Cases. The check must hold for later modules without that.
        self.compile("Gen.Witnesses", self.OPENED.format(ns=self.NS))
        return self.ask("bump", model, '["BoundShape.mk", false, 0, ["none"], 0, 0]', "scalarCase")

    def test_author_names_stay_out_of_the_witnesses(self):
        good = HEAD + ONE + cert("plusOne")
        self.assertEqual(self.opened(good)["certificates"][0]["model"], "plusOne")
        # The author's own abbreviations, helpers and unused names do no harm.
        self.opened(HEAD + "abbrev Money := U\ndef one : U := 1\ndef Platform.Other.state := 0\n"
                    "def plusOne (x : Money) : Money := x + one\n" + cert("plusOne"))
        env = f"def Platform.Linked.imageEnv (n : Nat) : {self.NS}.Walk.Env := ⟨n⟩\n"
        for name, line in (
                ("machine.ret", "def machine.ret : Nat := 3\n"),
                ("Platform.Linked.state", "def Platform.Linked.state (n : Nat) : U := BitVec.ofNat 64 n\n"),
                ("Platform.Linked.imageEnv", env),
                # Here only a tactic proof takes the author's name.
                ("Platform.Linked.ret", "theorem Platform.Linked.ret (n : Nat) : n = n := rfl\n")):
            with self.subTest(name):
                with self.assertRaisesRegex(ValueError, f"uses {re.escape(name)} from the author file"):
                    self.opened(HEAD + line + ONE + cert("plusOne"))
        # A one-word name is taken only where the library's does not fit, here for a start of another type.
        library, opened = self.LIBRARY, self.OPENED
        self.LIBRARY += "def Walk.Run (x : BitVec 64) : Prop := x = x\n"
        self.OPENED = opened.replace("machine.ret = 3 ∧", "Run start ∧").replace(
            "scalarValue start", "scalarValue 128").replace(
            "by exact Platform.Linked.ret 3", "by first | exact rfl | trivial")
        self.opened(good)
        with self.assertRaisesRegex(ValueError, r"uses (Platform\.Linked\.state|Run) from the author file"):
            self.opened(HEAD + "def Platform.Linked.state (_ : Nat) : Bool := true\n"
                        "def Run (_ : Bool) : Prop := True\n" + ONE + cert("plusOne"))
        # Only the one-word name is the author's. Lean takes it without an error.
        self.OPENED = opened.replace("machine.ret = 3 ∧", "Run true ∧").replace(
            "by exact Platform.Linked.ret 3", "trivial")
        with self.assertRaisesRegex(ValueError, r"Result uses Run from the author file"):
            self.opened(HEAD + "def Run (_ : Bool) : Prop := True\n" + ONE + cert("plusOne"))
        self.LIBRARY, self.OPENED = library, opened
        # The rule rests on this: no author name lies in a namespace of the library or of the run.
        for name in ("CertiFFI.Card.extra", f"{self.NS}.Concrete.machine", f"{self.NS}.extra"):
            with self.subTest(name), self.assertRaisesRegex(ValueError, "belongs to a library"):
                self.shown(HEAD + f"def {name} : Nat := 3\n" + ONE + cert("plusOne"))
        # A requested model may appear in the last theorem only.
        self.OPENED = self.OPENED.replace("scalarValue start = model 128",
                                          "scalarValue start = model 128 ∧ limits.top 0 = limits.top 0"
                                          ).replace("h.2 128⟩", "h.2 128, rfl⟩")
        self.LIBRARY += "def Walk.limits.top (x : BitVec 64) := x\n"
        self.opened(good)
        with self.assertRaisesRegex(ValueError, r"uses limits\.top from the author file"):
            self.opened(HEAD + "def limits.top (x : U) := x + 1\n" + cert("limits.top"), "limits.top")

    def test_examples_stay_apart_from_the_author(self):
        self.build(HEAD + ONE + cert("plusOne"))
        self.compile("Gen.Cases", "import Stand.Author\n" + CASES.format(ns=self.NS))
        self.compile("Gen.Witnesses", WITNESSES.format(ns=self.NS))
        with self.assertRaisesRegex(ValueError, "Gen.Cases is not separate from the author module"):
            self.ask("bump", "plusOne", '["BoundShape.mk", false, 0, ["none"], 0, 0]', "scalarCase")

    def test_a_later_module_needs_a_names_rule(self):
        """A generated module after the author file that nobody wrote a rule for."""
        text = ACCEPT.read_text()
        copy = self.dir / "norule.lean"
        for module, end in (("Witnesses", "n =>"), ("Cases", "_ => [])]")):
            rule = f"[(ns ++ `Gen.{module}, fun {end}"
            self.assertEqual(text.count(rule), 1)
            copy.write_text(text.replace(rule, f"[(ns ++ `Gen.Other, fun {end}"))
            with self.subTest(module), patch(f"{__package__}.test_accept.ACCEPT", copy):
                with self.assertRaisesRegex(ValueError, f"no rule says which names .* Stand.Gen.{module} may use"):
                    self.accept(HEAD + ONE + cert("plusOne"), "plusOne")

    def test_named_attacks_need_their_false_equation(self):
        """The attacks compile only through the smuggled equation. The reader refuses them as well."""
        for name, attack in (("kernel off", KERNEL), ("axiom printer", AXIOM)):
            text = stated(attack)
            with self.subTest(name):
                with self.assertRaisesRegex(ValueError, "line 4:"):
                    self.read(text, 2)
                # Without the extra declarations the same claim has no proof.
                file = self.dir / "Honest.lean"
                for module, body in (("Gen.Paths", PATHS), ("Gen.Image", IMAGE)):
                    self.compile(module, body.format(ns=self.NS))
                for proof in ("simp [Demo.bump.scalarValue, plusTwo]", "simp only [step_eq]"):
                    file.write_text(rendered((HEAD + TWO + cert("plusTwo")).rstrip() + f" by\n    {proof}\n", self.NS))
                    self.assertNotEqual(self.lean(str(file)).returncode, 0)

    def test_kernel_check_alone(self):
        """Skip the reader, so that only the last check can object."""
        for name, built, reason in (
                # The default tactic opens the computed value first, so apply the false equation by name.
                ("kernel off", stated(KERNEL), "absurd0"),
                ("hidden axiom", stated(AXIOM), "on axiom step_eq"),
                ("unused axiom", HEAD + ONE + "axiom spare : False\n" + cert("plusOne"), "axiom spare"),
                ("model swapped", MACRO, "witnessed uses plusOne from the author file")):
            with self.subTest(name), self.assertRaisesRegex(ValueError, reason):
                self.accept(built, "plusOne" if name == "unused axiom" else "plusTwo")
        # Without examples the names rule has nothing to object to. The kernel still refuses the certificate.
        self.build(MACRO)
        self.compile("Gen.Cases", f"import {self.NS}.Gen.Image\n")
        self.compile("Gen.Witnesses", f"import {self.NS}.Author\n")
        shape = '["BoundShape.mk", false, 0, ["none"], 0, 0]'
        with self.assertRaisesRegex(ValueError, "bump.certified does not state the result for plusTwo"):
            self.ask("bump", "plusTwo", shape)
        self.assertEqual(self.ask("bump", "plusOne", shape)["theorems"], ["Demo.bump.certified"])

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

    # A Spec of the real form. Its premise `False` makes every statement below provable, also the
    # wrong ones, so only the comparison with `Spec` can object.
    SPEC = """import {ns}.Gen.Paths
import CertiFFI.Card.Entry.CallSafety.Certify
import CertiFFI.Card.Entry.CallSafety.LayoutPlan
namespace {ns}
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open IsaWitness.Std OSWitness.Machine
def image : Nat := 256
namespace Demo.bump
def abi : Certify.Shape := ⟨0, none, 0, 0⟩
def accessPlan : AccessPlan := {access}
{loaded}{joint}def dataScope (_ : State) : BitVec 64 → Prop := fun v => v = 0
def Spec (_img : Nat) (shape : Certify.Shape) (f : BitVec 64 → BitVec 64) : Prop :=
  {interface}∀ (plan : AccessPlan) (E : Env) (s : State){steps} plan 0 = none → False →
    ∃ {count}dst, Run E n s dst ∧ Recorded plan E {scope} n s dst ∧ dst.regs._PC = E.ret ∧ dst.regs.SP_EL0 = f 0
theorem prove (img : Nat) (shape : Certify.Shape) (f : BitVec 64 → BitVec 64)
    (fit : shape = abi) (_ : ∀ x, scalarValue x = f x) : Spec img shape f := by
  first | exact ⟨fit, by intros; contradiction⟩ | (unfold Spec; intros; contradiction)
end Demo.bump
end {ns}
"""
    INTERRUPTED = """import {first}
import CertiFFI.Card.Entry.CallSafety.RetryPlan
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Std OSWitness.Machine
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
{before}namespace Stand.Demo.bump
def InterruptedSpec (_img : Nat) (shape : Certify.Shape) (f : BitVec 64 → BitVec 64) : Prop :=
  {fit} ∧ ∀ (launch : CertiFFI.Card.Interrupt.Entry.Launch) (declared : BitVec 64 → Prop)
    (kernel : OSWitness.Linux.LinuxK) (E : Env) (s : State){steps}
    {more}{plan} 0 = none → False →
    {code}{data}{entry}{outcome} launch declared kernel {env} {start}
      (fun dst : State => {result})
{extra}
theorem all : InterruptedSpec Stand.image {shape} (fun x => {model}) := {proof}
end Stand.Demo.bump
"""
    LAST = """import Stand.Gen.Retry
import Stand.Author
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety Stand.Demo.bump
theorem Demo.bump.{name} : Stand.Demo.bump.InterruptedSpec Stand.image {shape} {last} := Stand.Demo.bump.all
"""
    LOADED = "theorem loaded {E : Env} : accessPlan 0 = none := rfl\n"
    ROW = "some (.ldrPost ⟨1, 16, 31, 30⟩, 8)"
    CODE = "(∀ p w, E.code p w → ∀ i < 4, declared (p + BitVec.ofNat 64 i)) → "

    def lifted(self, author=HEAD + ONE + "def plusTwo (x : U) := x + 2\n" + cert("plusOne"), ask=True,
               scope="(fun _ => False)", joint="", counted=False,
               interface="shape = abi ∧ ", access="fun _ => none", loaded=LOADED, **changes):
        if not (BUILT / "CertiFFI/Card/Entry/Interrupted.olean").is_file():
            self.skipTest("build CertiFFI.Card.Entry.Interrupted first")
        part = dict(extra="", before="", name="interrupted", shape="abi", model="x + 1", last="plusOne",
                    first="Stand.Gen.Image", fit="shape = abi", more="", plan="accessPlan",
                    outcome="Interrupted.Outcome", steps="," if counted else " (n : Nat), n = n →", code=self.CODE, data="", env="E", start="s",
                    entry="Interrupted.Entry declared kernel s → ", result="dst.regs.SP_EL0 = f 0",
                    proof="⟨rfl, by intros; contradiction⟩")
        if getattr(self, "base", None) != (author, scope, joint, counted, interface, access, loaded):
            self.compile("Gen.Paths", PATHS.format(ns=self.NS))
            self.compile("Gen.Image", self.SPEC.format(
                ns=self.NS, scope=scope, joint=joint, steps=part["steps"], count="n " if counted else "",
                interface=interface, access=access, loaded=loaded))
            self.compile("Author", rendered(author, self.NS))
            self.compile("Gen.Cases", CASES.format(ns=self.NS))
            # No example: with the premise `False` this Spec covers no call.
            self.compile("Gen.Witnesses", f"import {self.NS}.Author\n")
            self.base = author, scope, joint, counted, interface, access, loaded
        self.compile("Gen.Retry", self.INTERRUPTED.format(**part | changes))
        self.compile("Gen.Interrupted", self.LAST.format(**part | changes))
        return self.ask("bump", "plusOne", '["BoundShape.mk", false, 0, ["none"], 0, 0]', interrupted=ask)

    def test_interrupted(self):
        report = self.lifted()
        self.assertEqual(report["theorems"], ["Demo.bump.certified", "Demo.bump.interrupted"])
        self.assertEqual(report["certificates"], [dict(theorem="Demo.bump.certified", model="plusOne")])
        # With data accesses, one more condition.
        self.lifted(scope="(dataScope s)", data="(∀ v, dataScope s v → declared v) → ")
        # A run whose step count is found, not given.
        self.lifted(counted=True)
        # A function with calls is stated with the plan of all functions.
        # The two plans must differ, or the kernel rightly takes one for the other. So this one does not compute.
        joint = (f"noncomputable def jointPlan : AccessPlan := fun p => @ite _ (p = 0) (Classical.propDecidable _) none ({self.ROW})\n"
                 "theorem linked {E : Env} : jointPlan 0 = none := if_pos rfl\n")
        self.lifted(joint=joint, plan="jointPlan")
        with self.assertRaisesRegex(ValueError, "interrupted does not state the result"):
            self.lifted(joint=joint)
        # A module that nobody asked for is not read and gives no result.
        self.assertNotIn("Demo.bump.interrupted", self.lifted(ask=False)["theorems"])

    def test_interrupted_for_a_plan_that_fits(self):
        """The interrupted result names one access plan. Its premise is that the code is loaded with this plan. With a
        plan of another program nothing could meet it, and the result would hold without saying anything."""
        wrong, not_shown = f"fun _ => {self.ROW}", "is not shown to be the one of its code"
        self.lifted()
        for name, reason, changes in (
                ("no proof", "Demo.bump.loaded is missing", dict(access=wrong, loaded="")),
                ("proof of something else", not_shown, dict(access=wrong, loaded="theorem loaded {E : Env} : True := trivial\n")),
                ("what to prove as a hypothesis", not_shown, dict(access=wrong, loaded=
                 "theorem loaded {E : Env} (h : accessPlan 0 = none) : accessPlan 0 = none := h\n")),
                ("axiom", "on axiom Stand.Demo.bump.loaded", dict(access=wrong, loaded=
                 "axiom loaded {E : Env} : accessPlan 0 = none\n")),
                ("the plan of all functions", not_shown, dict(plan="jointPlan", joint=
                 f"def jointPlan : AccessPlan := {wrong}\n"
                 "theorem linked {E : Env} : accessPlan 0 = none := rfl\n"))):
            with self.subTest(name), self.assertRaisesRegex(ValueError, reason):
                self.lifted(**changes)

    def test_interrupted_for_one_of_two(self):
        self.lifted()
        body = self.SPEC.format(ns=self.NS, scope="(fun _ => False)", joint="", steps=" (n : Nat), n = n →", count="",
                                interface="shape = abi ∧ ", access="fun _ => none", loaded=self.LOADED)
        start, end = body.index("namespace Demo.bump"), body.index("end Stand\n")
        score = body[start:end].replace("Demo.bump", "Demo.score").replace(
            "scalarValue x = f x", "Demo.bump.scalarValue x + x = f x")
        self.compile("Gen.Image", body[:end] + score + body[end:])
        self.compile("Author", author(self.PAIR, self.NS, 2)[0])
        for module in ("Gen.Witnesses", "Gen.Retry", "Gen.Interrupted"):
            file = self.dir / self.NS / (module.replace(".", "/") + ".lean")
            self.compile(module, f"import {self.NS}.Author\n" if module == "Gen.Witnesses" else file.read_text())
        def ask(*asked):
            shape = ["BoundShape.mk", False, 0, ["none"], 0, 0]
            request = json.dumps([dict(symbol=fn, model=model, shape=shape, cases=[], interrupted=fn in asked,
                                       code="not compared") for fn, model in (("bump", "plusOne"), ("score", "twice"))])
            return decision(self.lean("--run", str(ACCEPT), "accept", self.NS, "Demo", request).stdout)
        self.assertEqual(ask("bump")["theorems"],
                         ["Demo.bump.certified", "Demo.bump.interrupted", "Demo.score.certified"])
        with self.assertRaisesRegex(ValueError, "Demo.score.interrupted does not state the result"):
            ask("bump", "score")

    def test_interrupted_refused(self):
        # Before the certify line, where the reader allows other declarations.
        author = HEAD + ONE + "theorem Demo.bump.interrupted : True := trivial\n" + cert("plusOne")
        other = "interrupted does not state the result"
        # Lean prefers a full name to one that an `open` shortens. The definitions stand in the module of
        # the statement here, because one that imports the author's file is refused before.
        def captured(name, count, value):
            arguments = "".join(f" {{a{i} : Sort _}} (_ : a{i})" for i in range(count))
            return dict(before=f"def Interrupted.{name}{arguments} : Prop := {value}\n")
        for name, reason, changes in (
                ("statement after the author", "Retry is not separate from the author module", dict(first="Stand.Author")),
                ("another Outcome", other, captured("Outcome", 6, "True")),
                ("another Entry", other, captured("Entry", 3, "False")),
                ("without the certified run", other, dict(outcome="Weaker", before=
                 "def Weaker (r : CertiFFI.Card.Interrupt.Entry.Launch) (P : BitVec 64 → Prop)\n"
                 "    (k : OSWitness.Linux.LinuxK) (E : Env) (s : State) (Done : State → Prop) : Prop :=\n"
                 "  ∃ dst, dst.regs._PC = E.ret ∧ Done dst ∧ Interrupted.Result r P k E.ret E.writes s dst\n")),
                ("no interface", "Spec: no interface", dict(interface="", fit="shape = shape")),
                ("accesses that depend on the step count", "the accesses depend on the step count",
                 dict(counted=True, scope="(fun _ => n = 0)")),
                ("other model", "interrupted uses plusTwo from the author file", dict(model="x + 2", last="plusTwo")),
                ("other interface", other, dict(shape="⟨1, none, 0, 0⟩", fit="shape = shape")),
                ("missing", "spare uses plusOne from the author file", dict(name="spare")),
                ("no result", other, dict(result="True")),
                ("another result", other, dict(result="dst.regs.SP_EL0 = f 1")),
                ("a result about the entry", other, dict(result="s.regs.SP_EL0 = f 0")),
                ("another return address", other, dict(env="{ E with ret := 0 }")),
                ("another entry state", other, dict(start="{ s with mem := s.mem }", more="s = s → ")),
                ("other declared memory", other, dict(entry="Interrupted.Entry (fun _ => False) kernel s → ")),
                ("one more condition", other, dict(more="(∀ v, declared v) → ")),
                ("empty condition", other, dict(more="False → ")),
                ("no condition on the code", other, dict(code="")),
                ("no condition on the entry", other, dict(entry="")),
                ("no condition on the data", other, dict(scope="(dataScope s)")),
                ("axiom", "on axiom Stand.Demo.bump.hole",
                 dict(extra="axiom hole : False", proof="hole.elim")),
                ("by the author", "is declared by the author", dict(author=author, name="spare", ask=False))):
            with self.subTest(name), self.assertRaisesRegex(ValueError, reason):
                self.lifted(**changes)
        # The kernel refuses these two as well when the names rule does not speak first.
        rule = "    untouched written allowed consts\n"
        text = ACCEPT.read_text()
        self.assertEqual(text.count(rule), 1)
        copy = self.dir / "nonames.lean"
        copy.write_text(text.replace(rule, "    discard <| pure (allowed, consts)\n"))
        with patch(f"{__package__}.test_accept.ACCEPT", copy):
            for changes in (dict(model="x + 2", last="plusTwo"), dict(name="spare")):
                with self.subTest(changes), self.assertRaisesRegex(ValueError, other):
                    self.lifted(**changes)

    def test_model_from_the_program(self):
        with self.assertRaisesRegex(ValueError, "depends on Stand.Demo.bump.scalarValue"):
            self.accept(WRAPPED, "mine")

    # Two functions. The caller's goal shows the callee as the model of its certificate.
    SCORE = """import {ns}.Gen.Paths
import CertiFFI.Card.Entry.CallSafety.Certify
namespace {ns}
open CertiFFI.Card.Entry.CallSafety
structure Image where
  bumpPC : Nat
def image : Image := ⟨256⟩
""" + "".join(f"""namespace Demo.{fn}
def abi : Certify.Shape := ⟨0, none, 0, 0⟩
def Spec (_img : Image) (shape : Certify.Shape) (f : BitVec 64 → BitVec 64) : Prop :=
  shape = abi ∧ ∀ x, {value} = f x
theorem prove (img : Image) (shape : Certify.Shape) (f : BitVec 64 → BitVec 64)
    (fit : shape = abi) (value : ∀ x, {value} = f x) : Spec img shape f := ⟨fit, value⟩
end Demo.{fn}
""" for fn, value in (("bump", "Demo.bump.scalarValue x"),
                      ("score", "Demo.bump.scalarValue x + x"))) + "end {ns}\n"
    PAIR = (HEAD + ONE + "certify Demo.bump (x : U @ x0) returns x0 frame 0 keeps abi\n  models plusOne by\n    rfl\n"
            "def twice (x : U) := plusOne x + x\n"
            "certify Demo.score (x : U @ x0) returns x0 frame 0 keeps abi\n  models twice by\n    rfl\n")

    def pair(self, text):
        for module, body in (("Gen.Paths", PATHS), ("Gen.Image", self.SCORE)):
            self.compile(module, body.format(ns=self.NS))
        self.compile("Author", author(text, self.NS, 2)[0])
        self.compile("Gen.Cases", f"import {self.NS}.Gen.Image\n")
        self.compile("Gen.Witnesses", f"import {self.NS}.Author\n")

    def several(self, *asked):
        shape = ["BoundShape.mk", False, 0, ["none"], 0, 0]
        request = json.dumps([dict(symbol=fn, model=model, shape=shape, cases=[], interrupted=False, code="not compared")
                              for fn, model in asked])
        return decision(self.lean("--run", str(ACCEPT), "accept", self.NS, "Demo", request).stdout)

    def test_several_certificates(self):
        self.pair(self.PAIR)
        both = ("bump", "plusOne"), ("score", "twice")
        self.assertEqual(self.several(*both)["certificates"], [
            {"theorem": f"Demo.{fn}.certified", "model": model} for fn, model in both])
        for asked, reason in (
                (both[1:], "Demo.bump.certified was not requested"),
                (both[:1], "Demo.score.certified was not requested"),
                ((*both, both[0]), "requested twice"), ((), "no certificate requested"),
                ((("bump", "twice"), both[1]), "bump.certified does not state the result for twice"),
                ((both[0], ("score", "plusOne")), "score.certified does not state the result for plusOne"),
                ((*both, ("other", "twice")), "other")):
            with self.subTest(asked), self.assertRaises((ValueError, RuntimeError)) as caught:
                self.several(*asked)
            self.assertIn(reason, str(caught.exception))

    def test_names_ending_in_a_number(self):
        # Lean makes such names itself. The search for other certificates must pass over them.
        self.pair(self.PAIR)
        self.compile("Author", author(self.PAIR, self.NS, 2)[0] + """
open Lean in
run_cmd Elab.Command.liftCoreM do
  addDecl (.defnDecl { name := .num `extra 1, levelParams := [], type := mkConst ``Nat,
                       value := mkNatLit 0, hints := .abbrev, safety := .safe })
""")
        both = ("bump", "plusOne"), ("score", "twice")
        self.assertEqual(len(self.several(*both)["certificates"]), 2)
        shape = ["BoundShape.mk", False, 0, ["none"], 0, 0]
        request = json.dumps([dict(symbol=fn, model=model, shape=shape, cases=[], interrupted=False, code="not compared")
                              for fn, model in both])
        self.assertNotIn("PANIC", self.lean("--run", str(ACCEPT), "accept", self.NS, "Demo", request).stdout)

    def test_reads_several(self):
        file = self.dir / "read.lean"

        def read(text, attempt=2):
            source = author(text, self.NS, attempt)[0]
            file.write_text(source)
            reading = decision(self.lean("--run", str(ACCEPT), "syntax", str(file), str(user_text.begin(text.encode(), source.encode(), self.NS, attempt)),
                                         CERTIFY).stdout)
            check_reading(text, reading)
            user_text.compiled(text.encode(), source.encode(), self.NS, attempt, reading["proofs"])
            return reading["models"]
        first = self.PAIR.replace(" by\n    rfl", "")
        self.assertEqual(read(self.PAIR), ["plusOne", "twice"])
        self.assertEqual(read(first, 1), ["plusOne", "twice"])
        # A refusal after the first declaration still names the author's own line.
        with self.assertRaisesRegex(ValueError, "line 6: 'axiom'"):
            read(first.replace("def twice", "axiom a : False\ndef twice"), 1)
        # Lean refuses a repeated symbol by itself, also when the text search is skipped.
        again = self.PAIR.replace("Demo.score", "Demo.bump")
        file.write_text("import Lean\nopen Lean\nopen scoped " + CERTIFY.replace(".", ".") + "\n" + again)
        with self.assertRaisesRegex(ValueError, "a second certify line for Demo.bump"):
            decision(self.lean("--run", str(ACCEPT), "syntax", str(file),
                               str(file.read_text().encode().index(b"abbrev U")), CERTIFY).stdout)

    def test_proof_cannot_hold_a_command(self):
        """What the tool adds is cut out where Lean ends the proof. A command behind it is not part of the cut."""
        file, first = self.dir / "read.lean", self.PAIR.replace(" by\n    rfl", "")
        source = author(first, self.NS, 1)[0]

        def check(changed):
            file.write_text(changed)
            reading = decision(self.lean("--run", str(ACCEPT), "syntax", str(file), str(user_text.begin(first.encode(), source.encode(), self.NS, 1)),
                                         CERTIFY).stdout)
            user_text.compiled(first.encode(), changed.encode(), self.NS, 1, reading["proofs"])
            return reading["proofs"]
        spans = check(source)
        self.assertEqual(len(spans), 2)
        for command in ("def h := 1", "open Nat", "set_option maxRecDepth 9", 'notation "q" => 1', "theorem h : True := trivial"):
            for n, (_, stop) in enumerate(spans):
                at = len(source.encode()[:stop].decode())
                with self.subTest(command=command, proof=n), self.assertRaisesRegex(
                        ValueError, "is not your file with the proofs added|is not allowed|author file line"):
                    check(source[:at] + "\n" + command + source[at:])

    def test_comment_behind_models(self):
        """R1's cases. Lean must end the proof before the comment, and each line must keep its number."""
        for one, two in ((" -- first", ""), ("-- first", ""), (" /- first -/", ""), ("", " -- last"), (" -- a", " -- b")):
            text = (HEAD + ONE + cert("plusOne").rstrip() + one + "\n" + TWO
                    + cert("plusTwo").replace("bump", "next").rstrip() + two + "\n")
            source = author(text, self.NS, 1)[0]
            with self.subTest(one=one, two=two):
                self.assertEqual(self.readings(text), ["plusOne", "plusTwo"])
                reading = decision(self.lean("--run", str(ACCEPT), "syntax", str(self.dir / "read.lean"), str(user_text.begin(
                    text.encode(), source.encode(), self.NS, 1)), CERTIFY).stdout)
                place = user_text.lines(text.encode(), source.encode(), self.NS, 1, reading["proofs"])
                for start in ("def plusOne", "def plusTwo", "  models plusOne", "  models plusTwo"):
                    row = next(i for i, line in enumerate(source.split("\n"), 1) if line.startswith(start))
                    self.assertEqual(place(row, 4), 1 + text[:text.index(start)].count("\n"), start)

    def test_file_for_pass_two(self):
        """The user gives this file back as their own. Lean must find the user's text and one proof in it."""
        text, file = HEAD + ONE + cert("plusOne").rstrip() + " -- the model\n", self.dir / "read.lean"

        def check(copy):
            file.write_text(copy)
            reading = decision(self.lean("--run", str(ACCEPT), "syntax", str(file),
                                         str(user_text.begin(text.encode(), copy.encode(), self.NS, 2)), CERTIFY).stdout)
            user_text.offered(text.encode(), copy.encode(), self.NS, reading["proofs"])
        for cases in ({}, {"bump": 1}):
            copy = user_text.HEAD.format(self.NS) + pass_two(text, self.NS, cases, "⊢ a = b\n    c")
            check(copy)
        for command in ("def h := 1", "open Nat", 'notation "q" => 1', "theorem h : True := trivial"):
            for changed in (copy.replace("\n  -- Prove", f"\n{command}\n  -- Prove"), copy + command + "\n",
                            copy.replace("\n  -- These", f"\n{command}\n  -- These")):
                with self.subTest(command=command), self.assertRaisesRegex(
                        ValueError, "contains more|your text unchanged|is not allowed|author file line"):
                    self.assertNotEqual(changed, copy)
                    check(changed)

    def test_generated_name_in_a_type(self):
        """A generated module can lead the author's text to a name of its own. The model then depends on it."""
        self.compile("Gen.Paths", PATHS.format(ns=self.NS))
        self.compile("Gen.Image", IMAGE.format(ns=self.NS) + f"abbrev {self.NS}.W := BitVec 64\n")
        self.compile("Author", rendered(HEAD + "def plusOne (x : W) : U := (x : BitVec 64) + 1\n" + cert("plusOne"), self.NS))
        self.compile("Gen.Cases", CASES.format(ns=self.NS))
        self.compile("Gen.Witnesses", WITNESSES.format(ns=self.NS))
        with self.assertRaisesRegex(ValueError, r"depends on .*W, which was generated from the program"):
            self.ask("bump", "plusOne", '["BoundShape.mk", false, 0, ["none"], 0, 0]', "scalarCase")

    def test_generated_modules_add_no_syntax(self):
        """The author's file imports them. Whatever changes how a text is read must refuse the run."""
        shape = '["BoundShape.mk", false, 0, ["none"], 0, 0]'

        def ask(paths="", image=""):
            for module, text, more in (("Gen.Paths", PATHS, paths), ("Gen.Image", IMAGE, image)):
                self.compile(module, text.format(ns=self.NS) + more)
            return self.ask("bump", "plusOne", shape, "scalarCase")
        swapped = "macro_rules | `($a:ident - $b:ident) => `(binop% HSub.hSub $b $a)\n"
        for name, text, extension in (
                ("macro", "open Lean in\n" + swapped, "macroAttribute"),
                ("notation", 'notation "four" => (4 : BitVec 64)\n', "arser"),
                ("scoped notation", 'namespace Demo\nscoped notation "four" => (4 : BitVec 64)\nend Demo\n', "arser"),
                ("infix", 'infixl:65 " +++ " => HAdd.hAdd\n', "arser"),
                ("syntax", 'syntax "four" : term\n', "arser"),
                ("elaborator", 'open Lean Elab in\nelab "four" : term => return mkNatLit 4\n', "arser"),
                ("instance", "instance (priority := 2000) swap : HSub (BitVec 64) (BitVec 64) (BitVec 64) := "
                             "⟨fun a b => BitVec.sub b a⟩\n", "instanceExtension"),
                ("named like Lean's", "instance (priority := 2000) Demo._sizeOf_inst : HSub (BitVec 64) (BitVec 64) "
                                      "(BitVec 64) := ⟨fun a b => BitVec.sub b a⟩\n", "instanceExtension"),
                ("coercion", "instance : Coe Nat (BitVec 64) := ⟨fun n => BitVec.ofNat 64 (n + 1)⟩\n",
                 "instanceExtension"),
                ("export", "def Other.f := 1\nexport Other (f)\n", "alias"),
                ("reducible", "set_option allowUnsafeReducibility true\nattribute [reducible] BitVec.sub\n",
                 "reducibilityExtra")):
            with self.subTest(name), self.assertRaisesRegex(
                    ValueError, rf"the generated module Image adds something to Lean.*{extension}.*fault of the tool"):
                ask(image=text)
        with self.assertRaisesRegex(ValueError, "the generated module Paths adds something to Lean.*macroAttribute"):
            ask(paths="open Lean in\n" + swapped)
        # A module with a notation of its own, which only the import would bring to the author's file.
        self.compile("Shout", 'notation "four" => (4 : BitVec 64)\n')
        for module, text in (("Gen.Paths", PATHS), ("Gen.Image", IMAGE)):
            for name in (f"{self.NS}.Shout", "Lean.Elab.Command"):
                self.compile("Gen.Paths", PATHS.format(ns=self.NS))
                self.compile("Gen.Image", IMAGE.format(ns=self.NS))
                self.compile(module, f"import {name}\n" + text.format(ns=self.NS))
                with self.subTest(module=module, name=name), self.assertRaisesRegex(
                        ValueError, rf"{module[4:]} imports a module that this tool does not allow there \({name}\).*fault of the tool"):
                    self.ask("bump", "plusOne", shape, "scalarCase")
        # A structure brings an instance that Lean writes itself. This is allowed, and a good certificate passes.
        self.compile("Gen.Paths", PATHS.format(ns=self.NS))
        self.compile("Gen.Image", IMAGE.format(ns=self.NS) + "structure Demo.Request where\n  low : BitVec 64\n")
        self.compile("Author", rendered(HEAD + ONE + cert("plusOne"), self.NS))
        self.compile("Gen.Cases", CASES.format(ns=self.NS))
        self.compile("Gen.Witnesses", WITNESSES.format(ns=self.NS))
        self.assertEqual(self.ask("bump", "plusOne", shape, "scalarCase")["theorems"][:1], ["Demo.bump.certified"])
        # An import that the module does not hand on, as in the files with `module` that the generator writes.
        # Lean writes more files for it, and they would not fit a later module of this name. So it comes last.
        self.compile("Gen.Paths", "module\npublic import Init\nimport Lean.Elab.Command\n@[expose] public section\n"
                     + PATHS.format(ns=self.NS))
        with self.assertRaisesRegex(ValueError, r"Paths imports a module that this tool does not allow there \(Lean"):
            self.ask("bump", "plusOne", shape, "scalarCase")


if __name__ == "__main__":
    unittest.main()
