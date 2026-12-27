"""read_back plant tests.

`memory` emits a `read_back` theorem per function: reading each written region back (`Of`) is
the exact inverse of writing it (`Cells`). read_back is a second guard against a fault of our own
generator (a lossy `Of`/`Cells`); it is not a trick an author can reach. These tests pin that the
guard really bites: an honest description compiles, and two generator-shaped faults each fail AT
the read_back theorem (not earlier, for another reason):
  * a lossy field  - `Of` reads the position back with the wrong divisor, so it is not the inverse
    of `Cells`;
  * another model  - read_back reconstructs from a second model while claiming equality to M'.

The tests compile Lean against a built library. In the ordinary C-tests gate the RB_ variables
below are unset, so this file SKIPS with the reason "needs Lean", like the other Lean tests, and
the gate stays green. The big run sets the variables and must count a skip of this file as red, so
a misconfigured big run cannot pass it silently. The variables:
  RB_ELF        a program whose listing the generator reads (default: a log_reset elf)
  RB_MEM        its memory description
  RB_FUNC       the function (default log_reset)
  RB_LEAN       the lean binary
  RB_LEAN_PATH  LEAN_PATH for the library and packages
"""
import os, re, subprocess, tempfile, pathlib, shutil, unittest

ELF  = os.environ.get("RB_ELF")
MEM  = os.environ.get("RB_MEM")
FUNC = os.environ.get("RB_FUNC", "log_reset")
LEAN = os.environ.get("RB_LEAN")
LPATH = os.environ.get("RB_LEAN_PATH")
HERE = pathlib.Path(__file__).resolve().parents[2]   # repo root (tools/open_door/..)


@unittest.skipUnless(ELF and MEM and LEAN and LPATH, "needs Lean")  # exact: C-tests' SKIP_REASON
class ReadBackPlants(unittest.TestCase):
    # In the C-tests gate the RB_ variables are unset, so this file SKIPS with the reason above,
    # like the other tests that need Lean. The big run sets them and must count a skip of this
    # file as red, so a misconfigured big run cannot pass it silently.
    @classmethod
    def setUpClass(cls):
        cls.tmp = pathlib.Path(tempfile.mkdtemp(prefix="rb_plants_"))
        env = dict(os.environ, PYTHONPATH="tools:.", PYTHONDONTWRITEBYTECODE="1")
        def tool(name, *extra):
            subprocess.run(["python3", "-B", "-m", f"tools.open_door.{name}",
                            "--elf", ELF, "--function", FUNC, "--out", str(cls.tmp), *extra],
                           check=True, cwd=HERE, env=env)
        tool("listing"); tool("paths"); tool("memory", "--memory", MEM)
        cls.mem = cls.tmp / "OpenDoor" / FUNC / "Memory.lean"
        cls.honest = cls.mem.read_text()
        lines = cls.honest.splitlines()
        cls.rb_line = next(i for i, l in enumerate(lines, 1) if l.startswith("theorem read_back"))
        # the theorem ends just before the next top-level declaration or section
        starts = ("theorem ", "def ", "abbrev ", "structure ", "inductive ", "/-!", "end ", "namespace ")
        after = [i for i, l in enumerate(lines, 1) if i > cls.rb_line and l.startswith(starts)]
        cls.rb_end = (after[0] - 1) if after else len(lines)
        # the listing and Paths are read_back's dependencies: build them once
        for module in (FUNC, f"{FUNC}/Paths"):
            r = cls._compile(module)
            assert r.returncode == 0, f"dependency {module} did not build:\n{r.stdout}{r.stderr}"

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.tmp, ignore_errors=True)

    @classmethod
    def _compile(cls, module):
        src = cls.tmp / "OpenDoor" / f"{module}.lean"
        return subprocess.run(
            [LEAN, "-j1", "-o", str(cls.tmp / "OpenDoor" / f"{module}.olean"), str(src)],
            cwd=cls.tmp, capture_output=True, text=True,
            env=dict(os.environ, LEAN_PATH=f"{LPATH}:{cls.tmp}", LEAN_NUM_THREADS="1"))

    def _compile_memory(self, text):
        self.mem.write_text(text)
        for suf in (".olean", ".ilean"):
            (self.tmp / "OpenDoor" / FUNC / f"Memory{suf}").unlink(missing_ok=True)
        return self._compile(f"{FUNC}/Memory")

    def _first_error_line(self, out):
        m = re.search(r"Memory\.lean:(\d+):\d+: error", out)
        return int(m.group(1)) if m else None

    def test_honest_compiles(self):
        r = self._compile_memory(self.honest)
        self.assertEqual(r.returncode, 0, f"honest read_back must compile:\n{r.stdout}{r.stderr}")

    def test_lossy_field_fails_at_read_back(self):
        # Of reads the position back with /16 while Cells wrote it with *8: no longer the inverse.
        bad = self.honest.replace(".toNat / 8", ".toNat / 16", 1)
        self.assertNotEqual(bad, self.honest, "could not plant the lossy divisor")
        r = self._compile_memory(bad)
        self.assertNotEqual(r.returncode, 0, "a lossy Of must not compile")
        line = self._first_error_line(r.stdout + r.stderr)
        self.assertIsNotNone(line, f"expected a Memory.lean error:\n{r.stdout}{r.stderr}")
        self.assertTrue(self.rb_line <= line <= self.rb_end,
                        f"the lossy field must fail INSIDE read_back ({self.rb_line}..{self.rb_end}), got {line}")

    def test_other_model_fails_at_read_back(self):
        # read_back reconstructs from model2 while the claim is about M' (model): must not hold.
        bad = self.honest.replace(" (w : Within model) {E : Env}",
                                  " {model2 : Mem \u2192 After} (w : Within model) {E : Env}", 1)
        bad2 = re.sub(r"\(([a-z]+)Cells \(dStart s x\) r\.([a-z]+)\) = r\.\2",
                      r"(\1Cells (dStart s x) (model2 (view s x ys)).\2) = r.\2", bad, count=1)
        self.assertNotEqual(bad2, self.honest, "could not plant the other-model reconstruction")
        self.assertNotEqual(bad2, bad, "could not rewrite the read_back claim to model2")
        r = self._compile_memory(bad2)
        self.assertNotEqual(r.returncode, 0, "reconstructing from another model must not compile")
        line = self._first_error_line(r.stdout + r.stderr)
        self.assertIsNotNone(line, f"expected a Memory.lean error:\n{r.stdout}{r.stderr}")
        self.assertTrue(self.rb_line <= line <= self.rb_end,
                        f"the other model must fail INSIDE read_back ({self.rb_line}..{self.rb_end}), got {line}")


MANUAL = HERE / "docs" / "by-hand" / "memory.md"

# The example model of the manual (the log_add shape), so that memory.py writes exactly the
# structs the manual's lines name: Mem { l : Log { full, cap }, c : Option Count, d : List (BitVec 64) }.
_MODEL_DESC = (
    "struct Log size 16 align 8 [full : U64 @ 0, cap : U32 @ 8]\n"
    "struct Count size 8 align 8 [n : U64 @ 0]\n"
    "memory (l : rwStruct Log @ x0) (c : rwStruct Count @ l.full or null) "
    "(d : rwArray U64 @ x1 length l.cap) returns void requires m.l.cap \u2260 0#32\n"
)


@unittest.skipUnless(LEAN, "needs Lean")   # exact: C-tests' SKIP_REASON; needs only the Lean binary
class ManualRequiresInLean(unittest.TestCase):
    """Every `requires` example line of the manual, once through real Lean (way (a), ct2's replica).

    One self-contained file per line: the model's structs exactly as `memory` writes them, then the
    line as `example (m : Mem) : Prop := (let m := m; LINE)` -- the `let` is how `memory` itself
    frames a condition. No imports, no library, no ELF: only RB_LEAN. One file per line so that one
    refusal cannot hide another. A planted line Lean refuses (`m.d[0] = 0`, an index with no bound)
    must turn the test red.
    """
    @classmethod
    def setUpClass(cls):
        import sys
        if str(HERE) not in sys.path:
            sys.path.insert(0, str(HERE))
        from tools.open_door import memory
        text = memory.Writer("x", memory.read(_MODEL_DESC), _MODEL_DESC, "R").text()
        lines = text.splitlines()
        a = next(i for i, l in enumerate(lines) if "## 1. The memory in values" in l)
        b = next(i for i, l in enumerate(lines) if "## 2. The claim" in l)
        cls.model = "\n".join(lines[a + 1:b]).strip()
        man = MANUAL.read_text()
        cls.spans = [s[len("requires "):] for s in re.findall(r"`([^`]*)`", man)
                     if s.startswith("requires ")]
        cls.tmp = pathlib.Path(tempfile.mkdtemp(prefix="rb_manual_"))

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.tmp, ignore_errors=True)

    def _check(self, expr):
        f = self.tmp / "t.lean"
        f.write_text(f"{self.model}\n\nexample (m : Mem) : Prop := (let m := m; {expr})\n")
        return subprocess.run([LEAN, "-j1", str(f)], capture_output=True, text=True,
                              env=dict(os.environ, LEAN_NUM_THREADS="1"))

    def test_manual_requires_lines_compile(self):
        self.assertTrue(self.spans, "no requires line found in the manual")
        self.assertIn("m.l.cap \u2260 0#32", self.spans)
        for expr in self.spans:
            r = self._check(expr)
            self.assertEqual(r.returncode, 0,
                             f"manual requires line must typecheck in Lean: {expr}\n{r.stdout}{r.stderr}")

    def test_planted_bad_line_turns_red(self):
        r = self._check("m.d[0] = 0")
        self.assertNotEqual(r.returncode, 0,
                            "an index past the list (m.d[0]) must not compile -- the guard is dead otherwise")


class ManualAndModelWithoutLean(unittest.TestCase):
    """Pure-Python checks that run in EVERY C-tests gate (no Lean), so this file is never
    wholly skipped: the manual's `requires` lines are found, `memory` writes the model the
    manual names, and a change to the description changes what is written."""

    @staticmethod
    def _write(desc):
        import sys
        if str(HERE) not in sys.path:
            sys.path.insert(0, str(HERE))
        from tools.open_door import memory
        return memory.Writer("x", memory.read(desc), desc, "R").text()

    def test_manual_requires_lines_are_found(self):
        spans = [s[len("requires "):] for s in re.findall(r"`([^`]*)`", MANUAL.read_text())
                 if s.startswith("requires ")]
        self.assertTrue(spans, "no requires line found in the manual")
        self.assertIn("m.l.cap \u2260 0#32", spans)

    def test_memory_writes_the_model(self):
        text = self._write(_MODEL_DESC)
        self.assertIn("## 1. The memory in values", text)
        for marker in ("Log", "Count", "Mem"):
            self.assertIn(marker, text)

    def test_a_change_to_the_description_changes_the_text(self):
        text = self._write(_MODEL_DESC)
        other = _MODEL_DESC.replace("m.l.cap \u2260 0#32", "m.l.full \u2260 0#64")
        self.assertNotEqual(_MODEL_DESC, other, "could not plant the changed requires")
        def body(s):     # Memory.lean repeats the description in its head, so the whole texts always differ
            return s.split("-/", 1)[1]
        self.assertNotEqual(body(self._write(other)), body(text), "a changed description must change the text")


if __name__ == "__main__":
    unittest.main()
