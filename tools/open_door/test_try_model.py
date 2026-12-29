# SPDX-License-Identifier: Apache-2.0
"""Regression tests and reproducible trials with the five local examples."""
from pathlib import Path
import os
import shutil
import subprocess
import sys
import tempfile
import time
import unittest

from . import try_model as tm


MODELS = {
    "spans": """def model (m : Mem) (_n lo hi : BitVec 64) : BitVec 32 :=
  match m.a.head?, m.a.getLast? with
  | some x, some y => if lo.sle y && x.sle hi then 1 else 0
  | _, _ => 0""",
    "push": """def model (m : Mem) (v : BitVec 32) : Mem :=
  if m.r.next < m.r.cap then
    { r := { m.r with next := m.r.next + 1 }, d := m.d.set m.r.next.toNat v }
  else if m.r.lost == -1 then m else { m with r.lost := m.r.lost + 1 }""",
    "find": """def model (m : Mem) (_n : BitVec 64) (c : BitVec 32) : BitVec 64 :=
  match m.d.findIdx? (· == c.setWidth 8) with
  | some j => BitVec.ofNat 64 j
  | none => -1""",
    "mid": """def model (m : Mem) : BitVec 32 := (m.pair.a + m.pair.b) >>> 1""",
    "last_or_first": """def model (m : Mem) (_n : BitVec 64) : BitVec 32 :=
  m.a.getLast?.getD 0""",
}

WRONG = {
    "spans": """def model (m : Mem) (_n lo hi : BitVec 64) : BitVec 32 :=
  if m.a.any (fun x => lo.sle x && x.sle hi) then 1 else 0""",
    "push": MODELS["push"].replace("if m.r.lost == -1 then m else ", ""),
    "find": MODELS["find"].replace("=> -1", "=> _n"),
    "find.wide": MODELS["find"].replace("· == c.setWidth 8", "fun x => x.setWidth 32 == c"),
    "mid": """def model (m : Mem) : BitVec 32 :=
  BitVec.ofNat 32 ((m.pair.a.toNat + m.pair.b.toNat) / 2)""",
    "last_or_first": MODELS["last_or_first"],
}


def command(folder, elf, name, desc, model, calls=100, seed=1):
    (folder/"Model.lean").write_text(model)
    (folder/"trial.mem").write_text(desc)
    args = [sys.executable, "-B", "-m", "tools.open_door.try_model",
            "--elf", str(elf), "--function", name, "--memory", str(folder/"trial.mem"),
            "--model", str(folder/"Model.lean"), "--dir", str(folder),
            "--calls", str(calls), "--seed", str(seed)]
    return subprocess.run(args, capture_output=True, text=True)


def example(folder, own, elf, key, wrong, calls, seed):
    name = key.split(".")[0]
    desc = (own/(name+".mem")).read_text().strip()
    if name == "last_or_first" and not wrong:
        desc += " requires n ≠ 0"
    start = time.monotonic()
    run = command(folder, elf, name, desc, (WRONG if wrong else MODELS)[key], calls, seed)
    print(elf.name, key, "wrong" if wrong else "right", seed, run.returncode,
          round(time.monotonic()-start, 3), flush=True)
    print(run.stdout, run.stderr, sep="", end="", flush=True)
    return run.returncode == int(wrong)


# Include the length-17 mistake that earlier trials missed.
EXTRA = {
    "mid": MODELS["mid"].replace(") >>>", " + 1) >>>"),
    "push": MODELS["push"].replace("m.r.next.toNat v", "m.r.next.toNat 0"),
    "spans": MODELS["spans"].replace("lo.sle y", "lo.ult y"),
}
MISSED = MODELS["find"].replace("  match", "  if _n == 17 then 1234 else\n  match")

PAIR = """struct Pair size 8 align 4 [a : U32 @ 0, b : U32 @ 4]
memory (pair : roStruct Pair @ x0) returns U32 @ x0"""
ZERO = "def model (_m : Mem) : BitVec 32 := 0"

FIXTURE = r"""
.macro fn name
.text
.align 2
.global \name
.type \name,%function
\name:
.endm
.macro done name
ret
.size \name, .-\name
.endm
fn lost
ldp w1,w2,[x0]
cbnz w1,1f
cmp w2,#1
b.eq .
1: cmp w2,#100
cset w0,hi
done lost
fn uninit
sub sp,sp,#16
ldr w0,[sp,#12]
add sp,sp,#16
done uninit
fn stuck
b .
done stuck
fn crash
mov x0,#0
ldr w0,[x0]
done crash
fn lower
ldurb w0,[x0,#-1]
mov w0,#0
done lower
fn upper
ldrb w0,[x0,#8]
mov w0,#0
done upper
fn wrong_sp
add sp, sp, #16
mov w0,#0
done wrong_sp
fn wrong_x29
mov x29,#0
mov w0,#0
done wrong_x29
fn zero
mov w0,#0
done zero
fn main
mov w0,#0
done main
fn scribble
strb wzr,[x0,#3]
mov w0,#0
done scribble
fn change_ro
str wzr,[x0]
mov w0,#0
done change_ro
fn high
lsr x0,x1,#32
done high
fn unused
mov x0,x7
done unused
fn echo
done echo
fn setpos
ldr x1,[x0]
ldr w2,[x0,#16]
add x1,x1,x2,lsl #2
str x1,[x0,#8]
done setpos
fn fill
str w1,[x0]
str w1,[x0,#4]
done fill
fn touch
cbz x0,1f
ldr w1,[x0,#8]
add w1,w1,#1
str w1,[x0,#8]
1: mov w0,#0
done touch
fn size32
mov w0,w1
done size32
fn syscall
svc #0
done syscall
fn tls
mrs x0,tpidr_el0
done tls
"""


# Each trial runs a compiled function and the model.
@unittest.skipUnless(sys.platform == "linux" and os.uname().machine == "aarch64" and shutil.which("gcc"), "needs AArch64 Linux with gcc on the path")
@unittest.skipUnless(shutil.which("lean"), "needs Lean")  # exact: C-tests' SKIP_REASON
class NativeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory(dir=Path.cwd())
        cls.addClassCleanup(tmp.cleanup)
        cls.folder = Path(tmp.name)
        cls.elf = cls.folder/"fixture"
        src = cls.folder/"fixture.S"
        src.write_text(FIXTURE)
        subprocess.run(["gcc", "-static", "-o", cls.elf, src],
                       env=dict(os.environ, TMPDIR=str(cls.folder)), check=True)

    def expect(self, rc, msg, name="zero", desc=PAIR, model=ZERO, elf=None):
        p = command(self.folder, elf or self.elf, name, desc, model)
        text = p.stdout+p.stderr
        self.assertEqual(p.returncode, rc, text)
        self.assertIn(msg, text)
        self.assertNotIn("Traceback", text)
        return text

    def test_failures(self):
        self.expect(2, "No such file", elf=self.folder/"missing")
        self.expect(2, "Lean", model="noncomputable def model (_m : Mem) : BitVec 32 := Classical.choice (inferInstance : Nonempty (BitVec 32))")
        self.expect(1, "faulted", "crash")
        taken = self.expect(2, "Could not try: the name k is taken", desc="memory (k : U32 @ x0) returns U32 @ x0")
        self.assertNotIn("ERROR:", taken)
        self.expect(2, "met the conditions", desc=PAIR+" requires m.pair.a ≠ m.pair.a")
        self.expect(2, "svc", "syscall")
        self.expect(2, "tpidr_el0", "tls")

    def test_shrink_timeout(self):
        out = self.expect(1, "the program gave 1, the model gives 0", "lost")
        self.assertIn("pair.a = 0, pair.b = 4294967295", out)

    def test_shrink_deadline(self):
        from contextlib import redirect_stdout
        from io import StringIO
        from unittest.mock import patch

        # Interrupt the next shrink after one successful reduction.
        original = tm.Layout.shrink
        def interrupt(layout, sample):
            if sample.data["pair.a"] == 0:
                tm.signal.raise_signal(tm.signal.SIGALRM)
            yield from original(layout, sample)

        desc, model = self.folder/"trial.mem", self.folder/"Model.lean"
        desc.write_text(PAIR)
        model.write_text(ZERO)
        out = StringIO()
        with patch.object(tm.Layout, "shrink", interrupt), redirect_stdout(out):
            rc = tm.main(["--elf", str(self.elf), "--function", "lost", "--dir", str(self.folder),
                          "--model", str(model), "--memory", str(desc)])
        self.assertEqual(rc, 1)
        self.assertIn("pair.a = 0, pair.b = 4294967295", out.getvalue())
        self.assertIn("the program gave 1, the model gives 0", out.getvalue())

    def test_timeout(self):
        out = self.expect(1, "did not return in two seconds", "stuck")
        self.assertIn("pair.a = 0, pair.b = 0", out)

    def test_diagnostic(self):
        bad = "\n-- comment\n" + MODELS["mid"].replace(".b", ".c")
        out = self.expect(2, "Model.lean:3:", model=bad)
        self.assertIn("Invalid field `c`", out)
        self.assertNotIn("Trial.lean", out)

    def test_related(self):
        desc = PAIR.replace("returns", "(d : roArray U32 @ x1 length n) (n : U64 @ x2) "
                            "(limit : U32 @ x3) returns")
        desc += " requires m.pair.a < m.pair.b ∧ m.pair.b.toNat ≤ m.d.length ∧ limit.toNat ≤ m.d.length"
        model = "def model (_m : Mem) (_n : BitVec 64) (_limit : BitVec 32) : BitVec 32 := 0"
        self.expect(0, "100 calls", desc=desc, model=model)
        self.expect(2, "only 0 of 5000 candidates met the conditions",
                    desc=PAIR+" requires m.pair.a ≠ m.pair.a")

    def test_summary(self):
        desc = "memory (d : roArray U32 @ x0 length n) (n : U32 @ x1) returns U32 @ x0"
        model = "def model (_m : Mem) (n : BitVec 32) : BitVec 32 := n"
        out = self.expect(0, "100 calls", "size32", desc+" requires n ≤ 17", model)
        self.assertRegex(out, r"Greatest length: 17\. Rejected by requires: [1-9][0-9]*\.")
        self.assertNotIn("Every call gave the same", out)
        same = self.expect(0, "100 calls", "size32", desc+" requires n = 3", model.replace(":= n", ":= 3"))
        self.assertIn("Results: 3: 100\nEvery call gave the same result", same)

    def test_stack(self):
        self.expect(1, "the program gave 16843009, the model gives 0", "uninit")
        out = self.expect(1, "the program gave 33686018", "uninit", PAIR+" stack 16",
                          ZERO[:-1]+"16843009")
        self.assertIn("guard before", out)

    def test_boundaries(self):
        self.expect(1, "guard page before pair", "lower")
        self.expect(1, "guard page after pair", "upper")
        self.expect(1, "sp change", "wrong_sp")
        self.expect(1, "x29", "wrong_x29")
        self.expect(1, "pair.a", "change_ro")
        self.expect(1, "unnamed byte 3", "scribble", PAIR.replace("a : U32", "a : U8"))
        self.expect(1, "result", "unused")
        self.expect(1, "result", "high", PAIR.replace("returns", "(num : U32 @ x1) returns"),
                    "def model (_m : Mem) (_num : BitVec 32) : BitVec 32 := 0")

    def test_position(self):
        desc = """struct Row size 24 align 8 [base : U64 @ 0, pos : U64 @ 8, n : U32 @ 16]
memory (row : rwStruct Row @ x0) (d : roArray U32 @ row.base length row.n) returns void position row.pos in d requires (∀ j < m.row.n, j < m.row.n) ∧ m.row.pos ≤ m.d.length"""
        model = "def model (m : Mem) : After := ⟨{ m.row with pos := m.d.length }⟩"
        self.expect(0, "100 calls", "setpos", desc, model)
        self.expect(1, "row.pos", "setpos", desc, model.replace("m.d.length", "0"))

    def test_nullable(self):
        desc = """struct Row size 16 align 8 [base : U64 @ 0, n : I32 @ 8]
memory (row : rwStruct Row @ x0 or null) (d : roArray U8 @ row.base length 2 * row.n) returns U32 @ x0"""
        model = """def model (m : Mem) : BitVec 32 × After :=
  (0, ⟨m.row.map fun r => { r with n := r.n + 1 }⟩)"""
        out = self.expect(0, "100 calls", "touch", desc, model)
        self.assertNotIn("NULL: 0.", out)

    def test_address(self):
        self.expect(0, "100 calls", "echo",
                    PAIR.replace("returns U32", "(self : U64 @ x0) returns U64"),
                    "def model (_m : Mem) (self : BitVec 64) : BitVec 64 := self")

    def test_fill(self):
        self.expect(0, "100 calls", "fill",
                    PAIR.replace("roStruct", "outStruct").replace("returns U32 @ x0", "(v : U32 @ x1) returns void"),
                    "def model (_m : Mem) (v : BitVec 32) : Mem := ⟨⟨v,v⟩⟩")
        self.expect(0, "100 calls", "fill",
                    "memory (d : outArray U32 @ x0 length 2) (v : U32 @ x1) returns void",
                    "def model (_m : Mem) (v : BitVec 32) : Mem := ⟨[v,v]⟩")

    def test_signed(self):
        self.expect(0, "100 calls", "size32",
                    "memory (d : roArray I16 @ x0 length 2 * n) (n : I32 @ x1) returns I32 @ x0",
                    """def model (m : Mem) (n : BitVec 32) : BitVec 32 :=
  if m.d.length == 2 * n.toInt.toNat then n else n + 1""")


    def test_calls_and_tables(self):
        src = self.folder/"calls.c"
        src.write_text(r"""
struct Pair { unsigned a,b; };
__attribute__((visibility("hidden"))) const unsigned prices[] = {13, 21, 34, 55};
__attribute__((noinline,visibility("hidden"))) unsigned price(const struct Pair *p) { return prices[p->b & 3]; }
__attribute__((noinline,visibility("hidden"))) unsigned first(const struct Pair *p) { return p->a; }
unsigned both(const struct Pair *p) { return first(p) + p->b; }
unsigned total(const struct Pair *p) { return price(p) + p->a; }
unsigned tail(const struct Pair *p) { return first(p); }
unsigned pick(const struct Pair *p) { return prices[p->a & 3]; }
int main(void) { return 0; }
""")
        for flags in (["-static"], ["-pie"], ["-fPIC", "-shared"]):
            binary = self.folder/"calls"
            subprocess.run(["gcc", "-O2", *flags, "-o", binary, src],
                           env=dict(os.environ, TMPDIR=str(self.folder)), check=True)
            model = "def model (m : Mem) : BitVec 32 := "
            spec = PAIR+" stack 16 calls first"
            if flags != ["-static"]:
                spec += " anywhere"
            self.expect(0, "100 calls", "both", spec, model+"m.pair.a + m.pair.b", binary)
            if flags == ["-static"]:
                table = " constants prices : U32 length 4"
                self.expect(0, "100 calls", "pick", PAIR+table, model+"prices (m.pair.a.toNat % 4)", binary)
                self.expect(0, "100 calls", "total", PAIR+" stack 16 calls price"+table,
                            model+"prices (m.pair.b.toNat % 4) + m.pair.a", binary)
                self.expect(0, "100 calls", "tail", PAIR+" stack 0 calls first", model+"m.pair.a", binary)
                self.expect(2, "instruction", "both", PAIR, model+"m.pair.a", binary)


class SmallTests(unittest.TestCase):
    def sample(self, text=PAIR, i=1):
        layout = tm.Layout(tm.memory.read(text))
        sample = layout.make(i, tm.random.Random(42))
        call = layout.place(sample, [0x1000, 0x2000], 0)
        return layout, call

    def test_long_list_of_results(self):
        self.assertEqual(tm.results(tm.Counter({3: 5, 4: 1})), "3: 5, 4: 1")
        text = tm.results(tm.Counter({i: 100 - i for i in range(100)}))
        self.assertTrue(text.startswith("0: 100, 1: 99, ") and text.endswith("7: 93, and 92 other results"), text)

    def test_shapes_it_does_not_build(self):
        for text, what in (("memory (d : roArray U64 @ x0 endAt x1) returns void", "ends at a pointer"),
                           ("struct S size 16 align 16 [a : U64 @ 0]\nmemory (args : roStruct S @ sp) returns U64 @ x0", "arguments at `sp`"),
                           ("struct C size 8 align 8 [v : U64 @ 0]\nmemory (tab : roArray U64 @ x0 length 3) (idx : U64 @ x1) (cell : roStruct C @ tab[idx] or null) "
                            "returns U64 @ x0 requires idx.toNat < 3", "picked from a table"),
                           ("memory (d : roArray U64 @ x0 length 2) returns void variables ro n : U64", "variables of the program")):
            with self.subTest(what=what), self.assertRaisesRegex(ValueError, "cannot try .*" + what):
                tm.refuse(tm.memory.read(text))
        tm.refuse(tm.memory.read("memory (d : roArray U64 @ x0 length n) (n : U64 @ x1) returns void"))

    def test_width(self):
        layout, c = self.sample()
        regs = c.regs.copy()
        regs[0] = (5 << 32) | 11
        self.assertEqual(tm.compare(layout, c, (regs, c.raw), [1, 11]), 11)
        self.assertIsInstance(tm.compare(layout, c, (regs, c.raw), [1, 10]), tm.Difference)

    def test_abi(self):
        layout, c = self.sample()
        for j in range(8, 28):
            regs = c.regs.copy()
            regs[j] ^= 1
            diff = tm.compare(layout, c, (regs, c.raw), [1, regs[0] & 0xffffffff])
            self.assertIsInstance(diff, tm.Difference)
            self.assertEqual(diff.key, tm.KEPT[j-8])

    def test_named(self):
        layout, c = self.sample(PAIR.replace("roStruct", "rwStruct"))
        diff = tm.compare(layout, c, (c.regs, c.raw), [1, c.regs[0], 1, 0])
        self.assertIsInstance(diff, tm.Difference)
        self.assertEqual(diff.key, "pair.b")

    def test_padding(self):
        layout, c = self.sample(PAIR.replace("a : U32", "a : U8"))
        for i in (1,2,3):
            buf = bytearray(c.raw["pair"])
            buf[i] ^= 1
            diff = tm.compare(layout, c, (c.regs, {"pair": buf}), [1, c.regs[0]])
            self.assertIsInstance(diff, tm.Difference)

    def test_array(self):
        for mode in ("ro", "rw"):
            layout, c = self.sample(f"memory (d : {mode}Array U8 @ x0 length 2) returns U32 @ x0")
            answer = [1, c.regs[0]] + ([2, 1, 1] if mode == "rw" else [])
            diff = tm.compare(layout, c, (c.regs, {"d": b"\1\2"}), answer)
            self.assertIsInstance(diff, tm.Difference)
            self.assertEqual(diff.key, "d[1]")

    def test_length(self):
        layout, c = self.sample("memory (d : rwArray U8 @ x0 length 2) returns void")
        diff = tm.compare(layout, c, (c.regs, c.raw), [1, 3, 1, 1, 1])
        self.assertIsInstance(diff, tm.Difference)

    def test_edges(self):
        seen = {self.sample(PAIR, i)[1].data["pair.a"] for i in range(9)}
        self.assertEqual(seen, {0, 1, 2, 2**32-1, 2**32-2, 2**31, 2**31-1, 2**31-2, 2**31+1})

    def test_long_lengths(self):
        for size in (1, 2, 4, 8):
            desc = f"memory (d : roArray U{8*size} @ x0 length n) (n : U64 @ x1) returns U32 @ x0"
            layout = tm.Layout(tm.memory.read(desc))
            rng = tm.random.Random(9)
            lengths = [len(layout.make(i, rng).data["d"]) for i in range(1032)]
            for unit in (1, size):
                for edge in (16, 32, 64):
                    for delta in (-1, 0, 1):
                        self.assertIn(edge//unit+delta, lengths[:32])
            self.assertTrue(180 <= max(lengths) <= 200)
            self.assertTrue(140 < sum(n > 16 for n in lengths) < 270)

    def test_signed_length(self):
        desc = "memory (d : roArray U16 @ x0 length 2 * n) (n : I32 @ x1) returns U8 @ x0"
        layout, c = self.sample(desc, 3)
        self.assertEqual(c.data["d"], [])
        self.assertEqual(len(self.sample(desc, 2)[1].raw["d"]), 8)

    def test_garbage(self):
        layout, c = self.sample(PAIR.replace("returns", "(v : U32 @ x1) returns"))
        self.assertNotEqual(c.regs[1] >> 32, 0)
        self.assertNotEqual(c.regs[7], 0)
        self.assertEqual(c.regs[1] & 0xffffffff, 1)

    def test_position(self):
        layout, c = self.sample("""struct Row size 8 align 8 [pos : U64 @ 0]
memory (row : rwStruct Row @ x0) (d : roArray U16 @ x1 length 3) returns void position row.pos in d""", 2)
        self.assertEqual(int.from_bytes(c.raw["row"], "little"), c.regs[1]+6)
        diff = tm.compare(layout, c, (c.regs, c.raw), [1, 3 + 2**63])
        self.assertIsInstance(diff, tm.Difference)


MUTATIONS = [
    ("width", "got = regs[r] & mask(bits)", "got = regs[r]"),
    ("abi", "enumerate(KEPT, 8)", "enumerate(KEPT[:18], 8)"),
    ("named", "if got != want:", "if False:"),
    ("padding", "if before[tail:offset] != after[tail:offset]:", "if False:"),
    ("array", "if after != before:", "if t.writes and after != before:"),
    ("length", "if n != len(want):", "if False:"),
    ("edges", "return edges(b)[i]", "return 0"),
    ("signed_length", "if signed and i in", "if False and i in"),
    ("garbage", "(regs[reg] & ~mask(bits)) | data[key]", "data[key]"),
    ("position", "addresses[a] + v*self.by_name[a].size", "addresses[a] + v"),
]


def mutations():
    """Run one independent test per change, against an in-memory copy."""
    import types
    from unittest.mock import patch
    source = Path(tm.__file__).read_text()
    for name, old, new in MUTATIONS:
        if source.count(old) != 1:
            raise AssertionError(old)
        module = types.ModuleType(tm.__name__)
        module.__package__ = tm.__package__
        module.__file__ = tm.__file__
        with patch.dict(sys.modules, {tm.__name__: module}), patch.dict(globals(), tm=module):
            exec(compile(source.replace(old, new), tm.__file__, "exec"), vars(module))
            result = SmallTests("test_"+name).run()
            if result.errors or not result.failures:
                raise AssertionError((name, result.errors))
            print(name, "noticed")


def examples(own, binaries):
    with tempfile.TemporaryDirectory(dir=Path.cwd()) as tmp:
        folder = Path(tmp)
        ok = True
        for elf in binaries:
            for key in MODELS:
                ok &= example(folder, own, elf, key, False, 20000, 1)
            for key in WRONG:
                for seed in range(1, 11):
                    ok &= example(folder, own, elf, key, True, 20000, seed)
            for name, model in [*EXTRA.items(), ("find", MISSED)]:
                for seed in range(1, 11):
                    start = time.monotonic()
                    run = command(folder, elf, name, (own/(name+".mem")).read_text(), model, 20000, seed)
                    print(elf.name, name+".extra", "wrong", seed, run.returncode,
                          round(time.monotonic()-start, 3), flush=True)
                    print(run.stdout, run.stderr, sep="", end="", flush=True)
                    ok &= run.returncode == 1
                    if name == "find":
                        ok &= "n = 17," in run.stdout and "model gives 1234" in run.stdout
        if not ok:
            raise AssertionError("unexpected example outcome")


if __name__ == "__main__":
    if sys.argv[1:] == ["mutations"]:
        mutations()
    elif sys.argv[1:2] == ["examples"]:
        examples(Path(sys.argv[2]), list(map(Path, sys.argv[3:])))
    else:
        unittest.main()
