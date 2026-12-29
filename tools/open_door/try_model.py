# SPDX-License-Identifier: Apache-2.0
"""Try a Lean model against a trusted local AArch64 function. This is no proof."""
import argparse
from collections import Counter
from contextlib import ExitStack
from dataclasses import dataclass
import os
from pathlib import Path
import random
import re
import signal
import struct
import subprocess
import sys
import tempfile

from . import listing, memory


# Lean's plain BitVec quantifier enumerates the entire type even for ∀ j < n.
# For a named bound use its unsigned count, restoring the original type in the body.
BOUNDED = """
private class TrialRange (α : Type) where
  size : α → Nat
  item : α → Nat → α

private instance : TrialRange Nat := ⟨id, fun _ => id⟩
private instance {n : Nat} : TrialRange (BitVec n) := ⟨BitVec.toNat, fun _ => BitVec.ofNat n⟩

local macro:lead "trialAll " x:ident " < " n:term ", " p:term : term =>
  `(let bound := $n
    ∀ j < TrialRange.size bound, let $x := TrialRange.item bound j; $p)
local macro:lead "trialExists " x:ident " < " n:term ", " p:term : term =>
  `(let bound := $n
    ∃ j < TrialRange.size bound, let $x := TrialRange.item bound j; $p)
"""


# Rewriting ∀ and ∃ in requires works on text. A stray match affects only the trial, never a proof.
def condition(text):
    def binder(match):
        return "trialAll " if match[1] == "∀" else "trialExists "
    return re.sub(r"([∀∃]) (?=[A-Za-z_][\w']* < [A-Za-z_][\w'.]*,)", binder, text)


def lean_source(m, source, model, tables):
    """Reuse the declarations and exact function type supplied by memory."""
    writer = memory.Writer("Trial", m, source, False)
    writer.values()
    lines = list(writer.out)
    writer.bytes = tables
    writer.claim()
    for t in m.constants:
        raw = tables[t.name][1]
        values = [str(i) for i, in struct.iter_unpack("<"+FORMAT[t.size], raw)]
        lines.append(f"private def trialData_{t.name} : Array Nat := #[{', '.join(values)}]")
        lines.append(f"def {t.name} (i : Nat) : BitVec {8*t.size} := "
                     f"BitVec.ofNat {8*t.size} (trialData_{t.name}[i]?.getD 0)")
    # Model.lean is a fragment in the same scope as the generated types.
    if m.requires and condition(m.requires) != m.requires:
        lines.append(BOUNDED)
    offset = sum(1 + line.count("\n") for line in lines)
    lines.extend([model, "", f"private def trialFunction : {writer.model} := model",
                  "", "private def trialStep (trialInput : List Nat) : List Nat := Id.run do",
                  "  let mut trialRest := trialInput"])

    def take(n):
        lines.append(f"  let trialPart{n} := trialRest.headD 0")
        lines.append("  trialRest := trialRest.drop 1")
        return f"trialPart{n}"

    args = []
    for j, (name, bits, _) in enumerate(m.numbers):
        item = take(f"N{j}")
        args.append(name)
        lines.append(f"  let {name} := BitVec.ofNat {bits} {item}")
    fields = []
    for j, t in enumerate(writer.all):
        if t.struct:
            present = take(f"P{j}") if t.null else None
            parts = []
            for k, (f, b, _) in enumerate(t.struct.fields):
                item = take(f"S{j}_{k}")
                parts.append(item if (t.name, f) in m.position else f"BitVec.ofNat {8*b} {item}")
            expr = "⟨" + ", ".join(parts) + "⟩"
            if present:
                expr = f"if {present} == 0 then none else some {expr}"
        else:
            size = take(f"A{j}")
            lines.append(f"  let trialList{j} := (trialRest.take {size}).map (BitVec.ofNat {8*t.size})")
            lines.append(f"  trialRest := trialRest.drop {size}")
            expr = f"trialList{j}"
        fields.append(f"{t.name} := {expr}")
    lines.append("  let m : Mem := { " + ", ".join(fields) + " }")
    if m.requires:
        lines.append(f"  if !(decide ({condition(m.requires)})) then return []")
    lines.append("  let trialResult := trialFunction m " + " ".join(args))
    both = writer.kind != "none" and m.returns
    value = "trialResult.1" if both else "trialResult"
    after = "trialResult.2" if both else "trialResult"
    output = [f"[1, {value}.toNat]" if m.returns else "[1]"]
    for t in writer.all:
        if not t.writes:
            continue
        field = f"{after}.{t.name}"
        if not t.struct:
            output.append(f"({field}.length :: {field}.map BitVec.toNat)")
            continue
        base = "trialSome" if t.null else field
        nums = [f"{base}.{memory.name(f)}" + ("" if (t.name, f) in m.position else ".toNat")
                for f, *_ in t.struct.fields]
        if t.null:
            output.append(f"(match {field} with | none => [0] | some trialSome => [1, {', '.join(nums)}])")
        else:
            output.append("[" + ", ".join(nums) + "]")
    lines.append("  return " + " ++ ".join(output))
    lines.append("""
def main : IO Unit := do
  let src ← IO.getStdin
  let dst ← IO.getStdout
  dst.putStrLn "ready"
  dst.flush
  repeat
    let line ← src.getLine
    if line.isEmpty then break
    let input := (line.trimAscii.toString.splitOn " ").map (·.toNat!)
    let output := trialStep input
    dst.putStrLn ("=" ++ String.intercalate " " (output.map toString))
    dst.flush
""")
    return "\n".join(lines), offset, model.count("\n") + 1


def stop_process(p):
    if p.poll() is None:
        p.kill()
    p.wait()
    p.stdin.close()
    p.stdout.close()


class Lean:
    def __init__(self, stack, folder, env, code, offset, height, model_name):
        path = folder / "Trial.lean"
        path.write_text(code)
        command = [env.get("LEAN", "lean"), "-j1", "--run", str(path)]
        self.p = subprocess.Popen(command, env=env, cwd=folder, stdin=-1, stdout=-1, stderr=subprocess.STDOUT)
        stack.callback(stop_process, self.p)
        while True:
            line = self.p.stdout.readline()
            if not line:
                raise ValueError("Lean could not compute model or requires")
            if line == b"ready\n":
                break
            text = line.decode(errors="replace").strip()
            if re.search(r"\berror(?:\([^)]+\))?:", text) or "uses `sorry`" in text:
                match = re.search(r"Trial\.lean:(\d+):(.*)", text)
                if match:
                    row = int(match[1]) - offset
                    if 1 <= row <= height:
                        text = f"{model_name}:{row}:{match[2]}"
                raise ValueError(f"Lean: {text}")

    def evaluate(self, inputs):
        self.p.stdin.write((" ".join(map(str, inputs)) + "\n").encode())
        self.p.stdin.flush()
        line = self.p.stdout.readline()
        if not line.startswith(b"="):
            raise ValueError("Lean could not compute model or requires")
        return list(map(int, line[1:].split()))


def mask(bits):
    return (1 << bits) - 1


def edges(bits):
    sign = 1 << (bits - 1)
    return (0, 1, mask(bits), sign, sign-1, sign+1, sign-2, mask(bits)-1, 2)


def number(value, bits, signed):
    return value - (1 << bits) if signed and value >> (bits-1) else value


def field_key(t, f):
    return t.name + "." + f


def length_spec(t):
    if len(t.length) == 1:
        return None, t.length[0], False
    if t.length[0] == "x":
        _, _, name, k, _, signed = t.length
    else:
        k, obj, field, signed = t.length
        name = obj + "." + field
    return name, k, signed


@dataclass
class Sample:
    data: dict
    nulls: set
    garbage: list


class Layout:
    def __init__(self, m):
        self.m = m
        self.areas = m.structs + m.arrays
        # A sample stores lengths and indices, never process addresses. Place
        # the sample again whenever a guard moves or a crashed helper restarts.
        self.by_name = {t.name: t for t in self.areas}
        self.pointers = {".".join(t.of): t.name for t in self.areas if t.of}
        self.regs = {t.reg: t.name for t in self.areas if t.reg is not None}
        self.positions = {".".join(key): a for key, a in m.position.items()}
        self.bits = {n: b for n, b, r in m.numbers if r not in self.regs}
        self.counts = {}
        self.maxima = {}
        self.boundaries = {}
        if len(self.areas) > 256:
            raise ValueError("more than 256 memory areas")
        for t in m.structs:
            if t.struct.size > ROOM or PAGE % t.struct.align:
                raise ValueError(f"{t.name} exceeds the area size or page alignment")
            for f, b, _ in t.struct.fields:
                key = field_key(t, f)
                if key not in self.pointers and key not in self.positions:
                    self.bits[key] = 8*b
        for t in m.arrays:
            key, factor, signed = length_spec(t)
            if factor*t.size > ROOM:
                raise ValueError(f"{t.name} needs more than {ROOM} bytes")
            if key:
                self.counts[key] = signed
                self.maxima[key] = min(self.maxima.get(key, ROOM), ROOM//(factor*t.size),
                                       mask(self.bits[key] - int(signed)))
                # Include adjacent representable counts in both units, even
                # when several arrays with different strides use one count.
                targets = self.boundaries.setdefault(key, [])
                for unit in (factor, factor*t.size):
                    for edge in ((16, 32, 64) if unit == factor else (64, 32, 16)):
                        for count in range(edge//unit-1, edge//unit+2):
                            if count >= 0 and count not in targets:
                                targets.append(count)
        for key, targets in self.boundaries.items():
            self.boundaries[key] = [x for x in targets if x <= self.maxima[key]]
        self.random_start = 16 + max(map(len, self.boundaries.values()), default=0)
        self.ordinary = [k for k in self.bits if k not in self.counts]

    def length(self, t, data, nulls):
        if t.of and t.of[0] in nulls:
            return 0
        key, k, signed = length_spec(t)
        return k * max(0, number(data[key], self.bits[key], signed)) if key else k

    def make(self, i, rng):
        def pick(b):
            if i < 9:
                return edges(b)[i]
            if i < 16:
                return 1
            return rng.choice(edges(b)) if rng.randrange(3) == 0 else rng.getrandbits(b)

        nulls = set()
        for j, t in enumerate(self.m.structs):
            if t.null:
                missing = (i < 16 and i in (0, 10+j)) or (
                    i >= self.random_start and rng.randrange(4) == 0)
                if missing or (t.of and t.of[0] in nulls):
                    nulls.add(t.name)
        data = {k: pick(b) for k, b in self.bits.items()}
        for key, signed in self.counts.items():
            b = self.bits[key]
            cap = self.maxima[key]
            if 16 <= i < self.random_start:
                targets = self.boundaries[key]
                data[key] = targets[(i-16) % len(targets)]
            elif signed and i in (3, 5, 7, 15):
                data[key] = edges(b)[2 if i == 15 else i]
            elif i >= self.random_start and (i-self.random_start) % 4 == 0:
                # Bias toward shorter arrays while keeping the whole range.
                data[key] = round(min(cap, 200) * rng.random()**2)
            elif signed and i >= 16 and not rng.randrange(10):
                data[key] = rng.getrandbits(b) | (1 << (b-1))
            else:
                n = (0, 1, 2, 3, 4, 5, 6, 7, 8, 2, 2, 2, 3, 2, 1, 0)[i] if i < 16 else rng.randrange(17)
                data[key] = min(n, cap)
        for t in self.m.arrays:
            n = self.length(t, data, nulls)
            b = 8*t.size
            if i < 16:
                values = [pick(b)] * n
            else:
                limits = edges(b)
                values = [rng.choice(limits) if rng.random() < 1/3 else rng.getrandbits(b)
                          for _ in range(n)]
            data[t.name] = values
            if not n:
                continue
            # Straddle 1, match 1 at the ends, then match only its low bits.
            if i in (9, 10, 11, 12):
                values[:] = [0]*n
                values[0 if i in (10, 12) else -1] = 2 if i == 9 else 1
                if i == 12:
                    for key in self.ordinary:
                        if self.bits[key] > b:
                            data[key] = (1 << b) + 1
            elif i in (13,14) or i >= 16 and self.ordinary and not rng.randrange(4):
                for key in self.ordinary if i < 16 else [rng.choice(self.ordinary)]:
                    data[key] = (n if i == 13 else n-1 if i == 14 else rng.choice(
                        [0, n-1, n, values[0], values[-1]])) & mask(self.bits[key])
        if i >= 16 and self.ordinary and self.m.arrays and rng.randrange(2) == 0:
            n = len(data[rng.choice(self.m.arrays).name])
            for key in self.ordinary:
                data[key] = rng.randint(0, min(n+1, mask(self.bits[key])))
        for key, a in self.positions.items():
            n = len(data[a])
            data[key] = (0, max(0,n-1), n)[i % 3] if i < 16 else rng.randrange(n+1)
        return Sample(data, nulls, [rng.getrandbits(64) for _ in range(27)] + [0])

    def shrink(self, sample):
        # Each accepted move restarts the search. Never change pointer addresses by hand.
        data, nulls = sample.data, sample.nulls
        for t in self.m.structs:
            if t.null and t.name not in nulls:
                missing = nulls | {t.name}
                for u in self.m.structs:
                    if u.of and u.of[0] in missing:
                        missing.add(u.name)
                yield self.resize(sample, data.copy(), missing)
        # A search value and a matching element may have to shrink together.
        for t in self.m.arrays:
            xs = data[t.name]
            modulus = 1 << (8*t.size)
            for key in self.ordinary:
                v = data[key]
                low = v % modulus
                if low and low in xs:
                    match = [0 if x == low else x for x in xs]
                    yield Sample({**data, key: v-low, t.name: match}, nulls, sample.garbage)
        for key in [*self.counts, *self.positions, *self.ordinary]:
            old = data[key]
            for v in smaller(old):
                yield self.resize(sample, {**data, key: v}, nulls)
        for t in self.m.arrays:
            xs = data[t.name]
            for j, x in enumerate(xs):
                for v in smaller(x):
                    yield Sample({**data, t.name: xs[:j]+[v]+xs[j+1:]}, nulls, sample.garbage)

    def resize(self, sample, data, nulls):
        for t in self.m.arrays:
            n = self.length(t, data, nulls)
            if n > len(data[t.name]):
                return None
            data[t.name] = data[t.name][:n]
        for key, a in self.positions.items():
            data[key] = min(data[key], len(data[a]))
        return Sample(data, nulls, sample.garbage)

    def place(self, sample, starts, side):
        data = sample.data.copy()
        sizes = {}
        addresses = {}
        for t, addr in zip(self.areas, starts):
            n = (0 if t.name in sample.nulls else t.struct.size) if t.struct else t.size*len(data[t.name])
            sizes[t.name] = n
            addresses[t.name] = 0 if t.name in sample.nulls else addr + (0 if side else ROOM-n)
        regs = sample.garbage.copy()
        for reg, a in self.regs.items():
            regs[reg] = addresses[a]
        inputs = []
        for key, bits, reg in self.m.numbers:
            if reg in self.regs:
                data[key] = regs[reg]
            else:
                regs[reg] = (regs[reg] & ~mask(bits)) | data[key]
            inputs.append(data[key])
        raw = {}
        for t in self.m.structs:
            present = t.name not in sample.nulls
            if t.null:
                inputs.append(int(present))
            buf = bytearray([regs[8] & 255])*sizes[t.name]
            for f, b, offset in t.struct.fields:
                key = field_key(t, f)
                if key in self.pointers:
                    data[key] = addresses[self.pointers[key]]
                v = data[key]
                inputs.append(v)
                if key in self.positions:
                    a = self.positions[key]
                    v = addresses[a] + v*self.by_name[a].size
                if present:
                    buf[offset:offset+b] = v.to_bytes(b, "little")
            raw[t.name] = bytes(buf)
        for t in self.m.arrays:
            xs = data[t.name]
            inputs.append(len(xs))
            inputs.extend(xs)
            raw[t.name] = pack_array(t, xs)
        return Call(regs, raw, inputs, addresses, data, sample.nulls, side)


def smaller(x):
    return sorted({v for v in (0, 1, 2, x//2, x & (x-1), x & -x) if v < x})


def pack_array(t, xs):
    return struct.pack(f"<{len(xs)}{FORMAT[t.size]}", *xs)


FORMAT = {1: "B", 2: "H", 4: "I", 8: "Q"}
PAGE = os.sysconf("SC_PAGE_SIZE")
ROOM = max(65536, PAGE)


@dataclass
class Call:
    regs: list
    raw: dict
    inputs: list
    addresses: dict
    data: dict
    nulls: set
    side: int


def read_tables(data, tables, code):
    if not tables:
        return {}
    if listing.shifted.movable(data):
        raise ValueError("constants in a file loaded at any address")
    if sum(t.count*t.size for t in tables) > 16384:
        raise ValueError("constants exceed 16384 bytes")
    file = listing.constants.opened(data)
    wanted = []
    for t in tables:
        size = t.count*t.size
        if isinstance(t.source, int):
            addr = t.source
        else:
            addr, actual = listing.constants.symbol(file, t.source)
            if actual != size:
                raise ValueError(f"{t.name} has {actual} bytes in the file, expected {size}")
        wanted.append((t.name, addr, size))
    contents = listing.constants.read(data, wanted, code)
    return {item.name: (item.at, item.raw) for item in contents}


def inspect_function(function, at, words, entries, ranges):
    rows, _ = listing.rows_of(function, words)
    calls = set()
    relative = False
    for i, (word, row) in enumerate(zip(words, rows)):
        prefix = f"{function} instruction {i} ({word:#010x})"
        if word & 0xffe0001f == 0xd4000001:
            raise ValueError(f"{prefix} is a system call (svc)")
        if word & 0xffdfffe0 == 0xd51bd040:
            raise ValueError(f"{prefix} uses tpidr_el0")
        if row is None:
            raise ValueError(f"{prefix} is unknown to listing")
        entry = listing.entry_of(row)
        if entry and entry.mode == "system":
            raise ValueError(f"{prefix} is a system instruction ({row.tag})")
        if row.tag == "ret" and row.fields == (30,):
            continue
        if word & 0x3b000000 == 0x18000000:
            raise ValueError(f"{prefix} uses a literal load")
        if word & 0x1f000000 == 0x10000000:
            if not ranges:
                raise ValueError(f"{prefix} uses {row.tag} without constants")
            relative = True
        outside = any(j < 0 or j >= len(rows) for j in row.targets)
        if row.tag == "bl" or row.tag == "jump" and outside:
            target = at + 4*row.targets[0]
            if target not in entries or target == at:
                raise ValueError(f"{prefix} reaches a stub, recursion or undeclared function at {target:#x}")
            if row.tag == "bl" and i+1 >= len(rows):
                raise ValueError(f"{prefix} has no return site")
            calls.add(entries[target])
        elif row.flow not in ("next", "branch", "jump") or not row.targets or outside:
            raise ValueError(f"{prefix} is an unsupported call or jump ({row.tag})")
    if relative:
        if calls:
            raise ValueError(f"{function} both calls another function and addresses a table")
        listing.shifted.alone(function, words, at, ranges)
    return calls


def program(path, function, m):
    data = path.read_bytes()
    if function in m.calls:
        raise ValueError("recursive calls")
    names = [function, *m.calls]
    functions = {}
    for name in names:
        _, at, words, _ = listing.read(path, name)
        functions[name] = at, words
    spans = sorted((at, at+4*len(words), name) for name, (at, words) in functions.items())
    for (_, end, a), (start, _, b) in zip(spans, spans[1:]):
        if start < end:
            raise ValueError(f"{a} and {b} overlap")
    code = [(name, at, len(words)) for name, (at, words) in functions.items()]
    tables = read_tables(data, m.constants, code)
    ranges = [(a, len(raw)) for a, raw in tables.values()]
    entries = {at: name for name, (at, _) in functions.items()}
    graph = {name: inspect_function(name, at, words, entries, ranges)
             for name, (at, words) in functions.items()}
    seen = set()

    def visit(name, parents):
        if name in parents:
            raise ValueError(f"recursive call to {name}")
        if name not in seen:
            seen.add(name)
            for child in graph[name]:
                visit(child, parents | {name})

    visit(function, set())
    if seen != set(names):
        raise ValueError("unreached calls: " + ", ".join(sorted(set(names)-seen)))
    off, = struct.unpack_from("<Q", data, 32)
    stride, count = struct.unpack_from("<HH", data, 54)
    interp = any(struct.unpack_from("<I", data, off+i*stride)[0] == 3 for i in range(count))
    kind = "preload" if interp else "so" if listing.shifted.movable(data) else "static"
    if kind == "preload" and path.stat().st_mode & 0o6000:
        raise ValueError("cannot preload a set-ID program")
    return kind, functions[function][0], tables


TIMEOUT = "did not return in two seconds"


class Native:
    def __init__(self, stack, folder, env, path, kind, at, count, stack_bytes):
        self.count = count
        cc = ["gcc", "-O2"]
        if kind == "preload":
            if re.search(r"[:\s]", str(folder)):
                raise ValueError("LD_PRELOAD needs a directory without spaces or colons")
            cc += ["-DPRELOAD", "-shared", "-fPIC"]
        else:
            cc += ["-pie", "-fPIE"]
        helper = folder/"driver"
        cc += [str(Path(__file__).with_suffix(".c").resolve()), "-o", str(helper)]
        result = subprocess.run(cc, cwd=folder, env=env, capture_output=True)
        if result.returncode:
            raise ValueError("gcc could not build try_model.c")
        self.env = dict(env, TRY_AT=str(at), TRY_COUNT=str(count), TRY_ROOM=str(ROOM),
                        TRY_STACK=str(max(ROOM, stack_bytes)))
        if kind == "preload":
            self.cmd = [str(path)]
            self.env["LD_PRELOAD"] = str(helper)
        else:
            self.cmd = [str(helper), kind, str(path)]
        self.folder = folder
        self.p = None
        stack.callback(self.close)

    def close(self):
        if self.p is not None:
            stop_process(self.p)
            self.p.stderr.close()
            self.p = None

    def start(self):
        if self.p is None:
            self.p = subprocess.Popen(self.cmd, cwd=self.folder, env=self.env,
                                      stdin=-1, stdout=-1, stderr=-1)
            buf = self.p.stdout.read(8+8*self.count)
            if len(buf) != 8+8*self.count:
                why = self.p.stderr.read(512).decode(errors="replace")
                raise ValueError(why or "the native helper could not load the function")
            if buf[:8] != b"TRYMODEL":
                raise ValueError("unexpected output at native startup")
            self.starts = struct.unpack(f"<{self.count}Q", buf[8:])
        return self.starts

    def run(self, call):
        sizes = list(map(len, call.raw.values()))
        header = struct.pack(f"<{29+self.count}Q", call.side, *sizes, *call.regs)
        self.p.stdin.write(header + b"".join(call.raw.values()))
        self.p.stdin.flush()
        n = 28*8 + sum(sizes)
        response = self.p.stdout.read(n)
        if len(response) != n:
            code = self.p.wait()
            err = self.p.stderr.read()
            self.close()
            if code == -signal.SIGALRM:
                return TIMEOUT
            if code == 2:
                raise ValueError(err.decode(errors="replace") or "the helper stopped")
            if code in (128+signal.SIGSEGV, 128+signal.SIGBUS) and len(err) == 8:
                addr, = struct.unpack("<Q", err)
                for name, base in zip(call.raw, self.starts):
                    if base-PAGE <= addr < base or base+ROOM <= addr < base+ROOM+PAGE:
                        side = "before" if addr < base else "after"
                        return f"touched the guard page {side} {name}"
                return f"faulted at {addr:#x}"
            return f"stopped with status {code}"
        regs = struct.unpack_from("<28Q", response)
        off = 28*8
        raw = {}
        for name, size in zip(call.raw, sizes):
            raw[name] = response[off:off+size]
            off += size
        return regs, raw


KEPT = [f"x{i}" for i in range(19, 30)] + [f"d{i}" for i in range(8, 16)] + ["sp change"]


@dataclass
class Difference:
    key: str
    actual: object
    expected: object
    call: Call

    def message(self, layout):
        parts = []
        call = self.call
        for t in layout.areas:
            if t.name in call.nulls:
                parts.append(f"{t.name} = NULL")
            elif t.struct:
                for f, *_ in t.struct.fields:
                    name = field_key(t, f)
                    v = call.data[name]
                    if name in layout.pointers:
                        v = layout.pointers[name] if v else "NULL"
                    parts.append(f"{name} = {v}")
            else:
                parts.append(f"{t.name} = {call.data[t.name]}")
        for name, _, _ in layout.m.numbers:
            parts.append(f"{name} = {call.data[name]}")
        side = "before" if call.side else "after"
        verb = "the program" if self.key == "call" else "the program gave"
        return (", ".join(parts) + f" (guard {side}). For {self.key}, "
                f"{verb} {self.actual}, the model gives {self.expected}.")


def compare(layout, call, outcome, answer):
    m = layout.m
    values = iter(answer)
    if next(values) != 1:
        raise ValueError("unexpected Lean answer")
    result = next(values) if m.returns else "void"
    if isinstance(outcome, str):
        return Difference("call", outcome, f"a return ({result})", call)
    regs, raw = outcome
    if m.returns:
        bits, r = m.returns
        got = regs[r] & mask(bits)
        if got != result:
            return Difference(f"result ({bits} bits)", got, result, call)
    for i, name in enumerate(KEPT, 8):
        if regs[i] != call.regs[i]:
            return Difference(name, regs[i], call.regs[i], call)
    for t in layout.areas:
        key = t.name
        before, after = call.raw[key], raw[key]
        if t.struct:
            present = key not in call.nulls
            if t.writes and t.null and bool(next(values)) != present:
                return Difference(key, "present" if present else "NULL", "NULL" if present else "present", call)
            if not present:
                continue
            tail = 0
            for f, b, offset in t.struct.fields:
                name = field_key(t, f)
                if before[tail:offset] != after[tail:offset]:
                    return padding(key, tail, offset, before, after, call)
                tail = offset+b
                want = next(values) if t.writes else call.data[name]
                got = int.from_bytes(after[offset:tail], "little")
                if name in layout.positions:
                    a = layout.positions[name]
                    size = layout.by_name[a].size
                    delta = got-call.addresses[a]
                    if delta % size:
                        return Difference(name, f"address {got:#x}", f"position {want}", call)
                    got = delta//size
                    if want > len(call.data[a]):
                        return Difference(name, got, f"{want} outside {a}", call)
                if got != want:
                    return Difference(name, got, want, call)
            if before[tail:] != after[tail:]:
                return padding(key, tail, len(after), before, after, call)
        else:
            want = call.data[key]
            if t.writes:
                n = next(values)
                if n != len(want):
                    return Difference(key+".length", len(want), n, call)
                want = [next(values) for _ in range(n)]
                before = pack_array(t, want)
            if after != before:
                for j, (v,) in enumerate(struct.iter_unpack("<"+FORMAT[t.size], after)):
                    if v != want[j]:
                        return Difference(f"{key}[{j}]", v, want[j], call)
    if next(values, None) is not None:
        raise ValueError("unexpected data from Lean")
    return result


def padding(key, lo, hi, before, after, call):
    i = next(j for j in range(lo, hi) if before[j] != after[j])
    return Difference(f"{key} unnamed byte {i}", after[i], before[i], call)


class Trial:
    def __init__(self, layout, native, lean):
        self.layout, self.native, self.lean = layout, native, lean
        self.best = None

    def one(self, sample):
        starts = self.native.start()
        calls, answers = [], []
        for side in (0, 1):
            call = self.layout.place(sample, starts, side)
            answer = (answers[0] if side and call.inputs == calls[0].inputs
                      else self.lean.evaluate(call.inputs))
            if not answer:
                return None
            calls.append(call)
            answers.append(answer)
        # Both placements must meet requires before either reaches the machine.
        results = []
        for call, answer in zip(calls, answers):
            result = compare(self.layout, call, self.native.run(call), answer)
            if isinstance(result, Difference):
                return result
            results.append(result)
        return tuple(results)

    def minimize(self, sample):
        budget = 256
        while budget:
            for change in self.layout.shrink(sample):
                if change is None:
                    continue
                budget -= 1
                other = self.one(change)
                if isinstance(other, Difference):
                    if other.actual == TIMEOUT:
                        return
                    if other.key == self.best.key:
                        self.best = other
                        sample = change
                        break
                if not budget:
                    break
            else:
                break

    def run(self, n, seed):
        rng = random.Random(seed)
        after, before = Counter(), Counter()
        accepted = empty = nulls = 0
        longest = 0
        limit = 50*n
        for i in range(limit):
            sample = self.layout.make(i, rng)
            result = self.one(sample)
            if result is None:
                continue
            if isinstance(result, Difference):
                self.best = result
                if result.actual != TIMEOUT:
                    self.minimize(sample)
                return 1
            after[result[0]] += 1
            before[result[1]] += 1
            accepted += 1
            nulls += bool(sample.nulls)
            empty += any(not sample.data[t.name] for t in self.layout.m.arrays)
            for t in self.layout.m.arrays:
                longest = max(longest, len(sample.data[t.name]))
            if accepted == n:
                print(f"{n} calls, no difference. This is no proof.")
                maximum = str(longest) if self.layout.m.arrays else "no arrays"
                print(f"Greatest length: {maximum}. Rejected by requires: {i+1-accepted}.")
                print(f"Length 0: {empty}. NULL: {nulls}.")
                counts = [("Results", after)] if after == before else [
                    ("Results with guard after", after), ("Results with guard before", before)]
                for title, freq in counts:
                    print(title + ": " + results(freq))
                if self.layout.m.returns and len(after) == len(before) == 1:
                    print("Every call gave the same result, so a model that always says this would look right, too.")
                return 0
        raise ValueError(f"only {accepted} of {limit} candidates met the conditions (wanted {n} calls)")


def results(freq):
    """The most frequent results. All of them could be as many as the calls."""
    text = ", ".join(f"{v}: {k}" for v, k in freq.most_common(8))
    return text + (f", and {len(freq) - 8} other results" if len(freq) > 8 else "")


def refuse(m):
    """Shapes that `memory` knows and this command does not build. Without this a trial could leave them out in silence."""
    for there, what in ((m.variables, "variables of the program"), (any(t.incoming for t in m.structs), "arguments at `sp`"),
                        (m.indexed, "a pointer picked from a table"), (any(t.length[0] == "end" for t in m.arrays), "an array that ends at a pointer")):
        if there:
            raise ValueError(f"this command cannot try {what} yet")


def attempt(opts):
    if not sys.platform.startswith("linux") or os.uname().machine != "aarch64" or sys.byteorder != "little":
        raise ValueError("use a little-endian AArch64 Linux machine")
    if opts.calls <= 0:
        raise ValueError("--calls must be positive")
    path = opts.elf.resolve(strict=True)
    source = opts.memory.read_text()
    m = memory.read(source)
    refuse(m)
    if m.assumes:
        raise ValueError("unsupported assumes")
    kind, at, tables = program(path, opts.function, m)
    layout = Layout(m)
    code = lean_source(m, source, opts.model.read_text(), tables)
    opts.dir.mkdir(parents=True, exist_ok=True)
    trial = None
    try:
        with ExitStack() as stack:
            folder = Path(stack.enter_context(tempfile.TemporaryDirectory(dir=opts.dir.resolve())))
            env = dict(os.environ, TMPDIR=str(folder), TMP=str(folder), TEMP=str(folder))
            native = Native(stack, folder, env, path, kind, at, len(layout.areas), m.stack)
            lean = Lean(stack, folder, env, *code, opts.model.name)
            trial = Trial(layout, native, lean)
            status = trial.run(opts.calls, opts.seed)
            signal.alarm(0)
    except (Exception, SystemExit, KeyboardInterrupt):
        # Even the overall deadline or a cleanup failure may interrupt shrinking.
        if trial is None or trial.best is None:
            raise
        signal.alarm(0)
    if trial.best is not None:
        print(trial.best.message(layout))
        return 1
    return status


def expired(*_):
    raise ValueError("the trial took too long")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("elf", "memory", "model", "dir"):
        parser.add_argument("--"+name, type=Path, required=True)
    parser.add_argument("--function", required=True)
    parser.add_argument("--calls", type=int, default=2000)
    parser.add_argument("--seed", type=int, default=1)
    opts = parser.parse_args(argv)
    old = signal.signal(signal.SIGALRM, expired)
    signal.alarm(55)
    try:
        return attempt(opts)
    except (Exception, SystemExit) as exc:
        why = str(exc).splitlines()
        message = why[0].removeprefix("ERROR: ") if why else type(exc).__name__
        if not message.startswith("Lean: "):
            message = message.rstrip(".") + "."
        print("Could not try: " + message, file=sys.stderr)
        return 2
    finally:
        signal.alarm(0)
        signal.signal(signal.SIGALRM, old)


if __name__ == "__main__":
    sys.exit(main())
