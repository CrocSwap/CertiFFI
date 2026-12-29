#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Lists the functions of a program file, and every place where one of them hands over to another.

    python3 -I program-map.py PROGRAM.elf FUNCTIONS.tsv CALLS.tsv

The instructions are decoded here from the bytes of the file. objdump decodes them a second time, and the two lists must be the same: otherwise nothing is written. program-map.md says what the columns mean.
"""
import bisect, re, shutil, subprocess, sys, collections

def run(tool, *a): return subprocess.run([shutil.which("aarch64-linux-gnu-" + tool) or tool, *a], capture_output=True, text=True, check=True).stdout
MASK19 = (1 << 19) - 1
def signed(x, bits): return x - (1 << bits) if x >> (bits - 1) else x

def main():
    if len(sys.argv) != 4: sys.exit(__doc__)
    elf, funout, out = sys.argv[1:]
    data = open(elf, "rb").read()
    secs = {}
    for l in run("readelf", "-SW", elf).splitlines():
        m = re.match(r"\s*\[\s*\d+\]\s+(\S+)\s+(\S+)\s+([0-9a-f]+)\s+([0-9a-f]+)\s+([0-9a-f]+)\s+\S+\s+(\S*)", l)
        if m: secs[m[1]] = (int(m[3], 16), int(m[4], 16), int(m[5], 16), m[6])
    funcs, names, public = [], collections.defaultdict(list), {}
    for l in run("readelf", "-sW", elf).splitlines():
        q = l.split()
        if len(q) >= 8 and q[3] in ("FUNC", "IFUNC") and q[6] != "UND":
            names[int(q[1], 16)].append(q[7].split("@")[0]); size = int(q[2], 0)
            funcs.append((int(q[1], 16), size))
            if q[4] != "LOCAL": public[q[7].split("@")[0]] = int(q[1], 16)
    # Start-up code states no size: such a function goes up to the next one, or to the end of its section.
    starts = sorted({a for a, _ in funcs}); most = {a: max(n for b, n in funcs if b == a) for a in starts}
    def end(a): return min([b for b in starts if b > a][:1] + [at + n for at, _, n, fl in secs.values() if at <= a < at + n and "X" in fl])
    funcs = [(a, most[a] or end(a)) for a in starts]; funcs = [(a, n if most[a] else n - a) for a, n in funcs]; funcs = [(a, n) for a, n in funcs if n]
    if not funcs: sys.exit("No function found in .text. Was the program stripped? This script needs its symbols.")
    for (a, n), (b, _) in zip(funcs, funcs[1:]):
        if a + n > b: sys.exit(f"two functions share code: {a:#x} and {b:#x}")
    own = {a: sorted(set(names[a]))[0] for a, _ in funcs}
    # Several static functions may have the same name: then the address stands behind it.
    often = collections.Counter(own.values()); own = {a: n if often[n] == 1 else f"{n}@{a:#x}" for a, n in own.items()}
    first = [a for a, _ in funcs]
    def inside(a):
        i = bisect.bisect_right(first, a) - 1
        return first[i] if i >= 0 and a < sum(funcs[i]) else None
    # The linkage table: address of an entry -> name of the function. From objdump's labels, because the relocations name only the slots.
    plt = {}
    text = run("objdump", "-d", "--no-show-raw-insn", elf)
    for l in text.splitlines():
        m = re.match(r"([0-9a-f]+) <(.+)@plt>:", l)
        if m: plt[int(m[1], 16)] = m[2].split("@")[0]
    word = lambda sec, a: int.from_bytes(data[secs[sec][1] + a - secs[sec][0]:][:4], "little")
    # A static program has such a table too, for functions like memcpy, of which the start-up code chooses one version. A relocation names the function that chooses.
    chooser, tables = {}, [(at, at + n, x) for x, (at, _, n, _) in secs.items() if x in (".plt", ".iplt")]
    for l in run("readelf", "-rW", elf).splitlines():
        m = re.match(r"([0-9a-f]+)\s+[0-9a-f]+\s+R_AARCH64_IRELATIV\S*\s+([0-9a-f]+)\s*$", l)
        if m: chooser[int(m[1], 16)] = int(m[2], 16)
    def chosen(a):
        for lo, hi, sec in tables:
            if not lo <= a < hi: continue
            for b in range(a, min(a + 12, hi - 4), 4):      # ADRP x16, LDR x17, perhaps behind a BTI
                w, v = word(sec, b), word(sec, b + 4)
                if w & 0x9f00001f == 0x90000010 and v & 0xffc003ff == 0xf9400211:
                    return chooser.get((b & ~0xfff) + (signed(((w >> 5) & MASK19) << 2 | (w >> 29) & 3, 21) << 12) + ((v >> 10) & 0xfff) * 8)
        return None
    rows, bad, seen = [], [], set()
    base, _, size, _ = secs[".text"]
    for a in range(base, base + size, 4):
        w = word(".text", a); f = inside(a); kind = target = None
        if w >> 26 == 0b100101: kind, target = "call", a + 4 * signed(w & 0x3ffffff, 26)
        elif w >> 26 == 0b000101: kind, target = "jump", a + 4 * signed(w & 0x3ffffff, 26)
        elif w >> 24 == 0b01010100 or (w >> 25) & 0x3f == 0b011010: kind, target = "jump", a + 4 * signed((w >> 5) & MASK19, 19)
        elif (w >> 25) & 0x3f == 0b011011: kind, target = "jump", a + 4 * signed((w >> 5) & 0x3fff, 14)
        elif w & 0xfffffc1f == 0xd63f0000 or w & 0xfffff800 == 0xd73f0800 or w & 0xfffff800 == 0xd63f0800: kind = "pointer"
        elif w & 0xfffffc1f == 0xd61f0000 or w & 0xfffff800 == 0xd71f0800 or w & 0xfffff800 == 0xd61f0800: kind = "jump-pointer"
        if kind is None: continue
        if kind == "jump" and f is not None and inside(target) == f: 
            if target != f: continue          # inside the function
            kind = "loop to its own start"
        seen.add(a)
        if f is None: bad.append((a, "no function owns this instruction")); 
        goal = inside(target) if target is not None else None
        if target is None: to, home = "?", "pointer"
        elif chosen(target) in own: goal = chosen(target); to, home = own[goal], "chosen at the start"
        elif target in plt: n = plt[target]; goal = public.get(n); to, home = own.get(goal, n), ("own" if goal in own else "library")
        elif goal is None: to, home = hex(target), "UNKNOWN"; bad.append((a, "unknown target " + hex(target)))
        else:
            to, home = own[goal], "own"
            if goal != target: to += "+" + hex(target - goal); home = "own, not at its start"
        rows.append((f, a, kind, to, home, goal))
    # The second list, from objdump's words.
    other = set()
    for l in text.splitlines():
        m = re.match(r"\s+([0-9a-f]+):\s+(\S+)\s*(.*)", l)
        if not m: continue
        a, op, arg = int(m[1], 16), m[2], m[3]
        if not base <= a < base + size: continue
        if op in ("bl", "blr", "br", "blraa", "blrab", "blraaz", "blrabz", "braa", "brab", "braaz", "brabz"): other.add(a)
        elif op == "b" or op.startswith("b.") or op.startswith("bc.") or op in ("cbz", "cbnz", "tbz", "tbnz"):
            t = int(re.search(r"([0-9a-f]+) <", arg)[1], 16); f = inside(a)
            if f is None or inside(t) != f or t == f: other.add(a)
    if other != seen: sys.exit(f"the two lists differ: only here {[hex(x) for x in seen - other][:9]}, only in objdump {[hex(x) for x in other - seen][:9]}")
    # Functions whose address is taken: in data (relocations or plain words) or by ADRP/ADR with ADD.
    taken = collections.defaultdict(set)
    for l in run("readelf", "-rW", elf).splitlines():
        m = re.match(r"([0-9a-f]+)\s+[0-9a-f]+\s+(R_AARCH64_\S+)\s+(.*)", l)
        if m and "JUMP_SLOT" not in m[2]:
            q = m[3].split(); t = int(q[-1], 16) if "RELATIV" in m[2] else int(q[0], 16) if len(q) > 1 else None
            if t in own: taken[t].add("data")
    for sec, (at, _, n, _) in secs.items():      # plain words in data, in a file without relocations
        if sec.startswith((".data", ".rodata", ".init_array", ".fini_array", ".got", ".tdata")) and not sec.startswith(".got.plt"):
            for a in range((at + 7) & ~7, at + n - 7, 8):
                t = int.from_bytes(data[secs[sec][1] + a - at:][:8], "little")
                if t in own: taken[t].add("data")
    page = {}
    for a in range(base, base + size, 4):
        w = word(".text", a)
        if inside(a) in own and inside(a) == a: page = {}
        if w & 0x9f000000 == 0x90000000: page[w & 31] = (a & ~0xfff) + (signed(((w >> 5) & MASK19) << 2 | (w >> 29) & 3, 21) << 12)
        elif w & 0x9f000000 == 0x10000000:
            t = a + signed(((w >> 5) & MASK19) << 2 | (w >> 29) & 3, 21)
            if t in own: taken[t].add(own.get(inside(a), "?"))
        elif w & 0xffc00000 == 0x91000000 and (w >> 5) & 31 in page:
            t = page[(w >> 5) & 31] + ((w >> 10) & 0xfff)
            if t in own: taken[t].add(own.get(inside(a), "?"))
    if bad:
        for a, why in bad: print("NOT CLEAR", hex(a), why)
    where = dict(zip((a for a, _ in funcs), (re.sub(r":.*", "", l).split("/")[-1] for l in run("addr2line", "-e", elf, *[hex(a) for a, _ in funcs]).splitlines())))
    index = lambda f, a: (a - f) // 4 if f is not None else -1
    with open(out, "w") as o:
        o.write("caller\tplace\taddress\tkind\tto\thome\tcaller file\tto file\n")
        for f, a, kind, to, home, goal in rows: o.write(f"{own.get(f, '?')}\t{index(f, a)}\t{a:#x}\t{kind}\t{to}\t{home}\t{where.get(f, '?')}\t{where.get(goal, '-')}\n")
        for t in sorted(taken): o.write(f"# address taken\t{own[t]}\tby {', '.join(sorted(taken[t]))}\n")
        for a, why in bad: o.write(f"# NOT CLEAR\t{a:#x}\t{why}\n")
    away = [r for r in rows if r[2] != "loop to its own start"]
    out_of, into = collections.Counter(r[0] for r in away), collections.Counter(r[5] for r in away if r[5] is not None)
    with open(funout, "w") as o:
        o.write("function\taddress\tinstructions\tfile\thands over\tis called\taddress taken\tother names\n")
        for f, n in funcs:
            o.write(f"{own[f]}\t{f:#x}\t{n // 4}\t{where.get(f, '?')}\t{out_of[f]}\t{into[f]}\t{'yes' if f in taken else 'no'}\t{','.join(x for x in sorted(set(names[f])) if x != own[f]) or '-'}\n")
    print(f"{len(funcs)} functions, {len(rows)} places in {len({r[0] for r in rows})} functions; the two lists agree")
    print(dict(collections.Counter((r[2], r[4]) for r in rows))); print(len(taken), "functions whose address is taken;", len(bad), "places not clear")
    c = collections.Counter(tuple(ns) for ns in map(tuple, (sorted(set(v)) for v in names.values())) if len(ns) > 1)
    if c: print("one address, several names:", list(c)[:6])

main()
