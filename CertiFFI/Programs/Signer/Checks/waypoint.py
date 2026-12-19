# SPDX-License-Identifier: Apache-2.0
"""Recorded EL0 waypoint and synthetic four-level page tables (D2293)."""

LEAF0 = 32 * 4096
COMPARE = "lp_secp256k1_Secp256k1_Words_lessThanBit"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def idx(va, level):
    return (va >> (39 - 9 * level)) & 511


def parse(img, raw, launch_base):
    lines = [s.split() for s in raw.decode("ascii").splitlines()
             if s.strip() and not s.lstrip().startswith("#")]
    require([f[0] for f in lines] == ["base", "wp", "x"] + 6 * ["mem"], "waypoint fields")
    header, state, regs, *memory = lines
    require(len(header) == 2 and len(state) == 10 and state[::2] ==
            ["wp", "step", "insn", "pstate", "sp"] and state[3] == "-", "waypoint header")
    base = int(header[1], 16)
    offset, first, ps, sp = (int(state[k], 16) for k in (1, 5, 7, 9))
    off, size, _ = img.sym(COMPARE, func=True)
    require(base == launch_base and off == offset and size == 35 * 4, "wrong card entry")
    x = [int(v, 16) for v in regs[1:]]
    require(len(x) == 31 and all(0 <= r < 2**64 for r in x), "register width")
    require(0 < sp < 2**48 and sp % 16 == 0 and 0 <= ps < 2**32, "invalid EL0 state")
    mem = []
    for _, va, length, *data in memory:
        addr = int(va, 16)
        chunk = bytes(int(b, 16) for b in data)
        require(0 < addr < 2**48 and len(chunk) == int(length) > 0, "invalid run")
        require((addr & 4095) + len(chunk) <= 4096, "cross-page run")
        require(all(addr + len(chunk) <= a or a + len(b) <= addr for a, b in mem), "overlap")
        mem.append((addr, chunk))
    pc = base + offset
    code = img.read(offset, size)
    require(mem[0] == (pc, code) and int.from_bytes(code[:4], "little") == first, "code mismatch")
    require([a for a, _ in mem[1:3]] == x[:2] and [len(b) for _, b in mem[1:]] ==
            [48, 48, 16, 16, 16], "argument footprint")
    require(all(a // 4096 == sp // 4096 for a, _ in mem[3:]), "stack footprint")
    pages = [(a & -4096, p) for a, p in zip([pc, x[0], x[1], sp], ["rx", "rw", "r", "rw"])]
    require(len({a for a, _ in pages}) == 4, "overlapping pages")
    return dict(base=base, off=offset, pstate=ps, sp=sp, x=x, mem=mem, pages=pages)


def layout(pages):
    tabs = {(0, ()): 0}
    order = [(0, ())]
    nxt = 0x1000
    for va, _ in pages:
        for l in range(1, 4):
            k = (l, tuple(idx(va, i) for i in range(l)))
            if k not in tabs:
                tabs[k] = nxt
                nxt += 0x1000
                order.append(k)
    slots = {}
    for va, _ in pages:
        for l in range(3):
            here = tabs[(l, tuple(idx(va, i) for i in range(l)))]
            child = tabs[(l + 1, tuple(idx(va, i) for i in range(l + 1)))]
            slots[here + 8 * idx(va, l)] = child | 3
    leafpa = {}
    for n, (va, perm) in enumerate(pages):
        leafpa[va] = LEAF0 + 0x1000 * n
        here = tabs[(3, tuple(idx(va, i) for i in range(3)))]
        attrs = 0x743 if "w" in perm else 0x7C3
        slots[here + 8 * idx(va, 3)] = leafpa[va] | attrs
    require(nxt <= LEAF0, "table overflow")
    return [(k[0], tabs[k]) for k in order], slots, leafpa


def render(wp):
    base, pages = wp["base"], wp["pages"]
    tabs, slots, leafpa = layout(pages)
    nleaf = len(pages)
    # footprint bytes by PA
    data = {}
    for ea, bs in wp["mem"]:
        for i, v in enumerate(bs):
            va = ea + i
            pg = va & ~0xFFF
            require(pg in leafpa, "footprint off page")
            data[leafpa[pg] + (va & 0xFFF)] = v
    ranges = []  # contiguous PA runs
    for pa in sorted(data):
        if ranges and ranges[-1][0] + len(ranges[-1][1]) == pa:
            ranges[-1][1].append(data[pa])
        else:
            ranges.append((pa, [data[pa]]))
    L = []
    w = L.append
    w(f"/-- The load base of the recording (`pc0 - entry`): `0x{base:x}`. -/")
    w(f"def lb : Nat := 0x{base:x}")
    w("")
    w("/-- Descriptor value at each table slot (0 off `slots`). -/")
    w("def slot (a : Nat) : Nat :=")
    items = sorted(slots.items())
    for i, (a, v) in enumerate(items):
        kw = "if" if i == 0 else "else if"
        w(f"  {kw} a = 0x{a:x} then 0x{v:x}")
    w("  else 0")
    w("")
    w("def slots : List Nat :=")
    w("  [" + ", ".join(f"0x{a:x}" for a, _ in items) + "]")
    w("")
    w("/-- The listed table pages `(level, PA)`; the root is at PA 0. -/")
    w("def tabs : List (Nat × Nat) :=")
    w("  [" + ", ".join(f"({l}, 0x{b:x})" for l, b in tabs) + "]")
    w("")
    w("/-- The leaf pages, in spec order. -/")
    w("def leaves : List Nat :=")
    w("  [" + ", ".join(f"0x{leafpa[va]:x}" for va, _ in pages) + "]")
    w("")
    w(f"/-- The end of the table region (`{len(tabs)}` pages). -/")
    w(f"def tabEnd : Nat := 0x{0x1000 * len(tabs):x}")
    w(f"/-- The end of the leaf region (`{nleaf}` pages from `0x{LEAF0:x}`). -/")
    w(f"def leafEnd : Nat := 0x{LEAF0 + 0x1000 * nleaf:x}")
    w("")
    w("def tbyte (x : Nat) : BitVec 8 := BitVec.ofNat 8 (slot (x / 8 * 8) >>> (8 * (x % 8)))")
    w("")
    for n, (pa, bs) in enumerate(ranges):
        w(f"/-- Recorded bytes at PA `0x{pa:x}` (`{len(bs)}`). -/")
        w(f"def run{n} : List Nat :=")
        for k in range(0, len(bs), 16):
            chunk = ", ".join(f"0x{v:02x}" for v in bs[k:k + 16])
            pre = "  [" if k == 0 else "   "
            post = "]" if k + 16 >= len(bs) else ","
            w(pre + chunk + post)
        w("")
    w("/-- The recorded footprint bytes, by PA (zero elsewhere on the leaf pages). -/")
    w("def dbyte (x : Nat) : BitVec 8 :=")
    for n, (pa, bs) in enumerate(ranges):
        kw = "if" if n == 0 else "else if"
        w(f"  {kw} 0x{pa:x} ≤ x ∧ x < 0x{pa + len(bs):x} then")
        w(f"    BitVec.ofNat 8 (run{n}.getD (x - 0x{pa:x}) 0)")
    w("  else 0")
    w("")
    w("/-- Physical memory: tables, then the leaf pages; zero (unbacked) elsewhere. -/")
    w("def b (x : Nat) : BitVec 8 :=")
    w("  if x < tabEnd then tbyte x else if 0x20000 ≤ x ∧ x < leafEnd then dbyte x else 0")
    w("")
    w("def ram : List Nat := span 0 tabEnd ++ span 0x20000 (leafEnd - 0x20000)")
    w("")
    x = wp["x"]
    nz = (wp["pstate"] >> 28) & 0xF
    w("/-- The recorded EL0 registers. -/")
    w("def rec : Rec where")
    w("  gpr := #v[" + ", ".join(f"0x{v:x}#64" for v in x[:4]) + ",")
    for k in range(4, 31, 4):
        tail = "]" if k + 4 >= 31 else ","
        w("    " + ", ".join(f"0x{v:x}#64" for v in x[k:k + 4]) + tail)
    w(f"  sp := 0x{wp['sp']:x}#64")
    w(f"  pc := 0x{base + wp['off']:x}#64")
    w(f"  nzcv := 0x{nz:x}#4")
    w("")
    w("/-- **The waypoint state.** -/")
    w("def stS : State := mkState IscVarL.stS rec ram b")
    w("")
    return "\n".join(L) + "\n"
