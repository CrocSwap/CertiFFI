"""Stale-pin map: every image address cited in pinned sources, OLD ELF -> NEW ELF.

usage: python3 -I pinmap.py OLD.elf NEW.elf FILE...
Address inside a sized symbol: NEW = same symbol, same offset, if the symbol's code is equal
modulo PC-relative immediates ('same mod pcrel'); if the symbol changed, the offset is mapped
by aligning the normalized instruction words (difflib) and flagged CHANGED. Address outside any
sized symbol: mapped by section (same section name, same offset), flagged SECTION.
Every line is a candidate new value; the pin owner re-derives it and the build check confirms."""
import re, subprocess, sys, bisect, difflib, struct

def run(*a):
    return subprocess.run(a, capture_output=True, text=True).stdout

def syms(elf):
    s = {}
    for l in run("nm", "-S", "--defined-only", elf).splitlines():
        p = l.split()
        if len(p) == 4 and int(p[1], 16) > 0:
            s.setdefault(p[3], (int(p[0], 16), int(p[1], 16), p[2]))
    return s

def secs(elf):
    r = {}
    for l in run("readelf", "-SW", elf).splitlines():
        m = re.match(r"\s*\[\s*\d+\]\s+(\S+)\s+\S+\s+([0-9a-f]+)\s+([0-9a-f]+)\s+([0-9a-f]+)", l)
        if m and int(m.group(2), 16):
            r[m.group(1)] = (int(m.group(2), 16), int(m.group(4), 16))
    return r

def segs(elf):
    r = []
    for l in run("readelf", "-lW", elf).splitlines():
        p = l.split()
        if p and p[0] == "LOAD":
            r.append((int(p[2], 16), int(p[1], 16), int(p[4], 16)))
    return r

def read(elf, sg, a, n):
    for v, o, fs in sg:
        if v <= a and a + n <= v + fs:
            with open(elf, "rb") as f:
                f.seek(o + a - v); return f.read(n)
    return None

def norm(b):
    """32-bit words with PC-relative immediates masked (b/bl, b.cond, cbz/tbz, adr/adrp,
    ldr literal) and the imm12 of the instruction after an adrp."""
    out, prev_adrp = [], False
    for (w,) in struct.iter_unpack("<I", b[: len(b) // 4 * 4]):
        if w & 0x7C000000 == 0x14000000: w &= 0xFC000000
        elif w & 0xFF000010 == 0x54000000: w &= 0xFF00001F
        elif w & 0x7E000000 in (0x34000000, 0x36000000): w &= 0xFFF8001F if w & 0x02000000 else 0xFF00001F
        elif w & 0x1F000000 == 0x10000000: w &= 0x9000001F
        elif w & 0x3B000000 == 0x18000000: w &= 0xFF00001F
        elif prev_adrp: w &= 0xFFC003FF
        prev_adrp = (w & 0x9F000000) == 0x90000000
        out.append(w)
    return out

old, new, files = sys.argv[1], sys.argv[2], sys.argv[3:]
so, sn, go, gn, co, cn = syms(old), syms(new), segs(old), segs(new), secs(old), secs(new)
idx = sorted((a, sz, n) for n, (a, sz, t) in so.items() if t.lower() in "tdbr")
starts = [x[0] for x in idx]
seen = {}
for fn in files:
    for ln, line in enumerate(open(fn, errors="replace"), 1):
        for m in re.finditer(r"0x([0-9a-f]{5,6})\b", line):
            seen.setdefault(int(m.group(1), 16), []).append(f"{fn.split('/')[-1]}:{ln}")
print(f"# pinmap {old} -> {new}; {len(seen)} distinct addresses")
stats = {}
for a in sorted(seen):
    where = ", ".join(seen[a][:3]) + (" ..." if len(seen[a]) > 3 else "")
    i = bisect.bisect_right(starts, a) - 1
    if i >= 0 and idx[i][0] <= a < idx[i][0] + idx[i][1]:
        s0, sz, name = idx[i]; off = a - s0
        if name not in sn:
            tag, na = "ABSENT", None
        else:
            n0, nsz, t = sn[name]
            bo, bn = read(old, go, s0, sz), read(new, gn, n0, nsz)
            if bo == bn: tag, na = "same bytes", n0 + off
            elif t.lower() == "t" and bo and bn and norm(bo) == norm(bn): tag, na = "same mod pcrel", n0 + off
            elif t.lower() == "t" and bo and bn and off % 4 == 0:
                wo, wn, k = norm(bo), norm(bn), off // 4
                na, tag = None, "CHANGED, offset not in an equal block"
                for op, i1, i2, j1, j2 in difflib.SequenceMatcher(None, wo, wn, autojunk=False).get_opcodes():
                    if op == "equal" and i1 <= k < i2:
                        na, tag = n0 + (j1 + k - i1) * 4, f"CHANGED ({sz}->{nsz} B), aligned"
                    elif op != "equal" and i1 <= k < i2:
                        tag = f"CHANGED ({sz}->{nsz} B), offset inside an edit"
                if off == sz: na, tag = n0 + nsz, f"CHANGED ({sz}->{nsz} B), end"
            else: tag, na = "DATA DIFFERS" if bo != bn else "?", n0 + off
        label = f"{name}+{off:#x}"
    else:
        sec = next((s for s, (v, z) in co.items() if v <= a < v + z), None)
        if sec and sec in cn: na, tag, label = cn[sec][0] + a - co[sec][0], "SECTION", f"{sec}+{a - co[sec][0]:#x}"
        else: na, tag, label = None, "UNMAPPED", "-"
    stats[tag.split(" (")[0]] = stats.get(tag.split(" (")[0], 0) + 1
    moved = "" if na is None else ("  (unchanged)" if na == a else "")
    print(f"{a:#08x} -> {('%#08x' % na) if na is not None else '   ??   '}  [{tag}]{moved}  {label}  @ {where}")
print("# summary:", ", ".join(f"{k} {v}" for k, v in sorted(stats.items())))
