#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""tools/card-gen/factsloc.py: image-independent LOCATORS for named image constants (Doug D2177).

A locator names a place in a static-PIE AArch64 ELF without its address, so the same spec resolves
on every rebuild of the program (re-pin = regenerate). Kinds (tuples):
  ("sym", S)            entry (st_value) of symbol S
  ("size", S)           st_size of S
  ("end", S)            st_value + st_size of S
  ("bl", F, T, k)       address of the k-th (0-based) `BL T` inside function F
  ("insn", F, i, w)     address F + 4*i, provided the word there equals w modulo PC-relative
                        immediates (b/bl/b.cond/cbz/tbz/adr/adrp/ldr-literal; imm12 after adrp)
  ("occ", F, w, n)      address of the n-th word of F that equals w modulo PC-relative immediates
                        (w given normalized): relink-robust; refuses when it is absent
  ("after", L)          resolve(L) + 4  (a return site)
  ("gotrel", S)         the unique .got word whose R_AARCH64_RELATIVE addend is S's address
  ("fileoff", L)        file offset of resolve(L) (through the load whose file part holds it)
  ("sub", L1, L2)       resolve(L1) - resolve(L2) (>= 0), e.g. a zero-tail length or page span
  ("secstart", N) / ("secend", N)   section N's address / address + size
  ("relro", f)          PT_GNU_RELRO's f in {vaddr, memsz}
  ("add", L1, L2)       resolve(L1) + resolve(L2)
  ("sha",) / ("sha", k) the image's sha256 as a number / its first k hex digits
  ("reloc", S)          addend of the R_AARCH64_RELATIVE relocation whose r_offset is symbol S
  ("dup", S, j)         entry of the j-th (address order) of the same-named local copies of S
                        (e.g. static `thread_start` x2); the copy count must match
  ("symoff", S, o)      st_value(S) + o, for DATA symbols only (o < st_size)
  ("sec", N, o)         section N's address + o (last resort: not relink-robust; prefer gotrel,
                        secend, load fields)
  ("load", i, f)        PT_LOAD i's field f in {vaddr, filesz, memsz, flags, off}
  ("loadend", i, f)     PT_LOAD i's vaddr + f, f in {filesz, memsz}
  ("pagefloor", L) / ("pageceil", L)   resolve(L) rounded down / up to 4096
  ("entry",)            e_entry
  ("const", n)          n (a width such as a .got word's 8 bytes; never an address)
  ("span",)             max(vaddr + memsz) over the PT_LOADs
Every resolution refuses (Refuse) unless it is unique and well-formed.

derive(elf, addr) proposes a locator for an address of one image (used once, to write a spec from
an existing pin list); resolve(img, loc) evaluates a locator on an image.
"""
import hashlib, re, struct

class Refuse(Exception):
    pass

R_AARCH64_RELATIVE = 1027


class Img:
    def __init__(self, path):
        d = self.d = path if isinstance(path, bytes) else open(path, "rb").read()
        if d[:4] != b"\x7fELF" or d[4] != 2 or d[5] != 1:
            raise Refuse("not ELF64 LE")
        self.entry, phoff, shoff = struct.unpack_from("<QQQ", d, 0x18)
        phes, phn, shes, shn, shstrndx = struct.unpack_from("<HHHHH", d, 0x36)
        self.loads, self.relro = [], None
        for k in range(phn):
            t, fl, off, va, _, fsz, msz, _ = struct.unpack_from("<IIQQQQQQ", d, phoff + k * phes)
            if t == 0x6474e552:  # PT_GNU_RELRO
                self.relro = dict(vaddr=va, memsz=msz)
            if t == 1:
                self.loads.append(dict(vaddr=va, filesz=fsz, memsz=msz, flags=fl, off=off))
        secs = [struct.unpack_from("<IIQQQQIIQQ", d, shoff + i * shes) for i in range(shn)]
        names = secs[shstrndx]
        def cstr(base, o):
            return d[base + o:d.index(b"\0", base + o)].decode()
        self.secs = {}
        for s in secs:
            self.secs[cstr(names[4], s[0])] = dict(type=s[1], addr=s[3], off=s[4], size=s[5],
                                                   link=s[6], entsize=s[9])
        self.syms = {}   # name -> list of (value, size, type)
        st = self.secs.get(".symtab")
        if st is None:
            raise Refuse("no .symtab")
        strtab = secs[st["link"]][4]
        for j in range(st["size"] // st["entsize"]):
            no, info, _, shndx, val, size = struct.unpack_from(
                "<IBBHQQ", d, st["off"] + j * st["entsize"])
            if shndx == 0 or no == 0:
                continue
            self.syms.setdefault(cstr(strtab, no), []).append((val, size, info & 0xf))
        self.relative = {}
        for n, s in self.secs.items():
            if s["type"] == 4:  # SHT_RELA
                for j in range(s["size"] // 24):
                    ro, ri, ra = struct.unpack_from("<QQq", d, s["off"] + j * 24)
                    if ri & 0xffffffff == R_AARCH64_RELATIVE:
                        self.relative[ro] = ra
        self.span = max(l["vaddr"] + l["memsz"] for l in self.loads)
        # sized symbols, sorted, for address -> symbol
        self.sized = sorted((v, z, n, t) for n, xs in self.syms.items() for v, z, t in xs if z > 0)

    def sym(self, name, func=None):
        xs = self.syms.get(name, [])
        if func is not None:
            xs = [x for x in xs if (x[2] == 2) == func]
        if len(xs) != 1:
            raise Refuse(f"symbol {name}: {len(xs)} matches")
        return xs[0]

    def read(self, va, n):
        for l in self.loads:
            if l["vaddr"] <= va and va + n <= l["vaddr"] + l["filesz"]:
                o = l["off"] + va - l["vaddr"]
                return self.d[o:o + n]
        raise Refuse(f"{va:#x}+{n} not in a file part")

    def words(self, fn):
        v, z, _ = self.sym(fn, func=True)
        b = self.read(v, z)
        return v, [w for (w,) in struct.iter_unpack("<I", b[:z // 4 * 4])]

    def owner(self, a):
        hits = [(v, z, n, t) for v, z, n, t in self.sized if v <= a < v + z]
        hits = [h for h in hits if len(self.syms[h[2]]) == 1]
        return min(hits, key=lambda h: h[1]) if hits else None

    def section_of(self, a):
        for n, s in self.secs.items():
            if s["addr"] and s["addr"] <= a < s["addr"] + s["size"]:
                return n, a - s["addr"]
        return None


def bl_target(w, at):
    if w >> 26 != 0b100101:
        return None
    imm = w & 0x3ffffff
    return at + 4 * (imm - 0x4000000 if imm & 0x2000000 else imm)


def norm(words):
    """Words with PC-relative immediates masked (the encoding that survives relinking)."""
    out, prev_adrp = [], False
    for w in words:
        if w & 0x7C000000 == 0x14000000: w &= 0xFC000000
        elif w & 0xFF000010 == 0x54000000: w &= 0xFF00001F
        elif w & 0x7E000000 in (0x34000000, 0x36000000):
            w &= 0xFFF8001F if w & 0x02000000 else 0xFF00001F
        elif w & 0x1F000000 == 0x10000000: w &= 0x9000001F
        elif w & 0x3B000000 == 0x18000000: w &= 0xFF00001F
        elif prev_adrp: w &= 0xFFC003FF
        prev_adrp = (w & 0x9F000000) == 0x90000000
        out.append(w)
    return out


def bls(img, fn, target):
    v, ws = img.words(fn)
    t = img.sym(target, func=True)[0]
    return [v + 4 * i for i, w in enumerate(ws) if bl_target(w, v + 4 * i) == t]


def bind_reference(reference, recipe):
    """Materialize one symbol-relative reference as an occurrence in a verified image."""
    if recipe[0] != "refword":
        return recipe
    _, fn, index = recipe
    if reference is None:
        raise Refuse("refword requires a verified reference image")
    addr, words = reference.words(fn)
    if reference.sym(fn, func=True)[1] != len(words) * 4:
        raise Refuse(f"incomplete instruction in {fn}")
    if addr % 4 or type(index) is not int or not 0 <= index < len(words):
        raise Refuse(f"invalid instruction position in {fn}")
    normalized = norm(words)
    word = normalized[index]
    loc = ("occ", fn, word, normalized[:index].count(word))
    if resolve(reference, loc) != addr + 4 * index:
        raise Refuse(f"occurrence mismatch in {fn}")
    return loc


def bind_named(locs, images):
    """Bind occurrence recipes for the stale-constant gate with the same verified reference."""
    import json
    import os
    from pathlib import Path
    import stat

    recipe = Path(__file__).resolve().parents[2] / "Inputs/recipe.json"
    sha = json.loads(recipe.read_bytes())["sha256_v1"]
    if not re.fullmatch("[a-f0-9]{64}", sha) or sha not in images:
        raise Refuse("missing pinned reference")
    raw = images[sha]
    if raw.startswith("@inputs/"):
        path = Path(os.environ.get("CF_INPUTS_DIR", str(Path.home() / ".cache" / "certiffi-inputs"))) / raw[len("@inputs/"):]
    elif not os.path.isabs(raw) and not raw.startswith("~"):
        path = Path(__file__).resolve().parents[5] / raw
    else:
        path = Path(raw).expanduser()
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK), "rb") as f:
        if not stat.S_ISREG(os.fstat(f.fileno()).st_mode):
            raise Refuse("not a regular reference")
        raw = f.read()
    if hashlib.sha256(raw).hexdigest() != sha:
        raise Refuse("wrong reference digest")
    reference = Img(raw)
    return [(key, bind_reference(reference, recipe)) for key, recipe in locs]


def resolve(img, loc):
    k = loc[0]
    if k == "sym":
        return img.sym(loc[1])[0]
    if k == "dup":
        xs = sorted(img.syms.get(loc[1], []))
        if len(xs) != loc[3]:
            raise Refuse(f"{loc}: {len(xs)} copies of {loc[1]}, spec says {loc[3]}")
        return xs[loc[2]][0]
    if k == "size":
        return img.sym(loc[1])[1]
    if k == "end":
        v, z, _ = img.sym(loc[1]); return v + z
    if k == "bl":
        s = bls(img, loc[1], loc[2])
        if loc[3] >= len(s):
            raise Refuse(f"{loc}: only {len(s)} BL {loc[2]} in {loc[1]}")
        return s[loc[3]]
    if k == "insn":  # (F, i, w): word index i of F, asserted = w modulo PC-relative (prefer occ)
        v, ws = img.words(loc[1])
        i, w = loc[2], loc[3]
        if i >= len(ws) or norm(ws[:i + 1])[i] != norm([w] if i == 0 else ws[:i] + [w])[i]:
            raise Refuse(f"{loc}: word at {loc[1]}+{4 * i:#x} differs (code changed)")
        return v + 4 * i
    if k == "occ":  # the n-th word of F equal to w modulo PC-relative fields (relink-robust)
        v, ws = img.words(loc[1])
        hits = [v + 4 * i for i, x in enumerate(norm(ws)) if x == loc[2]]
        if loc[3] >= len(hits):
            raise Refuse(f"{loc}: {len(hits)} words {loc[2]:#010x} in {loc[1]} (code changed)")
        return hits[loc[3]]
    if k == "gotrel":  # the unique .got word whose R_AARCH64_RELATIVE addend is S's address
        a, g = img.sym(loc[1])[0], img.secs[".got"]
        ws = [o for o, ad in img.relative.items()
              if ad == a and g["addr"] <= o < g["addr"] + g["size"]]
        if len(ws) != 1:
            raise Refuse(f"{loc}: {len(ws)} .got words")
        return ws[0]
    if k == "fileoff":  # file offset of an address in a load's file part
        a = resolve(img, loc[1])
        ls = [l for l in img.loads if l["vaddr"] <= a < l["vaddr"] + l["filesz"]]
        if len(ls) != 1:
            raise Refuse(f"{loc}: {a:#x} not in one load's file part")
        return a - ls[0]["vaddr"] + ls[0]["off"]
    if k == "sub":
        r = resolve(img, loc[1]) - resolve(img, loc[2])
        if r < 0:
            raise Refuse(f"{loc}: negative")
        return r
    if k == "relro":  # PT_GNU_RELRO field: vaddr | memsz
        if img.relro is None:
            raise Refuse(f"{loc}: no PT_GNU_RELRO")
        return img.relro[loc[1]]
    if k == "secstart":
        s = img.secs.get(loc[1])
        if s is None:
            raise Refuse(f"{loc}: no section")
        return s["addr"]
    if k == "add":
        return resolve(img, loc[1]) + resolve(img, loc[2])
    if k == "secend":
        s = img.secs.get(loc[1])
        if s is None:
            raise Refuse(f"{loc}: no section")
        return s["addr"] + s["size"]
    if k == "sha":  # image sha256 as a Nat; ("sha", 8) = its first 8 hex digits
        h = hashlib.sha256(img.d).hexdigest()
        return int(h[:loc[1]] if len(loc) > 1 else h, 16)
    if k == "after":
        return resolve(img, loc[1]) + 4
    if k == "reloc":
        a = img.sym(loc[1])[0]
        if a not in img.relative:
            raise Refuse(f"{loc}: no RELATIVE relocation at {a:#x}")
        return img.relative[a]
    if k == "symoff":
        v, z, t = img.sym(loc[1])
        if t == 2 or not loc[2] < z:
            raise Refuse(f"{loc}: symoff needs a data symbol and offset < size")
        return v + loc[2]
    if k == "sec":
        s = img.secs.get(loc[1])
        if s is None or not loc[2] < s["size"]:
            raise Refuse(f"{loc}: section missing or offset past its end")
        return s["addr"] + loc[2]
    if k == "load":
        return img.loads[loc[1]][loc[2]]
    if k == "loadend":
        l = img.loads[loc[1]]; return l["vaddr"] + l[loc[2]]
    if k == "pagefloor":
        return resolve(img, loc[1]) // 4096 * 4096
    if k == "pageceil":
        return -(-resolve(img, loc[1]) // 4096) * 4096
    if k == "const":  # a width, not an image constant (e.g. a .got word is 8 bytes)
        return loc[1]
    if k == "entry":
        return img.entry
    if k == "span":
        return img.span
    raise Refuse(f"unknown locator {loc}")


def derive(img, a, page_hint=None):
    """A locator for address a of img (the most specific one that is unique). page_hint: for a
    page-aligned a, a locator of an address in that page (a is then its ADRP page)."""
    for n, xs in img.syms.items():
        if len(xs) == 1 and xs[0][0] == a and xs[0][1] > 0:
            return ("sym", n)
    for i, l in enumerate(img.loads):  # a PT_LOAD field VALUE (size, file offset) cited as a number
        for f in ("filesz", "memsz", "off"):
            if l[f] == a and not (f == "off" and i == 0):
                return ("load", i, f)
    for n, xs in img.syms.items():
        if len(xs) > 1 and xs[0][1] > 0 and a in [x[0] for x in xs]:
            return ("dup", n, sorted(x[0] for x in xs).index(a), len(xs))
    if a % 4096 == 0 and page_hint is not None:
        return ("pagefloor", page_hint)
    o = img.owner(a)
    if o:
        v, z, n, t = o
        if t == 2 and (a - v) % 4 == 0:
            _, ws = img.words(n)
            i = (a - v) // 4
            tgt = bl_target(ws[i], a)
            if tgt is not None:
                tn = [m for m, xs in img.syms.items()
                      if len(xs) == 1 and xs[0][0] == tgt and xs[0][2] == 2]
                if len(tn) == 1:
                    return ("bl", n, tn[0], bls(img, n, tn[0]).index(a))
            if i > 0:  # a return site: the word after a BL is located by that BL, not by index
                prev = bl_target(ws[i - 1], a - 4)
                pn = [m for m, xs in img.syms.items()
                      if len(xs) == 1 and xs[0][0] == prev and xs[0][2] == 2] \
                    if prev is not None else []
                if len(pn) == 1:
                    return ("after", ("bl", n, pn[0], bls(img, n, pn[0]).index(a - 4)))
            nw = norm(ws)
            return ("occ", n, nw[i], nw[:i].count(nw[i]))
        if t != 2:
            return ("symoff", n, a - v)
    s = img.section_of(a)
    if s:
        return ("sec", s[0], s[1])
    if a == img.span:
        return ("span",)
    for i, l in enumerate(img.loads):
        if l["vaddr"] == a:
            return ("load", i, "vaddr")
        if l["off"] == a and i > 0:
            return ("load", i, "off")
        for f in ("filesz", "memsz"):
            if l["vaddr"] + l[f] == a:
                return ("loadend", i, f)
    for i, l in enumerate(img.loads):
        if a % 4096 == 0 and a == l["vaddr"] // 4096 * 4096:
            return ("pagefloor", ("load", i, "vaddr"))
        for f in ("filesz", "memsz"):
            if a % 4096 == 0 and a == -(-(l["vaddr"] + l[f]) // 4096) * 4096:
                return ("pageceil", ("loadend", i, f))
    return None


def camel(s):
    s = re.sub(r"^_+", "", s)
    s = re.sub(r"^(lp_secp256k1_Secp256k1_|"
               r"lp_secp256k1___private_Secp256k1_[A-Za-z]+_0__Secp256k1_)", "", s)
    s = re.sub(r"^_Z[LN]?\d*", "", s)
    parts = [p for p in re.split(r"[^A-Za-z0-9]+", s) if p]
    out = "".join(p[:1].upper() + p[1:] for p in parts)
    return (out[:1].lower() + out[1:])[:48] or "x"


LD_ABS, JEQ, JGT, JSET, RET = 0x20, 0x15, 0x25, 0x45, 0x06
KILL_PROCESS, ALLOW = 0x80000000, 0x7fff0000


def decode_filter(ins, sym="filter"):
    """ins: [(code, jt, jf, k)]. Header ld arch; jeq ARCH (match falls through, jt = 0; mismatch jf
    reaches RET KILL_PROCESS); ld nr; a fall-through JEQ chain on nr ending in RET KILL_PROCESS;
    only LD_ABS/JEQ/JGT/JSET/RET. Refuses otherwise (reviewer-2 MED-2)."""
    if ((ins[0][0], ins[0][3]) != (LD_ABS, 4) or ins[1][0] != JEQ
            or (ins[2][0], ins[2][3]) != (LD_ABS, 0)):
        raise Refuse(f"filter {sym}: header is not ld arch; jeq; ld nr")
    bad = [n for n, x in enumerate(ins) if x[0] not in (LD_ABS, JEQ, JGT, JSET, RET)]
    if bad:
        raise Refuse(f"filter {sym}: unknown opcode at {bad[0]}")
    def tgt(i, off):
        t = i + 1 + off
        if t >= len(ins):
            raise Refuse(f"filter {sym}: jump past the end at {i}")
        return t
    if ins[1][1] != 0:
        raise Refuse(f"filter {sym}: arch match does not fall through to ld nr")
    a = tgt(1, ins[1][2])
    if ins[a][0] != RET or ins[a][3] != KILL_PROCESS:
        raise Refuse(f"filter {sym}: arch mismatch (insn 1 jf -> {a}) is not RET KILL_PROCESS")
    i, allow = 3, []
    while i < len(ins) and ins[i][0] == JEQ:
        if ins[i][2] != 0:
            raise Refuse(f"filter {sym}: nr chain at {i} does not fall through")
        allow.append(ins[i][3]); i += 1
    if i >= len(ins) or ins[i][0] != RET or ins[i][3] != KILL_PROCESS:
        raise Refuse(f"filter {sym}: nr chain does not end in RET KILL_PROCESS")
    return dict(insns=len(ins), arch=ins[1][3], allow=allow, last=i, default=ins[i][3])


def run_filter(ins, words):
    """Classic-BPF seccomp evaluation; words: {seccomp_data offset: u32} (nr 0, arch 4, args 16+8i
    lo / +4 hi). Returns the RET k."""
    pc, A = 0, 0
    for _ in range(len(ins) + 1):
        c, jt, jf, k = ins[pc]
        if c == RET:
            return k
        if c == LD_ABS:
            A = words.get(k, 0); pc += 1; continue
        cond = A == k if c == JEQ else A > k if c == JGT else (A & k) != 0
        pc += 1 + (jt if cond else jf)
    raise Refuse("filter loops")


def allow_witness(ins, arch, nr):
    """Arguments (6 x u64) under which the filter ALLOWs syscall nr: a search over the program's
    paths (forward jumps only), collecting per-word tests, each word then solved from candidate
    values
    (the filter's constants, +-1, 0, ~0). Verified by run_filter. None if no path is satisfiable."""
    ks = {x[3] for x in ins}
    cands = sorted({0, 1, 0xffffffff, 0x80000000} | ks | {(k + 1) & 0xffffffff for k in ks}
                   | {(k - 1) & 0xffffffff for k in ks})
    def ok(v, c):
        op, k, truth = c
        r = v == k if op == JEQ else v > k if op == JGT else (v & k) != 0
        return r == truth
    def solve(cons):
        w = {}
        for off, cs in cons.items():
            if off in (0, 4):
                v = nr if off == 0 else arch
                if not all(ok(v, c) for c in cs):
                    return None
                continue
            v = next((v for v in cands if all(ok(v, c) for c in cs)), None)
            if v is None:
                return None
            w[off] = v
        return w
    def dfs(pc, aoff, cons, depth):
        if depth > len(ins):
            return None
        c, jt, jf, k = ins[pc]
        if c == RET:
            return solve(cons) if k == ALLOW else None
        if c == LD_ABS:
            return dfs(pc + 1, k, cons, depth + 1)
        for truth, off in ((True, jt), (False, jf)):
            cs = dict(cons); cs[aoff] = cons.get(aoff, []) + [(c, k, truth)]
            r = dfs(pc + 1 + off, aoff, cs, depth + 1)
            if r is not None:
                return r
        return None
    w = dfs(0, None, {}, 0)
    if w is None:
        return None
    words = dict(w); words[0] = nr; words[4] = arch
    if run_filter(ins, words) != ALLOW:
        raise Refuse(f"allow witness for nr {nr} does not verify")
    return [w.get(16 + 8 * j, 0) | w.get(20 + 8 * j, 0) << 32 for j in range(6)]


def seccomp_filter(img, sym):
    """D2177 R4a (runtime-arch's filterfacts, folded in): decode the struct sock_filter array at
    data
    symbol sym from the image bytes (decode_filter), with an ALLOW witness per allowed nr."""
    va, size, _ = img.sym(sym)
    if size == 0 or size % 8:
        raise Refuse(f"filter {sym}: size {size} not a positive multiple of 8")
    data = img.read(va, size)
    ins = [struct.unpack_from("<HBBI", data, i) for i in range(0, size, 8)]
    r = decode_filter(ins, sym)
    r["off"] = va
    r["witness"] = {}
    for nr in r["allow"]:
        wit = allow_witness(ins, r["arch"], nr)
        if wit is None:
            raise Refuse(f"filter {sym}: no ALLOW witness found for nr {nr}")
        r["witness"][nr] = wit
    return r
