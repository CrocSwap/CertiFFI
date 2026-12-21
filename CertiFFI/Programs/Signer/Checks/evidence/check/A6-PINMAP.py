"""A6-PINMAP (Doug D2408; per-program-manual-steps A6): every image address hard-coded in a pinned NON-Lean source
is registered, tied to an image, and re-derived from that image on every full C-evidence run.

C-const already bans image constants in CertiFFI Lean and tools/premises.tsv, and C-regen re-runs the generated facts.
This check covers the rest: gdb/py/sh evidence scripts, flow-check.py, golden specs, test plants and docs. Literal =
'0x' + 5 to 16 hex digits (reviewer-2 MED-1: the v2 image's .bss arena reaches 8 digits). It is an IMAGE ADDRESS CANDIDATE when it lies inside a section or a
PT_LOAD of some pinned image (tools/programs.tsv, ELFs through tools/images.tsv, sha-checked).
tools/evidence/pins.tsv (locked) has one row per (file, value): file, value, image sha8, anchor, why.
 anchor  'sym NAME+0xOFF' | 'sec NAME+0xOFF' | 'secsize NAME' | 'load I start|end|filesz|memsz|fileend'
         (re-derived from the image)
         '-'  not an image address (a mask, a size, a synthetic value); 'why' must say what it is; its image column is
              'any' (reviewer-2 LOW: image-independent, so a repin does not touch it) and rule (5) runs against every
              pinned image.
FAIL: (1) a candidate literal with no row ('unregistered image address'); (2) a row whose literal no longer occurs in
its file (stale row); (3) a row whose image sha8 is not pinned in tools/programs.tsv: the program was repinned, so the
literal is stale; the failure prints the anchor's value in every pinned image (pinmap) as the candidate new value;
(4) an anchor that does not resolve in its image or does not give the value; (5) an anchor-'-' row without a why, or
whose value IS an exact symbol/section/segment value of the row's image (then it must be anchored).
NOT scanned: CertiFFI Lean (C-const), tools/premises.tsv (C-const), tools/facts/ (C-regen), records (*.txt, *.log,
tools/evidence/results/, tools/evidence/cc-image/, tools/evidence/linuxmap/*.txt), tools/lock.tsv, this table,
dot-directories, C sources outside tools/evidence/ (C sources under it, e.g. tracers with #define image offsets,
ARE scanned, and C integer suffixes such as ULL are accepted: reviewer-2 LOW-4).
KNOWN LIMITS: literals below 64 KiB (4 hex digits or fewer: PT_LOAD 0 headers, .dynsym, .rela; mostly 0x1000-style
noise) are not scanned (reviewer-2 LOW-1); only literals, not computed addresses; decimal spellings are not scanned.
usage: python3 -I tools/evidence/check/A6-PINMAP.py [REPO_ROOT] [--draft]   (--draft prints candidate rows, no verdict)"""
import os, re, sys, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _common import Check, ROOT, pinned_images

c = Check("A6-PINMAP")
DRAFT = "--draft" in sys.argv
LIT = re.compile(r"\b0[xX]([0-9a-fA-F]{5,16})(?:[uU][lL]{0,2}|[lL]{1,2}[uU]?)?\b")   # C suffixes (reviewer-2 LOW-4)
SKIP_DIRS = {os.path.join("tools", "facts"), os.path.join("tools", "evidence", "results"),
             os.path.join("tools", "evidence", "cc-image"),
             os.path.join("tools", "ct_kernel")}   # generic AArch64 ISA encoding masks/DIT table (D2917), not ELF image addresses
SKIP_FILES = {os.path.join("tools", "premises.tsv"), os.path.join("tools", "lock.tsv"),
              os.path.join("tools", "evidence", "pins.tsv")}

def tsv(rel):
    rows = []
    for l in open(os.path.join(ROOT, rel), encoding="utf-8").read().splitlines()[1:]:
        if l.strip() and not l.startswith("#"): rows.append(l.split("\t"))
    return rows

def elf(path):
    out = lambda *a: subprocess.run(a, capture_output=True, text=True, check=True).stdout
    syms, secs, loads = {}, [], []
    for l in out("readelf", "-sW", path).splitlines():
        p = l.split()
        if len(p) >= 8 and p[0].endswith(":") and re.fullmatch(r"[0-9a-f]+", p[1]) and p[3] in ("FUNC", "OBJECT", "NOTYPE", "TLS") \
                and not re.match(r"\$[xdt](\.|$)", p[7]) and int(p[1], 16):
            syms.setdefault(p[7], (int(p[1], 16), int(p[2], 0) if p[2].isdigit() else int(p[2], 16)))
    for l in out("readelf", "-SW", path).splitlines():
        m = re.match(r"\s*\[\s*\d+\]\s+(\S+)\s+\S+\s+([0-9a-f]+)\s+[0-9a-f]+\s+([0-9a-f]+)", l)
        if m and int(m[2], 16): secs.append((m[1], int(m[2], 16), int(m[3], 16)))
    for l in out("readelf", "-lW", path).splitlines():
        p = l.split()
        if p and p[0] == "LOAD": loads.append((int(p[2], 16), int(p[4], 16), int(p[5], 16)))
    return {"syms": syms, "secs": secs, "loads": loads}

def value(ix, anchor):
    m = re.fullmatch(r"(sym|sec) (\S+?)\+0x([0-9a-f]+)", anchor)
    if m:
        off = int(m[3], 16)
        if m[1] == "sym":
            s = ix["syms"].get(m[2])
            return None if s is None or off > max(s[1], 0) else s[0] + off
        s = [x for x in ix["secs"] if x[0] == m[2]]
        return None if len(s) != 1 or off > s[0][2] else s[0][1] + off
    m = re.fullmatch(r"secsize (\S+)", anchor)
    if m:
        s = [x for x in ix["secs"] if x[0] == m[1]]
        return s[0][2] if len(s) == 1 else None
    m = re.fullmatch(r"load (\d+) (start|end|filesz|memsz|fileend)", anchor)
    if m and int(m[1]) < len(ix["loads"]):
        va, fs, ms = ix["loads"][int(m[1])]
        return {"start": va, "end": va + ms, "filesz": fs, "memsz": ms, "fileend": va + fs}[m[2]]
    return None

def anchor_of(ix, v):
    """the most specific anchor giving v: a symbol (exact, else containing, smallest), a section, a load bound."""
    exact = sorted(n for n, (a, sz) in ix["syms"].items() if a == v)
    if exact: return "sym %s+0x0" % exact[0], True
    best = None
    for n, (a, sz) in ix["syms"].items():
        if sz and a < v < a + sz or sz and v == a + sz:
            if best is None or (sz, n) < best[0]: best = ((sz, n), "sym %s+0x%x" % (n, v - a))
    if best: return best[1], False
    for i, (va, fs, ms) in enumerate(ix["loads"]):
        for k, x in (("start", va), ("end", va + ms), ("filesz", fs), ("memsz", ms), ("fileend", va + fs)):
            if x == v: return "load %d %s" % (i, k), True
    for n, a, sz in ix["secs"]:
        if a <= v <= a + sz: return "sec %s+0x%x" % (n, v - a), v == a or v == a + sz
    return None, False

def in_image(ix, v):
    return any(va <= v < va + ms for va, fs, ms in ix["loads"]) or any(a <= v <= a + sz for _, a, sz in ix["secs"])

# pinned images, sha-checked (through _common: the lint allows outside reads only there)
IX = {sha[:8]: elf(p) for sha, p in sorted(pinned_images(c).items())}

# the literals
found = {}
for d, dirs, files in os.walk(ROOT):
    rel_d = os.path.relpath(d, ROOT)
    dirs[:] = sorted(x for x in dirs if not x.startswith(".") and x != "__pycache__"
                     and os.path.normpath(os.path.join(rel_d, x)) not in SKIP_DIRS)
    for f in sorted(files):
        rel = os.path.normpath(os.path.join(rel_d, f))
        if rel in SKIP_FILES or f.endswith((".lean", ".olean", ".ilean", ".txt", ".log", ".elf", ".trace")): continue
        if f.endswith(".c") and not rel.startswith(os.path.join("tools", "evidence") + os.sep): continue   # reviewer-2 LOW-4
        if rel.startswith(os.path.join("tools", "evidence", "linuxmap") + os.sep) and f.endswith(".txt"): continue
        try: t = open(os.path.join(d, f), encoding="utf-8").read()
        except (UnicodeDecodeError, OSError): continue
        for m in LIT.finditer(t):
            v = int(m[1], 16)
            if any(in_image(ix, v) for ix in IX.values()):
                found.setdefault((rel, v), t.count(m[0]))

if DRAFT:
    print("file\tvalue\timage\tanchor\twhy")
    for (rel, v) in sorted(found):
        cands = []
        for s8, ix in sorted(IX.items()):
            a, ex = anchor_of(ix, v)
            cands.append("%s:%s%s" % (s8, a, "" if ex else "~"))
        print("%s\t0x%x\t?\t?\t%s" % (rel, v, " | ".join(cands)))
    sys.exit(0)

rows = tsv(os.path.join("tools", "evidence", "pins.tsv"))
reg = {}
for r in rows:
    if len(r) != 5: c.fail("pins.tsv row %r: 5 columns" % r[:2])
    key = (os.path.normpath(r[0]), int(r[1], 16))
    if key in reg: c.fail("pins.tsv: duplicate row %s %s" % (r[0], r[1]))
    reg[key] = r
bad = []
for key in sorted(found):
    if key not in reg: bad.append("unregistered image address %s in %s" % ("0x%x" % key[1], key[0]))
for key, (f, val, s8, anc, why) in sorted(reg.items()):
    if key not in found:
        bad.append("stale row: %s no longer in %s (or no longer inside a pinned image)" % (val, f)); continue
    if not why.strip(): bad.append("%s %s: empty why" % (f, val)); continue
    if s8 == "any":
        if anc != "-": bad.append("%s %s: image 'any' is only for '-' rows" % (f, val)); continue
        hits = [(k, anchor_of(ix, key[1])) for k, ix in sorted(IX.items())]
        hits = ["%s of %s" % (a, k) for k, (a, ex) in hits if ex]
        if hits: bad.append("%s %s: marked not-an-address but it is exactly %s: anchor it" % (f, val, hits[0]))
        continue
    if anc == "-": bad.append("%s %s: '-' rows take image 'any'" % (f, val)); continue
    if s8 not in IX:
        cand = ", ".join("%s -> %s" % (k, "0x%x" % value(ix, anc) if anc != "-" and value(ix, anc) is not None else "??") for k, ix in sorted(IX.items()))
        bad.append("%s %s: image %s is not pinned (repin): re-derive; anchor %s in pinned images: %s" % (f, val, s8, anc, cand)); continue
    got = value(IX[s8], anc)
    if got != key[1]: bad.append("%s %s: anchor %s gives %s in %s" % (f, val, anc, "??" if got is None else "0x%x" % got, s8))
for b in bad[:40]: print("A6-PINMAP: " + b)
if bad: c.fail("%d problem(s) (first 40 above)" % len(bad))
na = sum(1 for r in reg.values() if r[3] == "-")
by = {}
for r in reg.values():
    if r[3] != "-": by[r[2]] = by.get(r[2], 0) + 1
c.result("pins", "%d literals in %d files: %d anchored (%s), %d not addresses" % (len(reg), len({k[0] for k in reg}), len(reg) - na,
         ", ".join("%s %d" % kv for kv in sorted(by.items())), na))
c.ok("%d registered literals re-derived from their pinned images" % len(reg))
