"""R3 evidence check for premise D-CT0LAYOUT (Doug D2404(b), D2417 option (C), boss D2421/D2422; CT0 condition (A) layout,
VA level, at EVERY post-seal card entry; reviewer-2 MED-1).

Record (reviewer-2 LOW-3: in the repo, lock-pinned): tools/evidence/ct0/E-2026-12-17-d69f2a75.txt, made by ct-m3's
tools/evidence/ct0/sealpos-e.c mode E (l6-contract's sealpos.c + mode E),
on the ELF external.txt names 'elf' (its sha256 must be @facts:Signer.sha). PR_SET_DUMPABLE(0) skipped at its svc as
in l6's P/H runs (else /proc is refused after the seal), then hardware breakpoints only: sealPos, then the card entry,
hit by hit, until the tracee EXITS. Asserted:
 (0) window: 'window start' at sealPos, 'window end: tracee exited status 0; post-seal card entries N', entries
     1..N each exactly once, each at pc lb + lessThanBitOff (no early detach, no missed hit); lb page-aligned;
 (1) at EVERY entry, EACH operand (x0 and x1, the 32 limb bytes at +8) is one of:
     POOL: its 40-byte object lies in the handed-out part of the image's STATIC .bss pool v2_pool
           [lb+v2PoolOff, lb+v2PoolOff+next), next = the bump pointer at lb+v2PoolNextOff at that entry
           (<= v2PoolSize), past page_up(PT_LOAD 3 file end) (no file page), and the record's map line for it is
           anonymous rw-p and fully Locked;
     IMAGE-R: its object lies in PT_LOAD 0 (flags R only) and the map line is the ELF's r--p mapping; every file page
           under its limbs belongs to PT_LOAD 0 only (not a segment-boundary page shared with PT_LOAD 1) and is not a
           file page under the card code;
     anything else FAILs;
 (2) the card code [lb+lessThanBitOff, +lessThanBitSize) is in PT_LOAD 1 (flags R+X), in the ELF's r-xp mapping, and
     its file pages are not shared by two PT_LOADs.
 (3) STATIC, on the same ELF (reviewer-2 LOW-2: the pool is mimalloc's only OS memory source, in every run): in
     the mimalloc functions (names containing 'mi_' or 'unix_mmap'; over-inclusion only strengthens it) there is no
     svc and no direct call or tail call to mmap/__mmap/__mmap64/mremap/__mremap/brk/__brk/sbrk/__sbrk; every
     call to syscall() has a resolved constant number (w0 = mov #imm, reset at calls, other w0/x0 writes and
     branch targets) that is not mmap (222), mremap (216) or brk (214); v2_pool_mmap (the hook that
     unix_mmap_prim_aligned calls) has no svc, no indirect call, calls only __errno_location, and carries
     v2PoolSize as its bound. Not covered: indirect calls (blr) inside mimalloc (output handlers, visitors, purge
     callbacks); their count is a result row.
sec (CT0's instance parameter) := the read PAs of the limbs of BOTH operands at the entry (LtbScope has LimbPAs pa sec
and LimbPAs pb sec); IMAGE-R operands are public constants, put in sec, which only strengthens the claim.
PA side: D-LINUXMAP (FetchBacked, ReadDescDisjoint). Pending (D2417 (A)): PFN disjointness at the v3 root run.
NOT re-checked: the pool's capacity/ownership reading (l6-contract; the bump pointer does not move post-seal in this
run, see the result row) and other runs (one run, ASLR off; positions are structural: lb + facts offsets).
usage: python3 -I tools/evidence/check/D-CT0LAYOUT.py [REPO_ROOT]"""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _common import Check, EV, POOL_STOPS, facts, external_sha, image, pool_only, run

c = Check("D-CT0LAYOUT")
fx = facts(c)
PG, OBJ = 4096, 40
ep, eh = external_sha(c, "elf")
if eh != fx.raw("sha").lower().removeprefix("0x"): c.fail("record ELF %s is %s, not the pinned image" % (ep, eh[:8]))
E = open(os.path.join(EV, "ct0", "E-2026-12-17-d69f2a75.txt"), encoding="utf-8").read()
m = re.search(r"(?m)^mode E lb ([0-9a-f]+)$", E)
if not m: c.fail("E record: no lb")
lb = int(m.group(1), 16)
if lb % PG: c.fail("lb not page-aligned")
if not re.search(r"(?m)^E window start: sealPos lb\+[0-9a-f]+ reached$", E): c.fail("E record: no window start")
we = re.findall(r"(?m)^E window end: tracee exited status 0; post-seal card entries (\d+)$", E)
if len(we) != 1: c.fail("E record: the window does not end at a status-0 exit (early detach?)")
N = int(we[0])
ents = re.findall(r"(?m)^E entry (\d+) pc lb\+([0-9a-f]+) x0 ([0-9a-f]+) x1 ([0-9a-f]+) lr lb\+([0-9a-f]+)$", E)
if N == 0 or [int(e[0]) for e in ents] != list(range(1, N + 1)): c.fail("E record: entries are not exactly 1..%d" % N)
co, cn = fx.hex("lessThanBitOff"), fx.hex("lessThanBitSize")
if any(int(e[1], 16) != co for e in ents): c.fail("an entry is not at lb + lessThanBitOff")
if re.search(r"(?m)^E entry \d+ x\d object in \d+ VMAs$", E): c.fail("an operand object is not inside one VMA")
maps = []
for l in re.findall(r"(?m)^E map (.*)$", E):
    p = l.split(); lo, hi = [int(x, 16) for x in p[0].split("-")]
    maps.append((lo, hi, p[1], p[5] if len(p) > 5 else ""))
tail = "/".join(ep.split("/")[-2:])
if not [x for x in maps if x[3]] or any(x[3].endswith(".elf") and not x[3].endswith(tail) for x in maps): c.fail("record maps another ELF")
L = {i: {k: fx.hex("load%d%s" % (i, k)) for k in ("Vaddr", "Filesz", "Flags")} for i in range(4)}
for i in range(1, 4): L[i]["Off"] = fx.hex("load%dOff" % i)
L[0]["Off"] = 0
fpages = lambda i, a, b: set(range((a - L[i]["Vaddr"] + L[i]["Off"]) // PG, (b - 1 - L[i]["Vaddr"] + L[i]["Off"]) // PG + 1))
owners = {}
for i in range(4):
    for pg in fpages(i, L[i]["Vaddr"], L[i]["Vaddr"] + L[i]["Filesz"]): owners.setdefault(pg, set()).add(i)
shared = {pg for pg, s in owners.items() if len(s) > 1}
inl = lambda i, a, b: L[i]["Vaddr"] <= a and b <= L[i]["Vaddr"] + L[i]["Filesz"]
# (2) code
v = [x for x in maps if x[0] <= lb + co and lb + co + cn <= x[1]]
if len(v) != 1 or v[0][2] != "r-xp" or not v[0][3]: c.fail("card code not in the ELF's r-xp mapping")
if not inl(1, co, co + cn) or L[1]["Flags"] != 5: c.fail("card code not in PT_LOAD 1 (R+X)")
cp = fpages(1, co, co + cn)
if cp & shared: c.fail("card code on a file page shared by two PT_LOADs")
# (1) operands, every entry
p0, psz, f3 = lb + fx.hex("v2PoolOff"), fx.hex("v2PoolSize"), lb + (fx.hex("load3Vaddr") + fx.hex("load3Filesz") + PG - 1) // PG * PG
cnt, nexts = {"POOL": 0, "IMAGE-R": 0}, set()
def line(k, what):
    r = re.findall(r"(?m)^E entry %s %s (.*)$" % (k, what), E)
    if len(r) != 1: c.fail("entry %s: %d '%s' lines" % (k, len(r), what))
    return r[0]
for k, _, a0, a1, _ in ents:
    nx = int(line(k, "poolnext"), 16)
    if nx > psz: c.fail("entry %s: pool next beyond v2PoolSize" % k)
    nexts.add(nx)
    for o, a in ((0, int(a0, 16)), (1, int(a1, 16))):
        mp = line(k, "x%dmap" % o).split()
        if p0 <= a and a + OBJ <= p0 + nx:
            lk = re.fullmatch(r"(\d+) kB of (\d+) kB", line(k, "x%dlock" % o))
            if a < f3 or mp[1] != "rw-p" or len(mp) > 5 or not lk or lk.group(1) != lk.group(2): c.fail("entry %s x%d: pool object not anonymous, locked, past the file part" % (k, o))
            cnt["POOL"] += 1
        elif inl(0, a - lb, a - lb + OBJ) and L[0]["Flags"] == 4:
            if mp[1] != "r--p" or not mp[-1].endswith(tail): c.fail("entry %s x%d: image object not in the ELF's r--p mapping" % (k, o))
            lp = fpages(0, a - lb + 8, a - lb + OBJ)
            if lp & shared or lp & cp: c.fail("entry %s x%d: limbs on a shared file page or a code file page" % (k, o))
            cnt["IMAGE-R"] += 1
        else:
            c.fail("entry %s x%d %x: neither in the handed-out pool nor in PT_LOAD 0" % (k, o, a))
# (3) static: mimalloc obtains address space only through v2_pool_mmap
img, _ = image(c, fx)   # the pinned image (sha-checked; = the record ELF, checked above)
bad, M, R, nsys, nblr = pool_only(run("objdump", "-d", "--no-show-raw-insn", img).splitlines(), psz)
for b in bad: c.fail(b)
for f in R: print("INFO\tD-CT0LAYOUT\treachable non-mimalloc callee\t%s" % f)
import hashlib
c.result("staticPool", "%d mimalloc functions + %d reachable non-mimalloc callees (direct bl/b; list sha %s, INFO lines): no direct mmap/mremap/brk, svc and syscall() numbers resolved, none mmap/mremap/brk (%s); stops: %s; v2_pool_mmap bounded by v2PoolSize, calls only __errno_location; %d indirect branches in the closure not followed"
         % (len(M), len(R), hashlib.sha256("\n".join(R).encode()).hexdigest()[:16], sorted(set(nsys)), sorted(POOL_STOPS), nblr))
c.result("entries", "%d post-seal card entries, window sealPos..exit(0), %d call sites" % (N, len({e[4] for e in ents})))
c.result("operands", "%d operand objects in the handed-out static .bss pool (anonymous, fully Locked, past PT_LOAD 3's file part), %d in PT_LOAD 0 (R, public constants)" % (cnt["POOL"], cnt["IMAGE-R"]))
c.result("poolNext", "bump pointer %s at every entry" % ("constant" if len(nexts) == 1 else "%d distinct values" % len(nexts)))
c.result("filePages", "%d shared segment-boundary file pages; none under the card code or any IMAGE-R limbs" % len(shared))
c.ok("every operand at all %d post-seal card entries is in the locked static pool or in R, code in R-X, no shared file page" % N)
