"""R3 evidence check for premise D-DECREF (static parts; D2177: every address from the facts table).

On the pinned image (facts sha):
 (1) PATH LEMMA (decref_path.py): the cut edges of lean_dec_ref_cold (@facts decref.cold) are exactly the two
     tag > 243 tests at @facts decref.cold74 (b.hi) and decref.cold128 (b.ls); the instruction at decref.cold134
     is the bl to lean_del_core_other; with the cut, the callees are exactly {__aarch64_ldadd4_acq_rel, mi_free},
     with no msr/svc/indirect branch on the path, the epilogue restores the prologue's saves, no other sp
     write; __aarch64_ldadd4_acq_rel has no callees, msr/svc/indirect, stack stores or x19-x29 writes;
 (2) PER-SITE (objdump at facts addresses): the sites S (decref.isCanonDC, highBit130, highBit10c, FEadd, FEmul,
     FEhalf) are bl lean_dec_ref_cold; the allocations decref.isCanon64, highBit70, ScMul74 are
     bl lean_alloc_small_object_core, each followed at decref.isCanon80, highBit94, ScMul84 by the header stp;
 (2b) COMPLETENESS: in the functions owning S, the bl lean_dec_ref_cold sites are exactly S; in the
     allocating functions (isCanonical, highBit, Scalar_mul), the bl lean_alloc_small_object_core sites are exactly
     the three facts ones;
 (3) hdrcheck.py: of the size-88 (FE) allocation sites, exactly one does not write header other = 0, tag = 0,
     and it is @facts decref.PVmul.
The type premise (FE has no object fields), the static object K and the gdb samples are not re-checked here.
usage: python3 -I tools/evidence/check/D-DECREF.py [REPO_ROOT]"""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _common import Check, facts, image, run, EV

c = Check("D-DECREF")
fx = facts(c)
img, sha = image(c, fx)
A = lambda k: fx.hex("decref." + k)
DR = os.path.join(EV, "decref")

out = run("python3", "-I", os.path.join(DR, "decref_path.py"), img)
cuts = re.findall(r"^cut edge \(tag>243 (?:taken|fallthrough)\)\s+0x([0-9a-f]+) -> 0x[0-9a-f]+\s+\[(b\.\w+)", out, re.M)
if sorted((int(a, 16), op) for a, op in cuts) != sorted([(A("cold74"), "b.hi"), (A("cold128"), "b.ls")]):
    c.fail("cut edges %r are not decref.cold74 b.hi / decref.cold128 b.ls" % cuts)
need = [r"^restricted callees \(every freed object a ctor, tag<=243\): \['__aarch64_ldadd4_acq_rel', 'mi_free'\]$",
        r"^restricted path: (\d+)/(\d+) instructions reachable; msr/svc/indirect on path: none$",
        r"; equal=True; any other write to sp: none$",
        r"^__aarch64_ldadd4_acq_rel: \d+ insns; callees none; msr/svc/indirect none; stack stores none; writes to x19-x29 none$"]
for n in need:
    if not re.search(n, out, re.M): c.fail("decref_path.py: no line matching %r" % n)
reach = re.search(need[1], out, re.M).groups()

dis, owner, fn = {}, {}, None
for l in run("objdump", "-d", "--no-show-raw-insn", img).splitlines():
    m = re.match(r"^[0-9a-f]+ <(.+)>:$", l)
    if m: fn = m.group(1); continue
    m = re.match(r"^\s*([0-9a-f]+):\s+(\S+)\s*(.*)$", l)
    if m: a = int(m.group(1), 16); dis[a] = (m.group(2), m.group(3).split("//")[0].strip()); owner[a] = fn
def at(k, op, pat):
    a = A(k); i = dis.get(a)
    if not i or i[0] != op or not re.search(pat, i[1]): c.fail("decref.%s %#x: %r, want %s %s" % (k, a, i, op, pat))
at("cold134", "bl", r"<_ZN4leanL19lean_del_core_other")
for k in ("isCanonDC", "highBit130", "highBit10c", "FEadd", "FEmul", "FEhalf"): at(k, "bl", r"<lean_dec_ref_cold>$")
for k, h in (("isCanon64", "isCanon80"), ("highBit70", "highBit94"), ("ScMul74", "ScMul84")):
    at(k, "bl", r"<lean_alloc_small_object_core>$"); at(h, "stp", r"^w\d+, w\d+, \[x0\]$")

# completeness (reviewer-2 LOW-1): in each function owning a site of S, the bl lean_dec_ref_cold sites are
# exactly S's; in each allocating function, the bl lean_alloc_small_object_core sites are exactly the facts ones
S = ("isCanonDC", "highBit130", "highBit10c", "FEadd", "FEmul", "FEhalf")
ALLOC = ("isCanon64", "highBit70", "ScMul74")
def sites(fns, pat):
    return {a for a, (op, args) in dis.items() if owner[a] in fns and op == "bl" and re.search(pat, args)}
for keys, pat in ((S, r"<lean_dec_ref_cold>$"), (ALLOC, r"<lean_alloc_small_object_core>$")):
    want = {A(k) for k in keys}
    got = sites({owner[a] for a in want}, pat)
    if got != want: c.fail("%s sites in %s: %s, facts %s" % (pat, sorted({owner[a] for a in want}),
                           sorted(map(hex, got)), sorted(map(hex, want))))
hc = run("python3", "-I", os.path.join(DR, "hdrcheck.py"), img)
bad88 = [m for m in re.findall(r"^EXCEPTION \('[^']*', '0x([0-9a-f]+)', (\d+)\)$", hc, re.M) if m[1] == "88"]
n88 = re.search(r"^ALLOC size=88 header\(other=0,tag=0\)-written=True count=(\d+)$", hc, re.M)
if not n88 or [int(a, 16) for a, _ in bad88] != [A("PVmul")]: c.fail("size-88 exceptions %r (want only decref.PVmul)" % bad88)
n40 = re.findall(r"^EXCEPTION \('([^']*)', '0x[0-9a-f]+', 40\)$", hc, re.M)
c.result("pathReach", "%s/%s" % reach); c.result("fe88ok", n88.group(1)); c.result("fe88exceptions", len(bad88))
c.result("size40exceptions", ",".join(sorted(n40)))
c.ok("image %s: path lemma (cuts at the facts edges, callees ldadd4+mi_free, %s/%s reachable, clean); 9 per-site"
     " instructions at facts addresses, complete in their functions; FE size-88 header writes %s ok, 1 exception at decref.PVmul"
     % (sha[:8], reach[0], reach[1], n88.group(1)))
