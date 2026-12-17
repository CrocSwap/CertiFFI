"""R3 evidence check for premise D-DATASLOT (Doug 16:33Z; D2177: no literal image constants).

Re-checks the static parts of the evidence against the pinned image named by the generated facts table:
 (1) the image at tools/images.tsv for @facts:Signer.sha hashes to it;
 (2) readelf: the R_AARCH64_RELATIVE reloc at @facts:Signer.dataSlot has addend @facts:Signer.dataSlot.value;
     that value lies in a read-only, non-exec PT_LOAD; the slot lies in a writable PT_LOAD and outside GNU_RELRO;
 (3) store census (slotstores.py): 0 stores, 0 escapes, every address formation is a load of a GOT word, and
     every such word lies inside GNU_RELRO.
The strace/gdb measurements of the evidence (post-seal mprotect/mmap counts) are logs of runs, not re-run here.
Exit 0 iff every check holds. usage: python3 -I tools/evidence/check/D-DATASLOT.py [REPO_ROOT]"""
import hashlib, os, re, subprocess, sys

root = sys.argv[1] if len(sys.argv) > 1 else "."
def fail(msg): sys.exit("D-DATASLOT: FAIL: " + msg)

F = {}
for l in open(os.path.join(root, "tools/facts/signer.tsv")).read().splitlines()[1:]:
    f = l.split("\t"); F[f[0]] = f[1]
for k in ("sha", "dataSlot", "dataSlot.value"):
    if k not in F: fail("fact %s missing" % k)
sha, slot, value = F["sha"].removeprefix("0x"), int(F["dataSlot"], 16), int(F["dataSlot.value"], 16)

img = None
for l in open(os.path.join(root, "tools/images.tsv")).read().splitlines()[1:]:
    h, p = l.split("\t")[:2]
    if h == sha: img = os.path.expanduser(p)
if img is None: fail("image %s not in tools/images.tsv" % sha[:8])
if hashlib.sha256(open(img, "rb").read()).hexdigest() != sha: fail("image hash mismatch: %s" % img)

def run(*a): return subprocess.run(list(a), capture_output=True, text=True, check=True).stdout
rel = [l.split() for l in run("readelf", "-rW", img).splitlines() if "R_AARCH64_RELATIVE" in l]
at = [r for r in rel if int(r[0], 16) == slot]
if len(at) != 1 or int(at[0][-1], 16) != value: fail("RELATIVE reloc at the slot: %r" % at)

loads, relro = [], None
for l in run("readelf", "-lW", img).splitlines():
    f = l.split()
    if f and f[0] in ("LOAD", "GNU_RELRO"):
        va, memsz, flags = int(f[2], 16), int(f[5], 16), " ".join(f[6:-1])
        if f[0] == "LOAD": loads.append((va, va + memsz, flags))
        else: relro = (va, va + memsz)
def seg(a): return [s for s in loads if s[0] <= a < s[1]]
sv, ss = seg(value), seg(slot)
if len(sv) != 1 or sv[0][2] != "R": fail("value not in exactly one R-only PT_LOAD: %r" % sv)
if len(ss) != 1 or "W" not in ss[0][2]: fail("slot not in exactly one writable PT_LOAD: %r" % ss)
if relro is None or relro[0] <= slot < relro[1]: fail("slot inside GNU_RELRO %r" % (relro,))

here = os.path.dirname(os.path.abspath(__file__))
out = run("python3", "-I", os.path.join(here, "..", "s36", "slotstores.py"), img, hex(slot))
m = re.search(r"RELATIVE addend = slot\): \[(.*)\]", out)
got = [int(x.strip(" '"), 16) for x in m.group(1).split(",") if x.strip()] if m else []
if not got: fail("no GOT word holds the slot address (census output changed?)")
if any(not (relro[0] <= g < relro[1]) for g in got): fail("GOT word outside GNU_RELRO: %r" % got)
hits = [l for l in out.splitlines() if l.startswith("0x")]
bad = [l for l in hits if "STORE" in l or "ESCAPE" in l]
forms = [l for l in hits if "address formed" in l]
if bad: fail("%d store/escape lines: %s" % (len(bad), bad[:3]))
if not forms or any("load of a word holding the slot address" not in l for l in forms):
    fail("address formations other than GOT-word loads: %r" % forms)
print("D-DATASLOT: OK image %s slot/value/RELRO checked; census %d formations (all GOT loads), %d loads, 0 stores,"
      " 0 escapes" % (sha[:8], len(forms), sum(1 for l in hits if "[load]" in l)))
