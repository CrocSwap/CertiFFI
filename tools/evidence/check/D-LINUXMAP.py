"""R3 evidence check for premise D-LINUXMAP (the recorded parts; the MAIR and page-table-allocation claims are
source-only and stay so).

tools/evidence/linuxmap/:
 (1) root-check-*.txt (the root run): Seccomp 2 and Threads 1 in the status line; TOTAL over ordinary VMAs has
     pages == present, pfnzero 0, pgtable 0, notram 0; the verdict lines ReadDescDisjoint, FetchBacked and Resident
     are True; [vvar] and [vdso] are the only VMAs marked special (excluded).
 (2) linuxmap-*.txt (the dumpable twin): WHOLE-PROCESS states N VMAs with 1 io/pf/mt, the VMA lines agree, and that
     one is [vvar]; the r-xp ELF text VMA's flags include lo and exclude io/pf/mt; every PAGEMAP range has
     present == pages.
 (3) pmd-*.txt: every AnonHugePages / ShmemPmdMapped / FilePmdMapped value is 0 kB.
The image each record was taken on is a result row (the row's evidence names the measured image).
NOT re-checked: the kernel source argument (MAIR_EL1_SET, protection_map, pagetable_alloc), and the [vvar]/[vdso]
PG_table argument.
usage: python3 -I tools/evidence/check/D-LINUXMAP.py [REPO_ROOT]"""
import glob, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _common import Check, EV

c = Check("D-LINUXMAP")
D = os.path.join(EV, "linuxmap")
def one(pat):
    fs = sorted(glob.glob(os.path.join(D, pat)))
    if len(fs) != 1: c.fail("%d files %s" % (len(fs), pat))
    return open(fs[0], encoding="utf-8").read()

rc = one("root-check-*.txt")
st = re.search(r"(?m)^status: .*$", rc)
if not st or not re.search(r"Seccomp:\s*2\b", st.group(0)) or not re.search(r"Threads:\s*1\b", st.group(0)): c.fail("root run status")
m = re.search(r"(?m)^TOTAL over ordinary VMAs: \{'pages': (\d+), 'present': (\d+), 'pfnzero': (\d+), 'pgtable': (\d+), 'notram': (\d+)", rc)
if not m or m.group(1) != m.group(2) or m.group(3, 4, 5) != ("0", "0", "0"): c.fail("root TOTAL %r" % (m.groups() if m else None))
for v in ("ReadDescDisjoint", "FetchBacked", "Resident"):
    if not re.search(r"(?m)^VERDICT %s \(.*\): True\s*$" % v, rc): c.fail("root verdict %s" % v)
special = [l.split()[2] for l in rc.splitlines() if "(special: excluded" in l]
if sorted(special) != ["[vdso]", "[vvar]"]: c.fail("special VMAs %r" % special)
img = set(re.findall(r"/([\w.-]+\.elf)\b", rc))
c.result("rootRun", "%s pages all present; pgtable 0, notram 0; on %s" % (m.group(1), ",".join(sorted(img))))

lm = one("linuxmap-*.txt")
vm = [l for l in lm.splitlines() if l.startswith("VMA ")]
w = re.search(r"(?m)^WHOLE-PROCESS: (\d+) VMAs, (\d+) with io/pf/mt$", lm)
flags = lambda l: l.split("||")[1].split()
iopf = [l for l in vm if {"io", "pf", "mt"} & set(flags(l))]
if not w or int(w.group(1)) != len(vm) or int(w.group(2)) != len(iopf) or len(iopf) != 1 or "[vvar]" not in iopf[0]:
    c.fail("twin VMAs: %r, io/pf/mt %r" % (w.groups() if w else None, iopf))
tx = [l for l in vm if " r-xp " in l and ".elf" in l]
if len(tx) != 1 or "lo" not in flags(tx[0]) or {"io", "pf", "mt"} & set(flags(tx[0])): c.fail("twin text VMA %r" % tx)
pg = re.findall(r"(?m)^PAGEMAP (\w+) range \S+ pages=(\d+) present=(\d+)", lm)
if not pg or any(a != b for _, a, b in pg): c.fail("pagemap %r" % pg)
m2 = re.search(r"twin\d?\.gdb on pinned signer (\w+)", lm)
c.result("twin", "%d VMAs, io/pf only [vvar]; pagemap %s present; on %s" % (len(vm), "/".join(a for _, a, _ in pg), m2.group(1) if m2 else "?"))

pmd = one("pmd-*.txt")
vals = re.findall(r"(?m)^PMD .*\|\| (AnonHugePages|ShmemPmdMapped|FilePmdMapped):\s*(\d+) kB$", pmd)
if not vals or any(v != "0" for _, v in vals): c.fail("PMD values %r" % [x for x in vals if x[1] != "0"][:3])
c.result("pmd", "%d values, all 0 kB" % len(vals))
c.ok("root run verdicts True, twin io/pf only [vvar], pagemap present, no PMD mappings (records taken on %s)" % ",".join(sorted(img)))
