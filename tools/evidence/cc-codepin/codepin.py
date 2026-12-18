# C1 (reviewer-3): isCanonical code-byte string uniqueness. Usage: python3 -I codepin.py ELF [FACTS_TSV]
# The function's file offset and size come from the generated facts table (default tools/facts/signer.tsv:
# isCanonical.fileoff, isCanonicalSize) and the ELF must be the facts' pinned image (sha row); no image literals.
import sys, hashlib, re, os
elf = open(sys.argv[1], "rb").read()
ft = sys.argv[2] if len(sys.argv) > 2 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "facts", "signer.tsv")
F = {}
for l in open(ft, encoding="utf-8"):
    c = l.rstrip("\n").split("\t")
    if len(c) >= 2 and not l.startswith("#"): F[c[0]] = c[1]
sha = hashlib.sha256(elf).hexdigest()
print("elf", sys.argv[1], "sha256", sha)
want = [v for k, v in F.items() if k == "sha"]
if want and int(want[0], 16) != int(sha, 16): sys.exit("ELF is not the facts table's pinned image %s" % want[0])
off, size = int(F["isCanonical.fileoff"], 16), int(F["isCanonicalSize"], 16)
print("facts", ft, "isCanonical.fileoff", hex(off), "isCanonicalSize", size)
code = elf[off:off + size]
print("code sha256", hashlib.sha256(code).hexdigest(), "first word %08x" % int.from_bytes(code[:4], "little"))
hits = [m.start() for m in re.finditer(re.escape(code), elf)]
print("occurrences in whole ELF file:", len(hits), [hex(h) for h in hits])
# also: longest-prefix uniqueness (how many bytes are needed)
for n in (16, 32, 64, 128):
    print("prefix", n, "B occurrences:", len([m for m in re.finditer(re.escape(code[:n]), elf)]))
# [vdso] of this process (same kernel as the signer runs on)
maps = open("/proc/self/maps").read().splitlines()
v = [l for l in maps if l.endswith("[vdso]")]
lo, hi = [int(x, 16) for x in v[0].split()[0].split("-")]
with open("/proc/self/mem", "rb") as m:
    m.seek(lo); vd = m.read(hi - lo)
print("vdso", hex(hi - lo), "bytes sha256", hashlib.sha256(vd).hexdigest())
print("occurrences in [vdso]:", vd.count(code), "; of 16-byte prefix:", vd.count(code[:16]))
print("exec mappings of this probe process (for shape):", [l.split()[-1] for l in maps if " r-xp " in l or " --xp " in l])
