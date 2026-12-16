# C1 (reviewer-3): isCanonical code-byte string uniqueness. Usage: python3 -I codepin.py ELF
import sys, hashlib, re
elf = open(sys.argv[1], "rb").read()
print("elf", sys.argv[1], "sha256", hashlib.sha256(elf).hexdigest())
# isCanonical: vaddr 0x1b8e38, 228 bytes, in the R+X PT_LOAD (vaddr 0x12e140 <- file 0x11e140)
off = 0x1b8e38 - 0x10000
code = elf[off:off + 228]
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
