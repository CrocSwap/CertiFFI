#!/usr/bin/env python3
# usage: callsites.py ELF SYMBOL
# Enumerates every way control or an address can reach SYMBOL's entry in a static ELF:
#   (1) every disassembled instruction whose printed operand is the entry address
#       (bl/b/b.cond/cbz/tbz/adr all print their resolved target), split by mnemonic;
#   (2) every ADRP to the entry's page, with the following ADD's resolved address;
#   (3) every .rela.dyn addend equal to the entry (R_AARCH64_RELATIVE function pointers);
#   (4) every 8-byte little-endian copy of the entry in the file, labelled by section
#       (SHF_ALLOC or not);
#   (5) the instruction just before the entry (fallthrough);
#   (6) the PT_GNU_PROPERTY / AArch64 feature note (BTI marking).
import hashlib, re, struct, subprocess, sys

elf, sym = sys.argv[1], sys.argv[2]
run = lambda *a: subprocess.run(a, capture_output=True, text=True, check=True).stdout
data = open(elf, "rb").read()
print("ELF", elf)
print("SHA256", hashlib.sha256(data).hexdigest())
ent = None
for l in run("nm", elf).splitlines():
    p = l.split()
    if len(p) == 3 and p[2] == sym:
        ent = int(p[0], 16)
print("ENTRY %s 0x%x" % (sym, ent))
t = "%x" % ent
dis = run("objdump", "-d", "--no-show-raw-insn", elf).splitlines()
fn, refs, adrp, prev = None, {}, [], None
for i, l in enumerate(dis):
    m = re.match(r"^[0-9a-f]+ <(.*)>:$", l)
    if m:
        fn = m.group(1); continue
    m = re.match(r"^\s+([0-9a-f]+):\s+(\S+)\s*(.*)$", l)
    if not m:
        continue
    a, mn, ops = int(m.group(1), 16), m.group(2), m.group(3)
    if a == ent - 4:
        prev = "%x: %s %s" % (a, mn, ops)
    if re.search(r"(^|[\s,])%s\b" % t, ops) and a != ent:
        refs.setdefault(mn, []).append((a, fn))
    m2 = re.match(r"(x\d+), ([0-9a-f]+)\b", ops)
    if mn == "adrp" and m2 and int(m2.group(2), 16) == ent & ~0xfff:
        nxt = re.match(r"^\s+[0-9a-f]+:\s+add\s+(x\d+), (x\d+), #0x([0-9a-f]+)", dis[i + 1])
        res = (ent & ~0xfff) + int(nxt.group(3), 16) if nxt and nxt.group(2) == m2.group(1) else None
        adrp.append((a, fn, res))
print("(1) operand refs to 0x%s:" % t)
for mn, xs in sorted(refs.items()):
    print("  %s: %d" % (mn, len(xs)))
    for a, f in xs:
        print("    0x%x in <%s>" % (a, f))
print("(2) ADRP to page 0x%x: %d" % (ent & ~0xfff, len(adrp)))
for a, f, r in adrp:
    print("    0x%x in <%s> -> %s%s" % (a, f, "0x%x" % r if r is not None else "?",
          "  ** ENTRY **" if r == ent else ""))
rela = [l for l in run("readelf", "-rW", elf).splitlines()
        if re.search(r"\b0*%s\s*$" % t, l)]
print("(3) RELA entries with addend 0x%s: %d" % (t, len(rela)))
for l in rela:
    print("   ", l.strip())
secs = []
for l in run("readelf", "-SW", elf).splitlines():
    m = re.match(r"^\s*\[\s*\d+\]\s+(\S+)\s+\S+\s+[0-9a-f]+\s+([0-9a-f]+)\s+([0-9a-f]+)\s+\S+\s*(\S*)", l)
    if m:
        secs.append((m.group(1), int(m.group(2), 16), int(m.group(3), 16), "A" in m.group(4)))
v = struct.pack("<Q", ent)
hits = [j for j in range(len(data) - 7) if data[j:j + 8] == v]
print("(4) 8-byte copies of 0x%s in file: %d" % (t, len(hits)))
for j in hits:
    s = [x for x in secs if x[1] <= j < x[1] + x[2]]
    print("    file 0x%x in %s" % (j, ("%s (alloc=%s)" % (s[0][0], s[0][3])) if s else "no section"))
print("(5) instruction before entry:", prev)
ph = run("readelf", "-lW", elf)
notes = run("readelf", "-nW", elf)
print("(6) PT_GNU_PROPERTY present:", "GNU_PROPERTY" in ph,
      "| AArch64 feature note:", [l.strip() for l in notes.splitlines() if "AArch64" in l] or "none")
