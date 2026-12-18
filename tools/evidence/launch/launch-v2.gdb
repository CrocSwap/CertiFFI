set pagination off
set confirm off
set disable-randomization off
set startup-with-shell off
unset environment LINES
unset environment COLUMNS
python
import gdb, struct, hashlib
F = "/home/doug/fleet/rw/linuxmap-root/bin/signer-v2.elf"
d = open(F, "rb").read()
print("LAUNCH elf sha256 %s" % hashlib.sha256(d).hexdigest())
WANT = "d69f2a7503ffc80b2791ba390ec78c6538e89d38c40c60d930692f6e838d607b"   # reviewer-2 LOW-1 (D2466): assert, not only print
if hashlib.sha256(d).hexdigest() != WANT: raise gdb.GdbError("LAUNCH image sha mismatch: not the pinned v2 image")
e_entry, phoff = struct.unpack_from("<QQ", d, 24); phentsz, phnum = struct.unpack_from("<HH", d, 54)
loads = []; interp = False
for i in range(phnum):
    t, fl, off, va, pa, fsz, msz, al = struct.unpack_from("<IIQQQQQQ", d, phoff + i * phentsz)
    if t == 1: loads.append((off, va, fsz, msz))
    if t == 3: interp = True
print("LAUNCH e_entry %#x, PT_INTERP %s, PT_LOADs %s" % (e_entry, interp, [(hex(a), hex(b), hex(c), hex(e)) for a, b, c, e in loads]))
gdb.execute("starti")
inf = gdb.selected_inferior()
pc = int(gdb.parse_and_eval("$pc")) & (2**64 - 1)
base = pc - e_entry
print("LAUNCH first instruction pc %#x, base = pc - e_entry = %#x (page aligned: %s)" % (pc, base, base % 4096 == 0))
ok = True
for off, va, fsz, msz in loads:
    m = bytes(inf.read_memory(base + va, msz))
    fm = m[:fsz] == d[off:off + fsz]; tz = m[fsz:] == bytes(msz - fsz)
    ok &= fm and tz
    print("LAUNCH seg vaddr %#x: file bytes equal %s (%#x B); tail [filesz,memsz) zero %s (%#x B)" % (va, fm, fsz, tz, msz - fsz))
sp = int(gdb.parse_and_eval("$sp")) & (2**64 - 1)
argc = struct.unpack("<Q", bytes(inf.read_memory(sp, 8)))[0]
envp0 = struct.unpack("<Q", bytes(inf.read_memory(sp + 8 * (argc + 2), 8)))[0]
envs=[]
k=0
while True:
    p=struct.unpack("<Q", bytes(inf.read_memory(sp + 8 * (argc + 2 + k), 8)))[0]
    if p == 0: break
    envs.append(bytes(inf.read_memory(p, 64)).split(b"\0")[0].decode(errors="replace")); k += 1
print("LAUNCH env strings: %s" % envs)
print("LAUNCH argc %d; envp[0] %s" % (argc, "NULL (empty environment)" if envp0 == 0 else hex(envp0)))
print("LAUNCH ALL-SEGMENTS-MATCH %s" % ok)
gdb.execute("kill")
end
