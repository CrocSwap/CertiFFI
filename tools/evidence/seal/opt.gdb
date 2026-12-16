set pagination off
set confirm off
catch syscall 277
run
python
import gdb
inf = gdb.selected_inferior()
base = int(gdb.parse_and_eval("(unsigned long)&_ZL10mi_options"))
# find stride: struct {long value; int init; int option; const char* name; const char* legacy;}
for stride in (32, 40):
    names = []
    for i in range(26):
        a = base + i*stride
        val = int.from_bytes(inf.read_memory(a, 8).tobytes(), "little", signed=True)
        opt = int.from_bytes(inf.read_memory(a+12, 4).tobytes(), "little")
        p = int.from_bytes(inf.read_memory(a+16, 8).tobytes(), "little")
        try: nm = gdb.parse_and_eval("(const char*)%d" % p).string(length=40)
        except Exception: nm = "?"
        names.append((i, opt, nm, val))
    if all(o == i for i, o, _, _ in names[:24]):
        print("stride", stride)
        for i, o, nm, val in names: print("OPT %2d %-28s value-at-seal=%d" % (i, nm.split(chr(0))[0], val))
        break
end
kill
