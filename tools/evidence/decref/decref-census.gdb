set pagination off
set confirm off
python
import gdb, collections
st = {"sealed": False}; inf = gdb.selected_inferior
cnt = collections.Counter(); other = collections.Counter(); total = [0, 0]; B = [None]
def u32(a): return int.from_bytes(inf().read_memory(a, 4).tobytes(), "little")
class D(gdb.Breakpoint):
    def stop(s):
        if B[0] is None: B[0] = int(gdb.parse_and_eval("(unsigned long)&main")) - 0x12e258
        o = int(gdb.parse_and_eval("$x0")); rc = u32(o); h = u32(o + 4)
        tag = h >> 24; nobj = (h >> 16) & 0xff
        ra = (int(gdb.parse_and_eval("$x30")) - B[0])
        total[1 if st["sealed"] else 0] += 1
        if st["sealed"]: cnt[(ra, tag, nobj, rc if rc in (0, 1) else ("mt" if rc >= 0x80000000 else "gt1"))] += 1
        return False
class O(gdb.Breakpoint):
    def stop(s):
        other["post" if st["sealed"] else "pre"] += 1
        return False
D("*lean_dec_ref_cold", internal=True); O("*_ZN4leanL19lean_del_core_otherEP11lean_objecthS1_", internal=True)
def onstop(ev):
    try:
        if int(gdb.parse_and_eval("$x8")) == 277: st["sealed"] = True
    except Exception: pass
def onexit(ev):
    print("DR calls pre=%d post=%d; lean_del_core_other pre=%d post=%d" % (total[0], total[1], other["pre"], other["post"]))
    for (ra, tag, nobj, rc), v in sorted(cnt.items()): print("DR post ret=%#x tag=%d num_objs=%d rc=%s n=%d" % (ra, tag, nobj, rc, v))
gdb.events.stop.connect(onstop); gdb.events.exited.connect(onexit)
gdb.execute("catch syscall 277")
end
run
while 1
continue
end
