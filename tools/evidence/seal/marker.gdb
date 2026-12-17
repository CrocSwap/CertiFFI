set pagination off
set confirm off
python
import gdb, collections
st = {"sealed": False}; tally = collections.Counter(); BASE = [None]
inf = gdb.selected_inferior
def rd(a): return int.from_bytes(inf().read_memory(a, 8).tobytes(), "little")
class B(gdb.Breakpoint):
    def stop(s):
        if BASE[0] is None:
            BASE[0] = int(gdb.parse_and_eval("(unsigned long)&main")) - 0x12e258
        b = BASE[0]; fp = int(gdb.parse_and_eval("$x29")); seen = set()
        lr = int(gdb.parse_and_eval("$x30")) - b
        if lr in (0x12e81c, 0x12e91c): seen.add(lr)
        for _ in range(200):
            if fp == 0 or fp & 7: break
            try: ret = rd(fp + 8); nxt = rd(fp)
            except Exception: break
            if ret - b in (0x12e81c, 0x12e91c, 0x12e2b4, 0x12e298): seen.add(ret - b)
            if nxt <= fp: break
            fp = nxt
        key = ("post" if st["sealed"] else "pre", tuple(sorted(hex(x) for x in seen)))
        tally[key] += 1
        return False
B("*lp_secp256k1_Secp256k1_Words_lessThanBit", internal=True)
def onstop(ev):
    try:
        if int(gdb.parse_and_eval("$x8")) == 277: st["sealed"] = True
    except Exception: pass
def onexit(ev):
    for k, v in sorted(tally.items()): print("MARK seal=%s chain-markers=%s entries=%d" % (k[0], ",".join(k[1]) or "none", v))
gdb.events.stop.connect(onstop); gdb.events.exited.connect(onexit)
gdb.execute("catch syscall 277")
end
run
while 1
continue
end
