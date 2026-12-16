set pagination off
set confirm off
python
import gdb, collections
# lane CC (D1976), D-DECREF (C) stack bound: high-water below the caller SP of lean_dec_ref_cold,
# method of D-ALLOCSTACK s35b/hwm.gdb (paint 16 KiB with 0xa5 at the exact entry, scan at return).
DEPTH = 16384
PRE_LIMIT = 3000
PAT = b"\xa5" * DEPTH
phase = ["pre"]; pre_calls = [0]; B = [None]
stats = {"pre": [0, 0], "post": [0, 0]}
bysite = collections.defaultdict(lambda: [0, 0])   # post-seal: ret offset -> [calls, max]
deloth = {"pre": 0, "post": 0}
SITES = {0x1b8f18: "isCanonical 0x1b8f14", 0x1cde78: "highBit 0x1cde74", 0x1cde9c: "highBit 0x1cde98",
         0x1317a8: "FE_add 0x1317a4", 0x132a30: "FE_half 0x132a2c", 0x132f7c: "FE_mul 0x132f78"}
class Ret(gdb.FinishBreakpoint):
    def __init__(self, sp, ra):
        super().__init__(gdb.newest_frame(), internal=True); self.sp, self.ph, self.ra = sp, phase[0], ra
    def stop(self):
        buf = bytes(gdb.selected_inferior().read_memory(self.sp - DEPTH, DEPTH))
        k = 0
        while k < DEPTH and buf[k] == 0xa5: k += 1
        used = DEPTH - k
        s = stats[self.ph]; s[0] += 1
        if used > s[1]:
            s[1] = used; print("HWM-NEW %s %d ret=%#x" % (self.ph, used, self.ra), flush=True)
        if self.ph == "post":
            b = bysite[self.ra]; b[0] += 1; b[1] = max(b[1], used)
        return False
    def out_of_scope(self): pass
class Entry(gdb.Breakpoint):
    def stop(self):
        if B[0] is None: B[0] = int(gdb.parse_and_eval("(unsigned long)&main")) - 0x12e258
        if phase[0] == "pre":
            pre_calls[0] += 1
            if pre_calls[0] > PRE_LIMIT: return False
        sp = int(gdb.parse_and_eval("$sp"))
        ra = int(gdb.parse_and_eval("$x30")) - B[0]
        gdb.selected_inferior().write_memory(sp - DEPTH, PAT)
        Ret(sp, ra)
        return False
class Oth(gdb.Breakpoint):
    def stop(self): deloth[phase[0]] += 1; return False
Entry("*lean_dec_ref_cold", internal=True)
Oth("*_ZN4leanL19lean_del_core_otherEP11lean_objecthS1_", internal=True)
def report(ev):
    for p in ("pre", "post"): print("HWM %s lean_dec_ref_cold calls=%d max_bytes_below_caller_sp=%d" % (p, stats[p][0], stats[p][1]))
    print("HWM pre-seal entries seen=%d (measured first %d); lean_del_core_other pre=%d post=%d" % (pre_calls[0], PRE_LIMIT, deloth["pre"], deloth["post"]))
    for ra, (c, m) in sorted(bysite.items(), key=lambda kv: -kv[1][1])[:12]:
        print("HWM post site ret=%#x %s calls=%d max=%d" % (ra, SITES.get(ra, ""), c, m))
    for ra, name in SITES.items():
        c, m = bysite.get(ra, [0, 0]); print("HWM D-DECREF site %s calls=%d max=%d" % (name, c, m))
gdb.events.exited.connect(report)
gdb.execute("catch syscall 277")
def seal_stop(ev):
    if isinstance(ev, gdb.SignalEvent): return
    try:
        if phase[0] == "pre" and int(gdb.parse_and_eval("$x8")) == 277:
            phase[0] = "post"; print("HWM-SEAL seccomp entered; pre entries=%d" % pre_calls[0], flush=True)
    except Exception: pass
gdb.events.stop.connect(seal_stop)
end
run
while 1
continue
end
quit
