set pagination off
set confirm off
python
import gdb, struct
DEPTH = 16384
PRE_LIMIT = 3000
phase = ["pre"]; pre_calls = [0]
PAT = b"\xa5" * DEPTH
stats = {(p, n): [0, 0] for p in ("pre", "post") for n in ("*lean_alloc_small_object_core", "*lean_free_object")}
slow = [0]
class Ret(gdb.FinishBreakpoint):
    def __init__(self, name, sp):
        super().__init__(gdb.newest_frame(), internal=True); self.name, self.sp, self.ph = name, sp, phase[0]
    def stop(self):
        inf = gdb.selected_inferior()
        buf = bytes(inf.read_memory(self.sp - DEPTH, DEPTH))
        k = 0
        while k < DEPTH and buf[k] == 0xa5: k += 1
        used = DEPTH - k
        s = stats[(self.ph, self.name)]; s[0] += 1
        if used > s[1]:
            s[1] = used; print("HWM-NEW %s %s %d slow=%d" % (self.ph, self.name, used, slow[0]), flush=True)
        return False
    def out_of_scope(self): pass
class Entry(gdb.Breakpoint):
    def stop(self):
        if phase[0] == "pre":
            pre_calls[0] += 1
            if pre_calls[0] > PRE_LIMIT: return False
        sp = int(gdb.parse_and_eval("$sp"))
        gdb.selected_inferior().write_memory(sp - DEPTH, PAT)
        Ret(self.location, sp)
        return False
class Slow(gdb.Breakpoint):
    def stop(self): slow[0] += 1; return False
class Seal(gdb.Breakpoint):
    pass
def on_stop(ev):
    pass
Entry("*lean_alloc_small_object_core", internal=True)
Entry("*lean_free_object", internal=True)
Slow("_Z18_mi_malloc_genericP10mi_theap_smmPP9mi_page_s", internal=True)
def report(ev):
    for (p, n), (c, m) in stats.items(): print("HWM %s %s calls=%d max_bytes_below_caller_sp=%d" % (p, n, c, m))
    print("HWM pre-seal entries seen=%d (measured first %d)" % (pre_calls[0], PRE_LIMIT))
    print("HWM _mi_malloc_generic hits=%d" % slow[0])
gdb.events.exited.connect(report)
gdb.execute("catch syscall 277")
def seal_stop(ev):
    if isinstance(ev, gdb.SignalEvent): return
    if phase[0] == "pre" and int(gdb.parse_and_eval("$x8")) == 277:
        phase[0] = "post"; print("HWM-SEAL seccomp entered; pre entries=%d" % pre_calls[0], flush=True)
gdb.events.stop.connect(seal_stop)
end
run
while 1
continue
end
quit
