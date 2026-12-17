set pagination off
set confirm off
set disable-randomization off
python
import gdb
st = {"fix": 0}
def onstop(ev):
    try: x8 = int(gdb.parse_and_eval("$x8"))
    except Exception: return
    if x8 == 167 and int(gdb.parse_and_eval("$x0")) == 4 and int(gdb.parse_and_eval("$x1")) == 0:
        gdb.execute("set $x1 = 1"); st["fix"] += 1
    if x8 == 277:
        pid = gdb.selected_inferior().pid
        rows = []
        for l in open("/proc/%d/maps" % pid):
            p = l.split(); lo, hi = (int(x, 16) for x in p[0].split("-"))
            rows.append((lo, hi, p[5] if len(p) > 5 else ""))
        rows.sort()
        stk = [r for r in rows if r[2] == "[stack]"][0]
        below = [r for r in rows if r[1] <= stk[0]][-1]
        lim = [l for l in open("/proc/%d/limits" % pid) if l.startswith("Max stack size")][0].split()
        print("GAP twin(dumpable rewritten %d) stack=[%#x,%#x) %d KiB; highest mapping below the stack: [%#x,%#x) %s; gap from stack top = %d MiB; gap below [stack] = %d MiB; RLIMIT_STACK soft=%s" % (
            st["fix"], stk[0], stk[1], (stk[1]-stk[0])>>10, below[0], below[1], below[2] or "anon", (stk[1]-below[1])>>20, (stk[0]-below[1])>>20, lim[3]))
gdb.events.stop.connect(onstop)
end
catch syscall 167 277
run
while 1
continue
end
