set pagination off
set confirm off
python
import gdb, collections
inf = gdb.selected_inferior
st = {"sealed": False, "rseq": None, "rlen": None, "sig": None, "nreg": 0}
res = collections.Counter(); first = {}
def rd(a, n): return int.from_bytes(inf().read_memory(a, n).tobytes(), "little")
def vmas(pid):
    out = []
    for l in open("/proc/%d/maps" % pid):
        p = l.split(); lo, hi = [int(x, 16) for x in p[0].split("-")]
        out.append((lo, hi, p[1], p[5] if len(p) > 5 else ""))
    return out
class E(gdb.Breakpoint):
    def stop(s):
        if not st["sealed"]: return False
        pid = inf().pid; a = st["rseq"]
        cs = rd(a + 8, 8); cpu_start = rd(a, 4); cpu = rd(a + 4, 4); flags = rd(a + 16, 4)
        V = vmas(pid); hit = [v for v in V if v[0] <= a < v[1]][0]
        special = [v for v in V if v[3] in ("[vvar]", "[vdso]", "[vvar_vclock]")]
        disj = all(not (v[0] < a + st["rlen"] and a < v[1]) for v in special)
        thr = int([l.split()[1] for l in open("/proc/%d/status" % pid) if l.startswith("Threads:")][0])
        sp = int(gdb.parse_and_eval("$sp")) & ((1 << 64) - 1); x0 = int(gdb.parse_and_eval("$x0")) & ((1 << 64) - 1); x1 = int(gdb.parse_and_eval("$x1")) & ((1 << 64) - 1)
        Fdisj = not any(a <= p < a + st["rlen"] or p <= a < p + 40 for p in (x0, x1))
        key = (cs == 0, flags, disj, thr, hit[3] or "anon", hit[2], Fdisj)
        res[key] += 1
        if key not in first: first[key] = (hex(a), cpu_start, cpu, hex(hit[0]), hex(hit[1]), [(hex(v[0]), hex(v[1]), v[3]) for v in special])
        return False
E("*lp_secp256k1_Secp256k1_Words_lessThanBit", internal=True)
def onstop(ev):
    try: x8 = int(gdb.parse_and_eval("$x8"))
    except Exception: return
    if x8 == 167 and int(gdb.parse_and_eval("$x0")) == 4 and int(gdb.parse_and_eval("$x1")) == 0:
        gdb.execute("set $x1 = 1"); print("RSEQ twin: PR_SET_DUMPABLE(0) rewritten to (1) for /proc reads")
    if x8 == 293 and st["rseq"] is None or (x8 == 293):
        st["nreg"] += 1
        if st["rseq"] is None:
            st["rseq"] = int(gdb.parse_and_eval("$x0")); st["rlen"] = int(gdb.parse_and_eval("$x1")); st["sig"] = int(gdb.parse_and_eval("$x3")) & 0xffffffff
            print("RSEQ registration (pre-seal=%s): area=%#x len=%d flags=%d sig=%#x" % (not st["sealed"], st["rseq"], st["rlen"], int(gdb.parse_and_eval("$x2")), st["sig"]))
    if x8 == 277: st["sealed"] = True
def onexit(ev):
    print("RSEQ syscall stops (entry+exit pairs counted separately): %d" % st["nreg"])
    for k, v in res.items():
        print("RSEQ post-seal entries=%d rseq_cs==0:%s flags=%d disjoint-from-vvar/vdso:%s Threads=%d area-in=%s(%s) disjoint-from-card-objects(x0,x1):%s" % ((v,) + k))
        print("    sample: area=%s cpu_id_start=%d cpu_id=%d vma=%s-%s specials=%s" % first[k])
gdb.events.stop.connect(onstop); gdb.events.exited.connect(onexit)
gdb.execute("catch syscall 167"); gdb.execute("catch syscall 293"); gdb.execute("catch syscall 277")
end
run
while 1
continue
end
