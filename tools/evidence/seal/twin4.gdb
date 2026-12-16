set pagination off
set confirm off
python
import gdb
st = {"sealed": False, "done": False, "dumpfix": 0}
def regions(pid, addrs):
    out = []; cur = None
    for l in open("/proc/%d/smaps" % pid):
        p = l.split()
        if "-" in p[0] and len(p[0].split("-")) == 2 and all(c in "0123456789abcdef-" for c in p[0]):
            lo, hi = [int(x, 16) for x in p[0].split("-")]
            cur = (lo, hi, l.strip()); keep = any(lo <= a < hi for a in addrs)
            if keep: out.append(l.rstrip())
        elif keep and p[0] in ("VmFlags:", "THPeligible:", "Locked:", "Rss:", "AnonHugePages:", "MMUPageSize:"):
            out.append("    " + l.strip())
    return out
class E(gdb.Breakpoint):
    def stop(self):
        if not st["sealed"] or st["done"]: return False
        st["done"] = True
        r = {n: int(gdb.parse_and_eval("$" + n)) & 0xffffffffffffffff for n in ("pc", "x0", "x1", "x30", "sp")}
        pid = gdb.selected_inferior().pid
        print("TWIN post-seal card entry: pc=%#x x0=%#x x1=%#x x30=%#x" % (r["pc"], r["x0"], r["x1"], r["x30"]))
        for l in regions(pid, [r["pc"], r["x0"], r["x1"], r["x30"]]): print("SMAPS " + l)
        import struct
        print("STATUS " + " | ".join(l.strip() for l in open("/proc/%d/status" % pid) if l.split(":")[0] in ("VmPTE", "VmLck", "VmRSS", "VmPin")))
        cur = None; flagged = 0; nv = 0
        for l in open("/proc/%d/smaps" % pid):
            p = l.split()
            if len(p[0].split("-")) == 2 and all(c in "0123456789abcdef-" for c in p[0]): cur = l.strip(); nv += 1
            elif p[0] in ("FilePmdMapped:", "AnonHugePages:", "ShmemPmdMapped:"):
                print("PMD " + cur + "  || " + p[0] + " " + p[1] + " kB")
            elif p[0] == "THPeligible:":
                print("THPE " + cur + "  || THPeligible " + p[1])
            elif p[0] == "VmFlags:":
                print("VMA " + cur + "  || " + " ".join(p[1:]))
                if set(p[1:]) & {"io", "pf", "mt"}: flagged += 1
        print("WHOLE-PROCESS: %d VMAs, %d with io/pf/mt" % (nv, flagged))
        pm = open("/proc/%d/pagemap" % pid, "rb")
        for n in ("pc", "x0", "x1"):
            va = r[n] & ~0xfff
            for l in open("/proc/%d/maps" % pid):
                lo, hi = [int(x, 16) for x in l.split()[0].split("-")]
                if lo <= va < hi: break
            pres = notp = pfnz = 0
            for a in range(lo, hi, 4096):
                pm.seek(a // 4096 * 8); e = struct.unpack("<Q", pm.read(8))[0]
                if e >> 63 & 1: pres += 1
                else: notp += 1
                if e & ((1 << 55) - 1) == 0: pfnz += 1
            print("PAGEMAP %s range %#x-%#x pages=%d present=%d not-present=%d pfn-field-zero=%d" % (n, lo, hi, (hi - lo) // 4096, pres, notp, pfnz))
        return False
E("*lp_secp256k1_Secp256k1_Words_lessThanBit", internal=True)
def onstop(ev):
    try:
        x8 = int(gdb.parse_and_eval("$x8"))
    except Exception: return
    if x8 == 167:
        a0 = int(gdb.parse_and_eval("$x0")); a1 = int(gdb.parse_and_eval("$x1"))
        if a0 == 42: print("PRCTL PR_GET_THP_DISABLE seen")
        if a0 == 41: print("PRCTL PR_SET_THP_DISABLE(%d)" % a1)
        if a0 == 4 and a1 == 0:
            gdb.execute("set $x1 = 1"); st["dumpfix"] += 1; print("TWIN: PR_SET_DUMPABLE(0) -> rewritten to (1)")
    if x8 == 277: st["sealed"] = True
gdb.events.stop.connect(onstop)
gdb.execute("catch syscall 167")
gdb.execute("catch syscall 277")
end
run
while 1
continue
end
