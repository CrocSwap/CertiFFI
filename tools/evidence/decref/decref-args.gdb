set pagination off
set confirm off
python
import gdb, collections
st = {"sealed": False}; tally = collections.Counter(); inf = gdb.selected_inferior
def u32(a): return int.from_bytes(inf().read_memory(a, 4).tobytes(), "little")
SITES = {"lp_secp256k1_Secp256k1_FE_add": ("x0", "x1"), "lp_secp256k1_Secp256k1_FE_half": ("x0",), "lp_secp256k1_Secp256k1_FE_mul": ("x0", "x1"),
         "lp_secp256k1_Secp256k1_Scalar_isCanonical": ("x0",), "lp_secp256k1___private_Secp256k1_ECDSA_0__Secp256k1_ECDSA_highBit": ("x0",),
         "lp_secp256k1_Secp256k1_Scalar_mul": ("x0", "x1")}
class B(gdb.Breakpoint):
    def __init__(s, n): super().__init__("*" + n, internal=True); s.n = n
    def stop(s):
        if not st["sealed"]: return False
        for r in SITES[s.n]:
            o = int(gdb.parse_and_eval("$" + r)) & ((1 << 64) - 1)
            if o & 1: tally[(s.n, r, "boxed-scalar")] += 1; continue
            rc = u32(o); h = u32(o + 4)
            rcc = "0" if rc == 0 else "1" if rc == 1 else "neg(MT)" if rc >= 0x80000000 else ">1"
            tally[(s.n, r, "tag=%d objs=%d rc=%s" % (h >> 24, (h >> 16) & 0xff, rcc))] += 1
        return False
for n in SITES: B(n)
def onstop(ev):
    try:
        if int(gdb.parse_and_eval("$x8")) == 277: st["sealed"] = True
    except Exception: pass
def onexit(ev):
    for (n, r, k), v in sorted(tally.items()): print("ARG %-62s %s %-24s n=%d" % (n.replace("lp_secp256k1_", "")[:62], r, k, v))
gdb.events.stop.connect(onstop); gdb.events.exited.connect(onexit)
gdb.execute("catch syscall 277")
end
run
while 1
continue
end
