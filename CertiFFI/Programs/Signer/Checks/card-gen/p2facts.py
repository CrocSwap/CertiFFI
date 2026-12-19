#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""tools/card-gen/p2facts.py: sve-b P2 (AllocSmallIn), ONE-LEVEL decided facts over the image words.

From the sha-pinned v2 image and the sha-pinned mimalloc function set (runtime-arch, name+size
matched), emit DEFS (named data + Bool checks) and PROOFS (each check `= true` by decide +kernel):
  * no SVC in the mimalloc functions; every BLR/BR there is at a listed site (`blrSites`, DATA);
  * every BL/B leaving mimalloc lands on a v2_pool_* entry, a listed helper (`helperTargets`,
    DATA: no claim about what a helper does), or `syscall` from a listed site whose `W0` is set
    by `MOVZ W0, #nr` (nr in `syscallNrsNonMem`) with only Rd!=0 data-processing / no-writeback
    stores between; no branch lands inside such a window; no conditional branch leaves mimalloc;
  * the v2_pool_* functions have no SVC, no BLR/BR, and leave only to __errno_location;
  * no forbidden entry (__mmap, __munmap, __mprotect, __madvise, mremap, ...) is allowed.
Words are read from `SignerFacts.seg1` (the image's executable PT_LOAD data), chunk by chunk.
Python pre-checks the same facts and refuses; Lean re-decides them.

  python3 -I tools/card-gen/p2facts.py SPEC.py
SPEC: elf, sha256, first_func, last_func, exclude, funcs_sha256, seg ("seg1"), seg_vaddr_name ("Facts.load1Vaddr"),
  pool_syms, helper_syms, syscall_sym, syscall_nrs, forbidden_syms, errno_sym, ns, defs_module,
  proofs_module, defs_path, proofs_path, signerfacts_module, signerfacts_ns
"""
import hashlib, importlib.util, os, struct, sys, textwrap

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cardgen import Refuse  # noqa: E402
import factsloc  # noqa: E402

M32 = 0xFFFFFFFF


def is_svc(w):
    return w & 0xFFE0001F == 0xD4000001


def is_brreg(w):
    return w & 0xFFFFFC1F in (0xD63F0000, 0xD61F0000)


def b26(a, w):
    if w >> 26 in (0x25, 0x05):
        i = w & 0x3FFFFFF
        return a + 4 * (i - 0x4000000 if i >= 0x2000000 else i)
    return None


def cond(a, w):
    if w & 0xFF000010 == 0x54000000 or w & 0x7E000000 == 0x34000000:
        i = (w >> 5) & 0x7FFFF
        return a + 4 * (i - 0x80000 if i >= 0x40000 else i)
    if w & 0x7E000000 == 0x36000000:
        i = (w >> 5) & 0x3FFF
        return a + 4 * (i - 0x4000 if i >= 0x2000 else i)
    return None


def safe(w):
    """x0-preserving: data-processing (imm or reg) with Rd != 0, or a store without writeback
    (unsigned-offset STR*, or unscaled STUR*). Both store masks require opc = 00 (a store): the
    sign-extending loads LDRS* / LDURS* (opc = 1x, burn-3 MED-1) and PRFM are not safe."""
    dp = (w >> 25) & 0xE == 0x8 or (w >> 25) & 0x7 == 0x5
    st = w & 0x3BC00000 == 0x39000000 or w & 0x3BE00C00 == 0x38000000
    return (dp and w & 0x1F != 0) or st


def main(spec, emit=True, *, image=None):
    s = importlib.util.spec_from_file_location("spec", spec)
    m = importlib.util.module_from_spec(s)
    s.loader.exec_module(m)
    d = image if image is not None else open(m.elf, "rb").read()
    if hashlib.sha256(d).hexdigest() != m.sha256:
        raise Refuse("not the pinned ELF")
    img = factsloc.Img(d)
    first, last = (img.sym(n, func=True)[0] for n in (m.first_func, m.last_func))
    fns = [(a, size, n) for a, size, n, kind in img.sized
           if kind == 2 and first <= a <= last and n not in m.exclude]
    names = sorted(n for _, _, n in fns)
    digest = hashlib.sha256("".join(n + "\n" for n in names).encode()).hexdigest()
    if not names or len(set(names)) != len(names) or digest != m.funcs_sha256:
        raise Refuse("unexpected mimalloc function set")
    fns.sort()
    lo, hi = fns[0][0], fns[-1][0] + fns[-1][1]
    gaps = [(fns[i][0] + fns[i][1], fns[i + 1][0]) for i in range(len(fns) - 1)
            if fns[i][0] + fns[i][1] != fns[i + 1][0]]
    if any(b < a for a, b in gaps) or len(gaps) > 1:
        raise Refuse(f"mimalloc functions overlap or have {len(gaps)} gaps (expect <= 1)")
    glo, ghi = gaps[0] if gaps else (hi, hi)
    inmi = lambda a: lo <= a < hi and not (glo <= a < ghi)
    ent = lambda n: img.sym(n, func=True)[0]
    pool = [(n, ent(n), img.sym(n, func=True)[1]) for n in m.pool_syms]
    helpers = [(n, ent(n)) for n in m.helper_syms]
    sysc, errno = ent(m.syscall_sym), ent(m.errno_sym)
    forb = []
    for n in m.forbidden_syms:
        xs = [x for x in img.syms.get(n, []) if x[2] == 2]
        if xs and xs[0][0] in [x for _, x in forb]:   # an alias of an entry already listed
            forb = [(f"{k}={n}" if x == xs[0][0] else k, x) for k, x in forb]
        elif xs:
            forb.append((n, xs[0][0]))
    allowed = {a for _, a, _ in pool} | {a for _, a in helpers} | {sysc}
    if any(a in allowed or inmi(a) for _, a in forb):
        raise Refuse("a forbidden entry is allowed or inside mimalloc")
    word = lambda a: struct.unpack("<I", img.read(a, 4))[0]
    # syscall sites: the BL; the nearest preceding MOVZ W0 with only safe words between
    sites, blrs = [], []
    for a in range(lo, hi, 4):
        if not inmi(a):
            continue
        w = word(a)
        if is_svc(w):
            raise Refuse(f"SVC in mimalloc at {a:#x}")
        if is_brreg(w):
            blrs.append(a)
        if b26(a, w) == sysc:
            k = a - 4
            while inmi(k) and safe(word(k)) and word(k) & 0xFFE0001F != 0x52800000:
                k -= 4
            nr = (word(k) >> 5) & 0xFFFF
            if word(k) & 0xFFE0001F != 0x52800000 or nr not in m.syscall_nrs:
                raise Refuse(f"syscall at {a:#x}: W0 not a MOVZ of a listed number")
            sites.append((a, k, nr))
    win = lambda t: any(mv < t <= bl for bl, mv, _ in sites)
    blset, siteset = set(blrs), {bl for bl, _, _ in sites}
    for a in range(lo, hi, 4):
        if not inmi(a):
            continue
        w = word(a)
        t = b26(a, w)
        if t is not None:
            if not (inmi(t) or t in allowed - {sysc} or (t == sysc and a in siteset)) or win(t):
                raise Refuse(f"branch at {a:#x} to {t:#x}: not allowed")
        t = cond(a, w)
        if t is not None and (not inmi(t) or win(t)):
            raise Refuse(f"conditional branch at {a:#x} leaves mimalloc or enters a window")
    for n, a, sz in pool:
        for b in range(a, a + sz, 4):
            w = word(b)
            t = b26(b, w)
            c = cond(b, w)
            if is_svc(w) or is_brreg(w) or (t is not None and not (a <= t < a + sz or t == errno)) \
                    or (c is not None and not a <= c < a + sz):
                raise Refuse(f"{n}+{b - a:#x}: SVC/BLR or a branch other than {m.errno_sym}")
    if not emit:
        return dict(fns=fns, sites=sites, blrs=blrs, helpers=helpers, forb=forb, sysc=sysc)
    # ---- emit
    seg = [l for l in img.loads if l["vaddr"] <= lo and hi <= l["vaddr"] + l["filesz"]]
    if len(seg) != 1 or img.loads.index(seg[0]) != int(m.seg[3:]):
        raise Refuse("mimalloc not inside the spec's segment")
    sv = seg[0]["vaddr"]
    c0, c1 = (lo - sv) // 4096, (hi - 1 - sv) // 4096
    hx = lambda x: f"{x:#x}"
    gen = "tools/card-gen/p2facts.py"
    gsha = hashlib.sha1(b"blob %d\0" % len(open(__file__, "rb").read())
                        + open(__file__, "rb").read()).hexdigest()
    hdr = [f"-- Generated by p2facts ({gen}) -- do not edit", f"-- image sha256: {m.sha256}",
           f"-- mimalloc function set sha256: {m.funcs_sha256}", f"-- generator: {gsha}"]

    def lst(name, typ, items, per=4, doc=None):
        dl = textwrap.wrap(f"/-- {doc} -/", 96) if doc else []
        out = dl + [f"def {name} : List {typ} := ["]
        if not items:
            return out[:-1] + [f"def {name} : List {typ} := []"]
        for q in range(0, len(items), per):
            out.append("  " + ", ".join(items[q:q + per]) + ("," if q + per < len(items) else "]"))
        return out
    D = ["/- SPDX-License-Identifier: Apache-2.0 -/", "module",
         f"public import {m.signerfacts_module}"]
    D += hdr + ["/-!",
                "# sve-b P2 (AllocSmallIn): mimalloc's one-level exits, as DATA and Bool checks",
                "",
                "The ONE-LEVEL fact only. `helperTargets` and `blrSites` are named DATA: nothing",
                "here says what a helper or an indirect call does (residuals for Doug,",
                "D-LEANHEAP). `syscallSites_ok` covers entry into a site window from inside",
                "mimalloc by direct branches only: entry from outside mimalloc, or through the",
                "`blrSites` indirect branches, is part of the residual.",
                "-/", "@[expose] public section", "set_option autoImplicit false",
                f"namespace {m.ns}", f"open {m.signerfacts_ns}", ""]
    D += ["/-- The mimalloc region `[lo, hi)` minus its one non-mimalloc gap `[gapLo, gapHi)`. -/",
          f"def lo : Nat := {hx(lo)}", f"def hi : Nat := {hx(hi)}",
          f"def gapLo : Nat := {hx(glo)}", f"def gapHi : Nat := {hx(ghi)}",
          "def inMi (a : Nat) : Bool := lo ≤ a && a < hi && !(gapLo ≤ a && a < gapHi)", ""]
    D += lst("mimallocFns", "(Nat × Nat)", [f"({hx(a)}, {hx(z)})" for a, z, _ in fns],
             doc="The 520 mimalloc functions (vaddr, size), sorted; names in the sha-pinned set.")
    D += ["", "/-- `mimallocFns` tile `[lo, hi)` exactly, except `[gapLo, gapHi)`. -/",
          "def tiles : Nat → List (Nat × Nat) → Bool",
          "  | a, [] => a == hi",
          "  | a, f :: fs =>",
          "    (f.1 == a || (a == gapLo && f.1 == gapHi)) && tiles (f.1 + f.2) fs", ""]
    D += lst("poolEntries", "(Nat × Nat)", [f"({hx(a)}, {hx(z)})" for _, a, z in pool], per=2,
             doc="v2_pool_{mmap,munmap,mprotect,madvise}: (entry, size). " + ", ".join(
                 n for n, _, _ in pool))
    D += [""] + lst("helperTargets", "Nat", [hx(a) for _, a in helpers], per=6,
                    doc="DATA: the other direct exits (no claim). "
                    + "; ".join(n for n, _ in helpers))
    D += ["", f"/-- `{m.syscall_sym}` -/", f"def syscallEntry : Nat := {hx(sysc)}",
          f"/-- `{m.errno_sym}` -/", f"def errnoEntry : Nat := {hx(errno)}"]
    D += lst("syscallNrsNonMem", "Nat", [str(x) for x in m.syscall_nrs], per=8,
             doc="getcpu 168, getrandom 278, mbind 235: none maps, unmaps, protects or "
             "remaps memory")
    D += lst("syscallSites", "(Nat × Nat × Nat)",
             [f"({hx(b)}, {hx(k)}, {nr})" for b, k, nr in sites],
             per=2, doc="(BL syscall, MOVZ W0, nr)")
    D += [""] + lst("blrSites", "Nat", [hx(a) for a in blrs], per=6,
                    doc="DATA: the indirect BLR/BR sites inside mimalloc (residual; no claim)")
    D += [""] + lst("forbiddenEntries", "Nat", [hx(a) for _, a in forb], per=6,
                    doc="must never be allowed: " + ", ".join(n for n, _ in forb))
    D += ["", "/-- Word `a` of the segment (`a` 4-aligned, inside its file part). -/",
          f"def segWord (a : Nat) : Nat :=",
          f"  let j := a - {m.seg_vaddr_name}",
          f"  (({m.seg}.getD (j / 4096) []).getD ((j % 4096) / 32) 0 >>> (32 * ((j % 32) / 4)))",
          "    % 2 ^ 32",
          "/-- The target of `B.cond` / `CBZ` / `CBNZ` (imm19) or `TBZ` / `TBNZ` (imm14). -/",
          "def condTarget? (pc w : Nat) : Option Int :=",
          "  if w &&& 0xFF000010 == 0x54000000 || w &&& 0x7E000000 == 0x34000000 then",
          "    let i := (w >>> 5) &&& 0x7FFFF",
          "    some ((pc : Int) + 4 * (if i ≥ 0x40000 then (i : Int) - 0x80000 else i))",
          "  else if w &&& 0x7E000000 == 0x36000000 then",
          "    let i := (w >>> 5) &&& 0x3FFF",
          "    some ((pc : Int) + 4 * (if i ≥ 0x2000 then (i : Int) - 0x4000 else i))",
          "  else none",
          "/-- x0-preserving: data-processing with Rd ≠ 0, or a store (opc = 00) without",
          "writeback: unsigned-offset `STR*` or unscaled `STUR*`. No load (`LDRS*` included). -/",
          "def safe (w : Nat) : Bool :=",
          "  ((w >>> 25 &&& 0xE == 0x8 || w >>> 25 &&& 0x7 == 0x5) && w &&& 0x1F != 0) ||",
          "    w &&& 0x3BC00000 == 0x39000000 || w &&& 0x3BE00C00 == 0x38000000",
          "def inWindow (t : Int) : Bool :=",
          "  syscallSites.any fun s => decide ((s.2.1 : Int) < t ∧ t ≤ s.1)",
          "def allowed (t : Nat) : Bool :=",
          "  poolEntries.any (·.1 == t) || helperTargets.contains t",
          "/-- One mimalloc word at `a`. -/",
          "def wordOk (a w : Nat) : Bool :=",
          "  !inMi a || (!isSvc w && (!isBrReg w || blrSites.contains a) &&",
          "    match branchTarget? a w with",
          "    | some t => !inWindow t && (decide (0 ≤ t) && (inMi t.toNat || allowed t.toNat ||",
          "        (t.toNat == syscallEntry && syscallSites.any (·.1 == a))))",
          "    | none => match condTarget? a w with",
          "      | some t => !inWindow t && decide (0 ≤ t) && inMi t.toNat",
          "      | none => true)",
          "/-- `f i x` for the elements of a list, indexed from `i`. -/",
          "def allIdx {α : Type} (f : Nat → α → Bool) : Nat → List α → Bool",
          "  | _, [] => true",
          "  | i, x :: xs => f i x && allIdx f (i + 1) xs",
          "/-- The 32-bit words of a 32-byte piece. -/",
          "def pieceWords (n : Nat) : List Nat :=",
          "  (List.range 8).map fun k => (n >>> (32 * k)) % 2 ^ 32",
          f"/-- Every word of chunks {c0}..{c1} of `{m.seg}` (they cover `[lo, hi)`). -/",
          "def regionOk : Bool :=",
          f"  allIdx (fun c ch => allIdx (fun p n => allIdx (fun k w =>",
          f"      wordOk ({m.seg_vaddr_name} + 4096 * c + 32 * p + 4 * k) w)",
          "      0 (pieceWords n)) 0 ch)",
          f"    {c0} (({m.seg}.drop {c0}).take {c1 - c0 + 1})",
          "/-- A syscall site: MOVZ W0, #nr; only `safe` words; then BL syscall. -/",
          "def siteOk (s : Nat × Nat × Nat) : Bool :=",
          "  syscallNrsNonMem.contains s.2.2 && segWord s.2.1 == 0x52800000 + (s.2.2 <<< 5) &&",
          "    branchTarget? s.1 (segWord s.1) == some (syscallEntry : Int) &&",
          "    (List.range ((s.1 - s.2.1) / 4 - 1)).all",
          "      (fun i => safe (segWord (s.2.1 + 4 + 4 * i)))",
          "/-- A v2_pool function: no SVC / BLR / BR; branches stay inside or go to errno. -/",
          "def poolOk (e : Nat × Nat) : Bool :=",
          "  (List.range (e.2 / 4)).all fun i =>",
          "    let a := e.1 + 4 * i",
          "    let w := segWord a",
          "    let inside (t : Int) : Bool := decide ((e.1 : Int) ≤ t ∧ t < e.1 + e.2)",
          "    !isSvc w && !isBrReg w &&",
          "      (match branchTarget? a w with",
          "       | some t => inside t || t == (errnoEntry : Int)",
          "       | none => true) &&",
          "      (match condTarget? a w with",
          "       | some t => inside t",
          "       | none => true)",
          "", f"end {m.ns}", ""]
    P = ["/- SPDX-License-Identifier: Apache-2.0 -/", "module", f"public import {m.defs_module}"]
    P += hdr + ["/-!", "# sve-b P2 (one level): the checks of the Defs module, decided", "-/",
                "@[expose] public section", "set_option autoImplicit false",
                f"namespace {m.ns}", "",
                "/-- The 520 functions tile the region (so `inMi` is exactly their union). -/",
                "theorem mimallocFns_tile : tiles lo mimallocFns = true := by decide +kernel", "",
                "/-- No SVC in mimalloc; BLR/BR only at `blrSites`; every direct exit is to a pool",
                "entry, a listed helper, or `syscall` from a listed site; conditional branches",
                "stay"
                " inside; nothing branches into a syscall window. -/",
                "theorem region_ok : regionOk = true := by decide +kernel", "",
                "/-- Each `syscall` site sets W0 by MOVZ to a non-mapping number. -/",
                "theorem syscallSites_ok : syscallSites.all siteOk = true := by decide +kernel", "",
                "/-- The v2_pool_* functions: no SVC/BLR/BR; they leave only to",
                "__errno_location. -/",
                "theorem pool_ok : poolEntries.all poolOk = true := by decide +kernel", "",
                "/-- No forbidden entry is allowed or inside mimalloc; syscall is not one. -/",
                "theorem forbidden_not_allowed : forbiddenEntries.all (fun f =>",
                "    !allowed f && !inMi f && f != syscallEntry) = true := by decide +kernel", "",
                "/-- The allowed syscall numbers are not mmap 222, munmap 215, mprotect 226,",
                "madvise 233, mremap 216. -/",
                "theorem syscallNrs_noMap : syscallNrsNonMem.all (fun n =>",
                "    !([222, 215, 226, 233, 216] : List Nat).contains n) = true := by",
                "  decide +kernel",
                "",
                f"end {m.ns}", ""]
    for path, L in ((m.defs_path, D), (m.proofs_path, P)):
        long = [x for x in L for x in x.split("\n") if len(x) > 100]
        if long:
            raise Refuse(f"{path}: {len(long)} lines over 100: {long[0][:70]}")
        os.makedirs(os.path.dirname(path), exist_ok=True)
        open(path, "w").write("\n".join(L))
    print(f"p2facts: {len(fns)} fns, region {lo:#x}..{hi:#x} gap {glo:#x}..{ghi:#x}, chunks "
          f"{c0}..{c1}, {len(blrs)} BLR/BR, {len(sites)} syscall sites, {len(helpers)} helpers, "
          f"{len(forb)} forbidden present")
    return dict(fns=fns, sites=sites, blrs=blrs, helpers=helpers, forb=forb, sysc=sysc)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    main(sys.argv[1])
