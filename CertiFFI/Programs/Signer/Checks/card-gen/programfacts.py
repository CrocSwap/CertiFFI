#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""tools/card-gen/programfacts.py: ELF -> ProgramFacts instances (D2087 pipeline P-b).

Emits, from one sha-pinned ELF:
  DEFS   the segment data (4096-byte chunks of LE 32-byte pieces, `chunkByteAt`), the `loads` list
         with p_flags, and one `ProgramFacts` per card (card code from the ELF's .symtab symbol)
  PROOFS `<card>_ok : <card>.Ok := by decide +kernel` per card, and an optional regression
         `<card>_code : <card>.card.code = <Lean expr>` (e.g. cardgen's codeBytes)
Nothing is trusted: every fact is re-decided by Lean. The tool also pre-checks (and refuses):
disjoint PT_LOADs, card inside the file part of a PF_X load, and the seal marker site (below).

  Use Checks/generate.py for specs with symbol-relative historical references.
SPEC (python): elf, sha256, ns, defs_module, proofs_module, defs_path, proofs_path,
  seal_symbol, marker_call, seal_off, seal_window (D-SEALMARK: seal_off is the return site of
  `BL marker_call`, with a `BL seal_symbol` at most seal_window words before it),
  cards = [(lean_name, symbol, regression_expr_or_None)], proofs_imports = [modules]
  optional seal_off: if absent it is LOCATED (the image's unique BL seal_symbol, then the first
  BL marker_call within seal_window words after it; seal_off = that call + 4)
  optional facts_ns, facts_module, facts_path, facts_tsv, named = [(name, locator)] (D2177):
  optional filter_act, filter_act_module, filter_proofs_ns, filter_proofs_path: the MED-2 Lean
  regression (decoded allow set = the proved decision table's), generated
  optional filter_symbol: seccomp filter facts decoded from its bytes (filterOff/Arch/Default/Sym/
  Insns/Allow/AllowHex/AllowCount; runtime-arch R4a)
  optional fast_path = [(lean, sym)], cuts = [sym],
  data_ranges = [(name, off_loc, size_loc, "w"|"r")], data_write_def, data_read_def: row V
  (sve-b): S as cards, C as a list, the decided fastPath_closed,
  the write / read range lists with decided placement lemmas
  optional expect = {name: {sha8: value}}: regression values (refuse on mismatch at that image)
  emit the Facts module (named image constants: built-ins + the spec's factsloc locators) and its
  TSV (row address fields); the ProgramFacts instances then reference the names, not literals
  optional zero_ranges = [(lean_name, symbol)]: a sized .symtab object that must lie in the
  zero tail [vaddr + filesz, vaddr + memsz) of one writable (PF_W) load, e.g. a static .bss pool.
  DEFS gets `def <lean_name> : Nat × Nat := (base-relative offset, byte length)`, PROOFS gets
  `<lean_name>_inZeroTail` (that load exists, decided). Without the option the output is unchanged.
"""
import ast, hashlib, importlib.util, os, struct, sys, textwrap

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cardgen import elf_words, Refuse  # noqa: E402
import factsloc  # noqa: E402

CH, PC = 4096, 32  # chunk bytes, piece bytes (chunkByteAt)
PER_MOD = 200       # chunks per data module


def loads_of(d):
    e_entry, e_phoff = struct.unpack_from("<QQ", d, 0x18)
    phentsize, phnum = struct.unpack_from("<HH", d, 0x36)
    out = []
    for k in range(phnum):
        ptype, flags, off, va, _, fsz, msz, _ = struct.unpack_from("<IIQQQQQQ", d,
                                                                   e_phoff + k * phentsize)
        if ptype == 1:
            out.append((va, fsz, msz, flags, d[off:off + fsz]))
    return e_entry, out


def check_placement(loads, relro, ranges):
    """Row V: fail closed unless each "w" range is in a PF_W load's memory and outside
    GNU_RELRO's pages, and each "r" range is in a PF_R load and in a non-writable load's
    file part or inside GNU_RELRO's pages (the Lean lemmas decide the same)."""
    lo = hi = 0
    if relro is not None:
        lo, hi = relro["vaddr"] // 4096 * 4096, -(-(relro["vaddr"] + relro["memsz"]) // 4096) * 4096
    for n, off, size, mode in ranges:
        def inl(bit, filepart, want):
            return any((l[3] >> bit) & 1 == want and l[0] <= off
                       and off + size <= l[0] + (l[1] if filepart else l[2]) for l in loads)
        in_relro = lo <= off and off + size <= hi
        if mode == "w":
            if not inl(1, False, 1) or not (hi <= off or off + size <= lo):
                raise Refuse(f"write range {n} [{off:#x}, +{size:#x}) not PF_W outside RELRO")
        elif mode == "r":
            if not inl(2, False, 1) or not (inl(1, True, 0) or in_relro):
                raise Refuse(f"read range {n} [{off:#x}, +{size:#x}) not read-only at the seal")
        else:
            raise Refuse(f"data range {n}: mode {mode!r} is not w or r")


def symbol_value(d, sha, name):
    _, va, _, size = elf_words_raw(d, name)
    return va


def elf_words_raw(d, name):
    shoff, = struct.unpack_from("<Q", d, 0x28)
    shentsize, shnum = struct.unpack_from("<HH", d, 0x3a)
    secs = [struct.unpack_from("<IIQQQQIIQQ", d, shoff + i * shentsize) for i in range(shnum)]
    hits = []
    for sec in secs:
        if sec[1] != 2:
            continue
        strtab = secs[sec[6]]
        for j in range(sec[5] // sec[9]):
            no, _, _, _, value, size = struct.unpack_from("<IBBHQQ", d, sec[4] + j * sec[9])
            p = strtab[4] + no
            if d[p:d.index(b"\0", p)].decode() == name:
                hits.append((value, size))
    if len(hits) != 1:
        raise Refuse(f"symbol {name}: {len(hits)} matches")
    return None, hits[0][0], None, hits[0][1]


def bl_target(w, at):
    if w >> 26 != 0b100101:
        return None
    imm = w & 0x3ffffff
    if imm & 0x2000000:
        imm -= 0x4000000
    return at + 4 * imm


def main(spec_path, *, image=None, reference=None):
    sp = importlib.util.spec_from_file_location("spec", spec_path)
    m = importlib.util.module_from_spec(sp)
    sp.loader.exec_module(m)
    if image is not None:
        m.elf = image
    d = m.elf if isinstance(m.elf, bytes) else open(m.elf, "rb").read()
    if hashlib.sha256(d).hexdigest() != m.sha256:
        raise Refuse("not the pinned ELF")
    entry, loads = loads_of(d)
    for i, (va, fsz, msz, _, _) in enumerate(loads):
        if not (fsz <= msz and va + msz < 2 ** 64):
            raise Refuse(f"bad PT_LOAD {i}")
        for va2, _, msz2, _, _ in loads[i + 1:]:
            if not (va + msz <= va2 or va2 + msz2 <= va):
                raise Refuse("overlapping PT_LOADs")
    span = max(va + msz for va, _, msz, _, _ in loads)
    # seal marker (D-SEALMARK): seal_off is the return site of `BL marker_call`, and a
    # `BL seal_symbol` precedes it within seal_window words of the same PF_X load
    seal_sym = symbol_value(d, m.sha256, m.seal_symbol)
    mark_sym = symbol_value(d, m.sha256, m.marker_call)
    if getattr(m, "seal_off", None) is None:
        # D2177: located, not pinned. The image's unique `BL seal_symbol`, then the first
        # `BL marker_call` within seal_window words after it; seal_off is that call's return.
        calls = [va + 4 * k for va, fsz, _, fl, data in loads if fl & 1
                 for k in range(fsz // 4)
                 if bl_target(struct.unpack_from("<I", data, 4 * k)[0], va + 4 * k) == seal_sym]
        if len(calls) != 1:
            raise Refuse(f"{len(calls)} BL {m.seal_symbol} sites (need exactly 1)")
        sx = [l for l in loads if l[0] <= calls[0] < l[0] + l[1]][0]
        nxt = [calls[0] + 4 * q for q in range(1, m.seal_window + 1)
               if calls[0] + 4 * q < sx[0] + sx[1] and bl_target(struct.unpack_from(
                   "<I", sx[4], calls[0] + 4 * q - sx[0])[0], calls[0] + 4 * q) == mark_sym]
        if not nxt:
            raise Refuse(f"no BL {m.marker_call} within {m.seal_window} words after the seal call")
        m.seal_off = nxt[0] + 4
    site = m.seal_off - 4
    seg = [l for l in loads if l[0] <= site < l[0] + l[1] and l[3] & 1]
    if len(seg) != 1:
        raise Refuse("seal site not in a PF_X load")
    def word(at):
        return struct.unpack_from("<I", seg[0][4], at - seg[0][0])[0]
    if bl_target(word(site), site) != mark_sym:
        raise Refuse(f"word at {site:#x} is not BL {m.marker_call}")
    seal_calls = [site - 4 * q for q in range(1, m.seal_window + 1) if site - 4 * q >= seg[0][0]
                  and bl_target(word(site - 4 * q), site - 4 * q) == seal_sym]
    if not seal_calls:
        raise Refuse(f"no BL {m.seal_symbol} within {m.seal_window} words before {site:#x}")
    cards = []
    for lean, sym, reg in m.cards:
        words, va, _, size = elf_words(m.elf, m.sha256, sym)
        code = b"".join(struct.pack("<I", x) for x in words)
        if not any(l[3] & 1 and l[0] <= va and va + size <= l[0] + l[1] for l in loads):
            raise Refuse(f"{sym} not in the file part of a PF_X load")
        cards.append((lean, sym, va, code, reg))
    # row V (sve-b): the fast path S (cards, so each one's bytes are decided = the image's) and the
    # cut list C (a plain list: no premise, no claim). Checked here and decided in Lean (noEscape).
    fast = [(lean, sym) for lean, sym in getattr(m, "fast_path", [])]
    for lean, sym in fast:
        words, va, _, size = elf_words(m.elf, m.sha256, sym)
        code = b"".join(struct.pack("<I", x) for x in words)
        if not any(l[3] & 1 and l[0] <= va and va + size <= l[0] + l[1] for l in loads):
            raise Refuse(f"{sym} not in the file part of a PF_X load")
        if lean not in [c[0] for c in cards]:
            cards.append((lean, sym, va, code, None))
    cut_syms = list(getattr(m, "cuts", []))
    if fast:
        fimg = factsloc.Img(m.elf)
        s_offs = [c[2] for c in cards if c[0] in [l for l, _ in fast]]
        c_offs = [fimg.sym(x, func=True)[0] for x in cut_syms]
        for lean, sym in fast:
            va, code = [(c[2], c[3]) for c in cards if c[0] == lean][0]
            for i, (w,) in enumerate(struct.iter_unpack("<I", code)):
                at = va + 4 * i
                if w & 0xFFE0001F == 0xD4000001 or w & 0xFFFFFC1F in (0xD63F0000, 0xD61F0000):
                    raise Refuse(f"fast path {sym}+{4 * i:#x}: SVC/BLR/BR")
                if w >> 26 in (0b100101, 0b000101):
                    imm = w & 0x3ffffff
                    t = at + 4 * (imm - 0x4000000 if imm & 0x2000000 else imm)
                    if not (va <= t < va + len(code)) and t not in s_offs + c_offs:
                        raise Refuse(f"fast path {sym}+{4 * i:#x}: branch to {t:#x} "
                                     "outside S and C")
    zranges = []
    for lean, sym in getattr(m, "zero_ranges", []):
        _, va, _, size = elf_words_raw(d, sym)
        if size == 0 or not any(l[3] & 2 and l[0] + l[1] <= va and va + size <= l[0] + l[2]
                                for l in loads):
            raise Refuse(f"{sym} ({va:#x}, {size:#x}) not in the zero tail of a PF_W load")
        zranges.append((lean, sym, va, size))
    # D2177 named constants: every image constant a claim, witness or premise row uses is a def of
    # the generated Facts module (built-ins below + the spec's `named` locators, factsloc.py).
    F = getattr(m, "facts_ns", None)
    named = []  # (name, value, locator text)
    if F:
        named += [("entryOff", entry, "e_entry"), ("span", span, "max(vaddr + memsz)"),
                  ("loadCount", len(loads), "PT_LOAD count")]
        for i, (va, fsz, msz, flags, _) in enumerate(loads):
            named += [(f"load{i}Vaddr", va, f"PT_LOAD {i} p_vaddr"),
                      (f"load{i}Filesz", fsz, f"PT_LOAD {i} p_filesz"),
                      (f"load{i}Memsz", msz, f"PT_LOAD {i} p_memsz"),
                      (f"load{i}Flags", flags, f"PT_LOAD {i} p_flags")]
        for lean, sym, va, code, _ in cards:
            named += [(f"{lean}Off", va, f"sym {sym}"), (f"{lean}Size", len(code), f"size {sym}")]
        named += [("sealCallOff", seal_calls[0], f"last BL {m.seal_symbol} before cardCallOff"),
                  ("postSealRootOff", seal_calls[0] + 4, "after sealCallOff"),
                  ("cardCallOff", site, f"first BL {m.marker_call} after sealCallOff"),
                  ("sealOff", m.seal_off, "after cardCallOff (D-SEALMARK)")]
        for lean, sym, va, size in zranges:
            named += [(f"{lean}Off", va, f"sym {sym}"), (f"{lean}Size", size, f"size {sym}")]
        img = factsloc.Img(m.elf)
        for x in cut_syms:
            named.append((f"cut{factsloc.camel(x)[:1].upper()}{factsloc.camel(x)[1:]}Off",
                          img.sym(x, func=True)[0], f"sym {x}"))
        for n, lo, ls, _mode in getattr(m, "data_ranges", []):
            if lo is None:  # already a name pair (e.g. a zero range)
                continue
            named += [(f"{n}Off", factsloc.resolve(img, lo), repr(lo)),
                      (f"{n}Size", factsloc.resolve(img, ls), repr(ls))]
        builtin = {n: v for n, v, _ in named}
        check_placement(loads, img.relro,
                        [(n, builtin[f"{n}Off"], builtin[f"{n}Size"], md)
                         for n, _, _, md in getattr(m, "data_ranges", [])])
        extra = [(n, None, factsloc.bind_reference(reference, loc))
                 for n, loc in getattr(m, "named", [])]
        for n, v0, loc in extra:
            v = factsloc.resolve(img, loc) if v0 is None else v0
            loc = repr(loc) if v0 is None else loc
            if n in builtin:  # the spec restates a built-in: same value or refuse
                if builtin[n] != v:
                    raise Refuse(f"facts name {n}: locator {loc} gives {v:#x}, "
                                 f"built-in {builtin[n]:#x}")
                continue
            named.append((n, v, loc))
        # seccomp filter facts from the filter bytes (spec key filter_symbol; runtime-arch R4a)
        flt = None
        if getattr(m, "filter_symbol", None):
            flt = factsloc.seccomp_filter(img, m.filter_symbol)
            named += [("filterOff", flt["off"], f"sym {m.filter_symbol}"),
                      ("filterArch", flt["arch"], f"{m.filter_symbol} insn 1 jeq k"),
                      ("filterDefault", flt["default"],
                       f"{m.filter_symbol} ret k at insn {flt['last']}")]
        for n, v, _ in named:  # the spec's regression values at known images
            want = getattr(m, "expect", {}).get(n, {}).get(m.sha256[:8])
            if want is not None and want != v:
                raise Refuse(f"facts {n} = {v:#x}, the spec's regression expects {want:#x}")
        seen = set()
        for n, v, _ in named:
            if n in seen or not all(c.isidentifier() for c in n.split(".")):
                raise Refuse(f"facts name {n!r} repeated or not an identifier")
            seen.add(n)
    # Facts names are written relative to the namespace shared with m.ns (Lean resolves
    # `Facts.x` inside `CertiFFI.Programs.P.Runtime.PFacts` to `CertiFFI.Programs.P.Facts.x`)
    short = F
    if F:
        fp, np_ = F.split("."), m.ns.split(".")
        k = 0
        while k < min(len(fp) - 1, len(np_)) and fp[k] == np_[k]:
            k += 1
        short = ".".join(fp[k:])
    def hexv(v, loc):  # a sha keeps its leading zeros (64 or k hex digits)
        if loc.startswith("('sha'"):
            t = ast.literal_eval(loc)
            return "0x" + format(v, "0%dx" % (t[1] if len(t) > 1 else 64))
        return f"{v:#x}"
    def fx(name, val):  # a literal, or its Facts name when the module is generated
        return f"{short}.{name}" if F else f"{val:#x}"
    hdr = [f"Generated by tools/card-gen/programfacts.py from the ELF with sha256",
           f"`{m.sha256}`",
           "(the pinned image of tools/programs.tsv and D-IMAGEUNMOD). Do not edit."]
    # chunk data go to modules of PER_MOD chunks each (watchdog R1: one lean module <= 60 s CPU;
    # 50 chunks elaborate in ~2 s), imported by the main Defs module
    chunk_defs = []  # (name, lines)
    segnames = []
    for i, (va, fsz, msz, flags, data) in enumerate(loads):
        names = []
        for c in range(0, max(len(data), 1), CH):
            ch = data[c:c + CH]
            n = f"s{i}c{c // CH}"
            names.append(n)
            ps = [ch[q:q + PC] for q in range(0, len(ch), PC)] or [b""]
            body = [f"def {n} : List Nat := ["]
            body += ["  0x" + (pc[::-1].hex() or "0") + ("," if q < len(ps) - 1 else "]")
                     for q, pc in enumerate(ps)]
            chunk_defs.append(body)
        segnames.append((va, fsz, msz, flags, f"seg{i}", names))
    data_mods = []
    for k in range(0, len(chunk_defs), PER_MOD):
        mod = f"{m.defs_module}.Data{k // PER_MOD}"
        path = m.defs_path[:-len(".lean")] + f"/Data{k // PER_MOD}.lean"
        L = ["/- SPDX-License-Identifier: Apache-2.0 -/", "module", "/-!",
             f"# Segment data part {k // PER_MOD} (GENERATED). Data only.", "",
             f"Imported by `{m.defs_module}`.", ""] + hdr + [
             "-/", "@[expose] public section", f"namespace {m.ns}", ""]
        for body in chunk_defs[k:k + PER_MOD]:
            L += body
        L += [f"end {m.ns}", ""]
        data_mods.append((mod, path, L))
    D = ["/- SPDX-License-Identifier: Apache-2.0 -/", "module",
         "public import CertiFFI.Abi.Defs.ProgramFacts"]
    if F:
        D.append(f"public import {m.facts_module}")
        if fast:
            D.append(f"public import {m.facts_module}Rows")
    D += [f"public import {mod}" for mod, _, _ in data_mods]
    D += ["/-!",
         "# Program facts of the pinned image (D2087 pipeline P-b). Data only.", ""] + hdr + [
         "", "Segment data: `chunkByteAt` form (4096-byte chunks of little-endian 32-byte pieces).",
         "-/", "@[expose] public section", "set_option autoImplicit false",
         f"namespace {m.ns}", "open CertiFFI.Abi", ""]
    for va, fsz, msz, flags, sn, names in segnames:
        D.append(f"def {sn} : List (List Nat) := [")
        for q in range(0, len(names), 10):
            D.append("  " + ", ".join(names[q:q + 10]) + ("," if q + 10 < len(names) else "]"))
        D.append("")
    D.append("/-- The PT_LOADs `((vaddr, filesz, memsz, data), p_flags)`. -/")
    D.append("def loads : List (SegOf (List (List Nat)) × Nat) := [")
    for q, (va, fsz, msz, flags, n, _) in enumerate(segnames):
        tup = (f"(({fx(f'load{q}Vaddr', va)}, {fx(f'load{q}Filesz', fsz)}, "
               f"{fx(f'load{q}Memsz', msz)}, {n}), {fx(f'load{q}Flags', flags) if F else flags})")
        end = "," if q < len(segnames) - 1 else "]"
        if len(tup) + 3 <= 100:
            D.append("  " + tup + end)
        else:
            cut = tup.index(f"{fx(f'load{q}Memsz', msz)}")
            D += ["  " + tup[:cut].rstrip(), "    " + tup[cut:] + end]
    D.append("")
    for lean, sym, va, code, _ in cards:
        D.append(f"/-- `{sym}` ({len(code)} bytes"
                 + (f" at {va:#x}). -/" if not F else f", at `{short}.{lean}Off`). -/"))
        D.append(f"def {lean} : ProgramFacts where")
        D.append("  loads := loads")
        D.append(f"  entryOff := {fx('entryOff', entry)}")
        csz = fx(lean + 'Size', len(code)) if F else len(code)
        D.append(f"  card := ⟨{fx(lean + 'Off', va)}, {csz}, [")
        bs = [f"{b:#04x}#8" for b in code]
        for q in range(0, len(bs), 12):
            D.append("    " + ", ".join(bs[q:q + 12]) + ("," if q + 12 < len(bs) else "]⟩"))
        D.append(f"  sealOff := {fx('sealOff', m.seal_off)}")
        D.append(f"  span := {fx('span', span)}")
        D.append("")
    if F:  # each card's code as 32-bit words (what PremiseM2-style code premises cite)
        for lean, sym, va, code, _ in cards:
            ws = [f"{w:#010x}" for (w,) in struct.iter_unpack("<I", code)]
            D.append(f"/-- `{sym}`'s code: {len(ws)} little-endian 32-bit words. -/")
            D.append(f"def {lean}Words : List Nat := [")
            for q in range(0, len(ws), 8):
                D.append("  " + ", ".join(ws[q:q + 8]) + ("," if q + 8 < len(ws) else "]"))
            D.append("")
    if F and fast:
        D += ["/-- AArch64 `SVC`. -/",
              "def isSvc (w : Nat) : Bool := w &&& 0xFFE0001F == 0xD4000001",
              "/-- AArch64 `BLR` / `BR` (indirect). -/",
              "def isBrReg (w : Nat) : Bool :=",
              "  w &&& 0xFFFFFC1F == 0xD63F0000 || w &&& 0xFFFFFC1F == 0xD61F0000",
              "/-- The target of a `BL` / `B` at offset `pc` (imm26, sign-extended), else none. -/",
              "def branchTarget? (pc w : Nat) : Option Int :=",
              "  if w >>> 26 == 0x25 || w >>> 26 == 0x05 then",
              "    let i := w &&& 0x3FFFFFF",
              "    some ((pc : Int) + 4 * (if i ≥ 0x2000000 then (i : Int) - 0x4000000 else i))",
              "  else none",
              "/-- No `SVC`, no indirect branch, and every `BL`/`B` leaving the function at `off`",
              "lands on an entry in `ok`. -/",
              "def noEscape (off : Nat) (ws : List Nat) (ok : List Nat) : Bool :=",
              "  (List.range ws.length).all fun i =>",
              "    let w := ws.getD i 0",
              "    !isSvc w && !isBrReg w &&",
              "      match branchTarget? (off + 4 * i) w with",
              "      | none => true",
              "      | some t =>",
              "        (decide ((off : Int) ≤ t) && decide (t < off + 4 * ws.length)) ||",
              "          ok.any fun e => decide ((e : Int) = t)",
              "/-- Row V fast path S as (entry, words). -/",
              "def fastPath : List (Nat × List Nat) := ["]
        for q, (l, _) in enumerate(fast):
            D.append(f"  ({short}.{l}Off, {l}Words)" + ("," if q < len(fast) - 1 else "]"))
        D.append("")
    for lean, sym, va, size in zranges:
        D.append(f"/-- `{sym}`: (base-relative offset, byte length); in a writable load's "
                 "zero tail. -/")
        D.append(f"def {lean} : Nat × Nat := ({fx(lean + 'Off', va)}, {fx(lean + 'Size', size)})")
        D.append("")
    D += [f"end {m.ns}", ""]
    P = ["/- SPDX-License-Identifier: Apache-2.0 -/", "module", f"public import {m.defs_module}"]
    P += [f"public import {x}" for x in m.proofs_imports]
    P += ["/-!", "# Program facts decided (D2087 pipeline P-b)", ""] + hdr + [
          "", "Each card's `ProgramFacts.Ok` by `decide +kernel`; regression equalities tie each "
          "card's",
          "code to its independent source (cardgen / objdump word lists).", "-/",
          "@[expose] public section", "set_option autoImplicit false", f"namespace {m.ns}",
          "open CertiFFI.Abi", ""]
    for lean, sym, va, code, reg in cards:
        P += [f"theorem {lean}_ok : {lean}.Ok := by decide +kernel", ""]
        if reg:
            P += [f"theorem {lean}_code : {lean}.card.code =",
                  f"    {reg} := by decide +kernel", ""]
    if F and getattr(m, "words_bytes", None):  # tie each <card>Words to the card's bytes
        for lean, sym, va, code, reg in cards:
            P += [f"theorem {lean}Words_bytes : {lean}.card.code =",
                  f"    {lean}Words.flatMap fun w =>",
                  f"      {m.words_bytes}\n        (BitVec.ofNat 32 w) := by decide +kernel", ""]
    if F and fast and getattr(m, "data_ranges", None):
        rv, re_ = f"{short}.relro.vaddr", f"{short}.relro.endpage"
        P += ["/-- Row V write ranges: each lies in a writable load's memory (p_flags bit 1) and",
              "outside GNU_RELRO's pages (read-only from before the seal). -/",
              f"theorem {m.data_write_def}_writable : ∀ r ∈ {short}.{m.data_write_def},",
              "    (∃ s ∈ loads, s.2 / 2 % 2 = 1 ∧ s.1.1 ≤ r.1 ∧ "
              "r.1 + r.2 ≤ s.1.1 + s.1.2.2.1) ∧",
              f"    ({re_} ≤ r.1 ∨ r.1 + r.2 ≤ {rv} / 4096 * 4096) := by decide +kernel", "",
              "/-- Row V read ranges: each lies in a readable load (p_flags bit 2), and in a",
              "non-writable load's file part or inside GNU_RELRO's pages (read-only at the seal).",
              "-/",
              f"theorem {m.data_read_def}_readonly : ∀ r ∈ {short}.{m.data_read_def},",
              "    (∃ s ∈ loads, s.2 / 4 % 2 = 1 ∧ s.1.1 ≤ r.1 ∧ "
              "r.1 + r.2 ≤ s.1.1 + s.1.2.2.1) ∧",
              "    ((∃ s ∈ loads, s.2 / 2 % 2 = 0 ∧ s.1.1 ≤ r.1 ∧ "
              "r.1 + r.2 ≤ s.1.1 + s.1.2.1) ∨",
              f"     ({rv} / 4096 * 4096 ≤ r.1 ∧ r.1 + r.2 ≤ {re_})) := by decide +kernel", ""]
    if F and fast:
        P += ["/-- Row V F1: the fast path S contains no `SVC` and no indirect branch, and every",
              "`BL`/`B` leaving an S function lands on an S or C entry. With each S card's "
              "`_ok` and",
              "`Words_bytes`, this holds of the image bytes. -/",
              "theorem fastPath_closed : fastPath.all (fun p =>",
              f"    noEscape p.1 p.2 ({short}.fastPathOffs ++ {short}.cutOffs)) = true := by",
              "  decide +kernel", ""]
    for lean, sym, va, size in zranges:
        P += [f"/-- `{sym}` lies in the zero tail `[vaddr + filesz, vaddr + memsz)` of a "
              "writable load", "(p_flags bit 1). -/",
              f"theorem {lean}_inZeroTail : ∃ s ∈ loads, s.1.1 + s.1.2.1 ≤ {lean}.1 ∧",
              f"    {lean}.1 + {lean}.2 ≤ s.1.1 + s.1.2.2.1 ∧ s.2 / 2 % 2 = 1 := "
              "by decide +kernel", ""]
    P += [f"end {m.ns}", ""]
    outs = [(path, L) for _, path, L in data_mods] + [(m.defs_path, D), (m.proofs_path, P)]
    if F and flt and getattr(m, "filter_act", None):
        # MED-2 regression: the decoded allow set = the allow set of the PROVED Lean decision table
        # (soundness: whatever the table does not kill is in filterAllow; completeness: each entry
        # has arguments the table allows, found on the filter bytes by factsloc.allow_witness)
        act_ns, act = m.filter_act.rsplit(".", 1)
        k = len(flt["allow"])
        hs = [f"h{j}" for j in range(k)]
        R = ["/- SPDX-License-Identifier: Apache-2.0 -/", "module",
             f"public import {m.facts_module}", f"public import {m.filter_act_module}", "/-!",
             "# Seccomp filter facts tied to the proved decision table (GENERATED; MED-2)",
             ""] + hdr + [
             "", f"`Facts.filterAllow` (decoded from `{m.filter_symbol}`'s bytes by factsloc) "
             "is exactly",
             f"the set of calls `{act}` does not kill. -/",
             "@[expose] public section", "set_option autoImplicit false",
             f"namespace {m.filter_proofs_ns}", f"open OSWitness.Contract {act_ns}", "",
             "/-- Whatever the proved table does not kill is in the decoded allow set. -/",
             "theorem filterAllow_sound (nr : Nat) (args : Fin 6 → BitVec 64)",
             f"    (h : {act} nr args ≠ .killProcess) :",
             f"    nr % 2 ^ 32 ∈ {short}.filterAllow := by",
             f"  by_cases hn : nr % 2 ^ 32 ∈ {short}.filterAllow",
             "  · exact hn",
             f"  · simp only [{short}.filterAllow, List.mem_cons, List.not_mem_nil, or_false,",
             "      not_or] at hn",
             "    obtain ⟨" + ", ".join(hs) + "⟩ := hn",
             f"    exact absurd (by simp [{act}, " + ", ".join(hs) + "]) h", ""]
        for nr in flt["allow"]:
            ws = ", ".join(f"{a:#x}" for a in flt["witness"][nr])
            R += [f"/-- syscall {nr} is allowed for some arguments (witness from the filter "
                  "bytes). -/",
                  f"theorem filterAllow_allows_{nr} :",
                  f"    {act} {nr} (fun i => BitVec.ofNat 64",
                  f"      ([{ws}].getD i.val 0)) = .allow := by rfl", ""]
        R += [f"end {m.filter_proofs_ns}", ""]
        outs.append((m.filter_proofs_path, R))
    if F:
        blob = open(os.path.abspath(__file__), "rb").read()
        gsha = hashlib.sha1(b"blob %d\0" % len(blob) + blob).hexdigest()
        X = ["/- SPDX-License-Identifier: Apache-2.0 -/", "module", "/-!",
             "Generated by program-facts (tools/card-gen/programfacts.py) -- do not edit",
             f"image sha256: {m.sha256}", f"generator: {gsha}",
             f"spec: {os.path.basename(spec_path)}", "",
             "# Named image constants (Doug D2177). Data only.", "",
             "Every image constant a claim, witness or premise row uses is a def here; each",
             "docstring is the image-independent locator that produced it (factsloc.py), so",
             "re-pinning is regeneration. Values are base-relative offsets, sizes or flags.",
             "-/", "@[expose] public section", f"namespace {F}", ""]
        for n, v, loc in named:
            ls = textwrap.wrap(loc, 96, break_long_words=True, break_on_hyphens=False)
            X += ([f"/-- {loc} -/"] if len(loc) < 92 else ["/--"] + ls[:-1] + [ls[-1] + " -/"])
            X.append(f"def {n} : Nat := {hexv(v, loc)}")
        if fast:  # Row V lists: a sibling module (C-const: Facts holds one-line literals only)
            cn = [n for n, _, _ in named if n.startswith("cut") and n.endswith("Off")]
            def lst(name, items):
                out, cur = [f"def {name} : List Nat := ["], "  "
                for q, it in enumerate(items):
                    piece = it + ("," if q < len(items) - 1 else "]")
                    if len(cur) + len(piece) + 1 > 98:
                        out.append(cur.rstrip()); cur = "  "
                    cur += piece + " "
                return out + [cur.rstrip()]
            Y = ["/- SPDX-License-Identifier: Apache-2.0 -/", "module",
                 f"public import {m.facts_module}", "/-!",
                 "Generated by program-facts rows (tools/card-gen/programfacts.py) -- do not edit",
                 f"image sha256: {m.sha256}", f"generator: {gsha}",
                 f"spec: {os.path.basename(spec_path)}", "",
                 f"# Row V lists over `{m.facts_module}` (D2177). Data only.", "",
                 "Each element is a Facts name (no literal); the program-facts module itself holds",
                 "only one-line literal defs (C-const).",
                 "-/", "@[expose] public section", f"namespace {F}", ""]
            Y += ["/-- Row V fast path S: entry offsets (each a card of SignerFacts). -/"]
            Y += lst("fastPathOffs", [f"{l}Off" for l, _ in fast])
            Y += ["/-- Row V cut list C: entries of the functions S may call (a list; "
                  "no claim). -/"]
            Y += lst("cutOffs", cn)
            if getattr(m, "data_ranges", None):
                for mode, dname, what in (("w", m.data_write_def, "WRITES (the window write set;\n"
                                           "the TLS block is a row parameter)"),
                                          ("r", m.data_read_def, "only READS")):
                    rs = [f"({n}Off, {n}Size)" for n, _, _, md in m.data_ranges if md == mode]
                    Y += [f"/-- Row V: the image data ranges the fast path {what}. -/",
                          f"def {dname} : List (Nat × Nat) := ["]
                    for q in range(0, len(rs), 2):
                        Y.append("  " + ", ".join(rs[q:q + 2]) + ("," if q + 2 < len(rs) else "]"))
            Y += ["", f"end {F}", ""]
            outs.append((m.facts_path[:-len(".lean")] + "Rows.lean", "\n".join(Y).split("\n")))
        if flt:
            ch = f"jeq k on nr, insns 3-{flt['last'] - 1}"
            X += ["/-- the seccomp filter symbol -/",
                  f'def filterSym : String := "{m.filter_symbol}"',
                  f"/-- nm -S / 8 -/", f"def filterInsns : Nat := {flt['insns']}",
                  f"/-- {ch}, program order -/",
                  "def filterAllow : List Nat := [" + ", ".join(map(str, flt["allow"])) + "]",
                  f"/-- {ch}, as hex -/",
                  "def filterAllowHex : List Nat := [" + ", ".join(map(hex, flt["allow"])) + "]",
                  f"/-- jeq on nr -/", f"def filterAllowCount : Nat := {len(flt['allow'])}"]
        X += ["", f"end {F}", ""]
        X = "\n".join(X).split("\n")
        outs.append((m.facts_path, X))
        # columns: name, value, kind, derivation
        T = ["name\tvalue\tkind\tderivation"]  # header row (render_premises / C-const skip it)
        for n, v, loc in named:
            if loc.startswith("("):
                t = ast.literal_eval(loc)
                k, dv = t[0].upper(), " ".join(repr(e) for e in t[1:])
            elif n in ("filterArch", "filterDefault"):  # Linux ABI values (AUDIT_ARCH, SECCOMP_RET)
                k, dv = "ABI", loc
            else:
                k, dv = "BUILTIN", loc
            tv = hexv(v, loc)
            T.append(f"{n}\t{tv[2:] if k == 'SHA' else tv}\t{k}\t{dv}")  # a sha: bare hex
        if flt:
            T += [f"filterSym\t{m.filter_symbol}\tSTR\tnm",
                  f"filterInsns\t{flt['insns']}\tCOUNT\tnm -S / 8",
                  "filterAllow\t" + ",".join(map(str, flt["allow"])) + f"\tSET\t{ch}",
                  "filterAllowHex\t" + ",".join(map(hex, flt["allow"])) + f"\tSET\t{ch}",
                  f"filterAllowCount\t{len(flt['allow'])}\tCOUNT\tjeq on nr"]
        os.makedirs(os.path.dirname(m.facts_tsv), exist_ok=True)
        open(m.facts_tsv, "w").write("\n".join(T) + "\n")
    for path, L in outs:
        os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
    for path, L in outs:
        long = [l for l in "\n".join(L).split("\n") if len(l) > 100]
        if long:
            raise Refuse(f"{path}: {len(long)} lines over 100: {long[0][:60]}")
        open(path, "w").write("\n".join(L))


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    main(sys.argv[1])
