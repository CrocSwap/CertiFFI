# SPDX-License-Identifier: Apache-2.0
"""D2469. Derive the seal-time scan bounds from the signer's mimalloc instruction fields."""
import hashlib, os, struct, sys
from pathlib import Path

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from factsloc import Img, Refuse  # noqa: E402


def seal_data(img, filter_symbol):
    init = "_Z17_mi_page_map_initv"
    put = "_ZL26mi_page_map_set_range_primP9mi_page_smmm"
    abandon = "_Z23_mi_arenas_page_abandonP9mi_page_sP10mi_theap_s"
    fields = []

    # Decode only the instruction classes used by the three layout computations.
    # A locator is the unique matching dataflow inside the named function.
    def unique(items, label):
        hits = list(items)
        if len(hits) != 1:
            raise Refuse(f"{label}: {len(hits)} matches")
        return hits[0]

    def add(name, fn, index, value, lsb, width):
        fields.append((name, value, f"{fn}+{index*4:#x} bits {lsb+width-1}:{lsb}"))
        return value

    def movz(w, rd):
        return w >> 21 == 0b01010010100 and w & 31 == rd

    def imm16(w):
        return (w >> 5) & 65535

    def immediate(w, op, rn, rd):
        return w >> 22 == op and (w >> 5) & 31 == rn and w & 31 == rd

    def reg(w, op, rm, ctrl, rn, rd):
        return (w >> 21 == op and (w >> 16) & 31 == rm and (w >> 10) & 63 == ctrl
                and (w >> 5) & 31 == rn and w & 31 == rd)

    def checked_words(name):
        pc, code = img.words(name)
        addr, size, _ = img.sym(name, func=True)
        if pc != addr or size != len(code)*4 or bytes().join(
                struct.pack("<I", w) for w in code) != img.read(addr, size):
            raise Refuse(f"{name}: instruction stream disagrees with pinned bytes")
        return pc, code

    pc, ws = checked_words(init)
    cmp64, sub64, add64 = 0b1111000100, 0b1101000100, 0b1001000100
    csel, dp2 = 0b10011010100, 0b10011010110
    j = unique((i for i in range(3, len(ws)-8)
                if immediate(ws[i], cmp64, 9, 31)
                and reg(ws[i+1], csel, 11, 8 << 2, 9, 9)
                and immediate(ws[i+2], cmp64, 9, 31)
                and reg(ws[i+3], csel, 10, 3 << 2, 9, 9)
                and movz(ws[i+4], 10) and imm16(ws[i+4]) == 1
                and reg(ws[i+5], dp2, 9, 8, 10, 11)
                and immediate(ws[i+6], sub64, 9, 9)
                and reg(ws[i+7], dp2, 9, 8, 10, 10)
                and reg(ws[i+8], 0b11001000100, 31, 63, 12, 11)), "map clamp")
    bounds = []
    for rd, ix in ((11, j), (10, j+2)):
        val = (ws[ix] >> 10) & 4095
        k = unique((k for k in range(j) if movz(ws[k], rd) and imm16(ws[k]) == val),
                   "bound source")
        bounds.append(add("minBits" if rd == 11 else "maxBits", init, k, val, 5, 16))
    lo, hi = bounds
    shift = add("l1Shift", init, j+6, (ws[j+6] >> 10) & 4095, 10, 12)
    adrp, plus = ws[j-2:j]
    delta = ((adrp >> 5 & ((1 << 19) - 1)) << 2) | (adrp >> 29 & 3)
    target = ((pc + 4*(j-2)) & ~4095) + (((delta ^ (1 << 20)) - (1 << 20)) << 12)
    target += plus >> 10 & 4095
    addr, size, _ = img.sym("_mi_page_map_max_address")
    if (adrp >> 31 != 1 or adrp >> 24 & 31 != 0b10000 or adrp & 31 != 12
            or not immediate(plus, add64, 12, 12) or target != addr or size != 8):
        raise Refuse("max-address store target changed")
    fields.append(("maxAddressOff", addr, "symbol _mi_page_map_max_address"))

    _, ws = checked_words(put)
    ubfm = 0b1101001101
    k, bits = unique(((i, (w >> 16) & 63) for i, w in enumerate(ws)
                      if immediate(w, ubfm, 1, 8) and (w >> 10) & 63 == 63
                      and any(movz(x, 27) and imm16(x)+1 == 1 << ((w >> 16) & 63)
                              for x in ws[:i])), "map index shift")
    add("l2Bits", put, k, bits, 16, 6)
    if not shift < lo <= hi < 64:
        raise Refuse("inconsistent map dimensions")

    _, ws = checked_words(abandon)
    k = unique((i for i in range(len(ws)-3) if immediate(ws[i], cmp64, 0, 31)
                and ws[i+1] >> 24 == 0b01010100 and ws[i+1] & 31 == 8
                and reg(ws[i+3], 0b10101010000, 0, 0, 31, 21)), "bin check")
    last = add("lastBin", abandon, k, (ws[k] >> 10) & 4095, 10, 12)
    j = unique((i for i in range(k+4, len(ws)) if immediate(ws[i], ubfm, 21, 21)
                and (ws[i] >> 10 & 63)+1 == (ws[i] >> 16 & 63)), "counter stride")
    stride = 1 << (64 - (ws[j] >> 16 & 63))
    fields.append(("stride", stride, f"{abandon}+{4*j:#x} LSL x21 (UBFM immr)"))
    k = unique((i+2 for i in range(j+1, len(ws)-2)
                if reg(ws[i], 0b10001011000, 21, 0, 23, 8)
                and movz(ws[i+1], 0) and imm16(ws[i+1]) == 1
                and immediate(ws[i+2], add64, 8, 1)), "counter offset")
    off = add("counterOff", abandon, k, ws[k] >> 10 & 4095, 10, 12)
    if stride != 8 or off + (last + 1) * stride > img.sym("mi_process_heap_main")[1]:
        raise Refuse("counter array outside main heap")
    va, length, _ = img.sym(filter_symbol)
    words = [w for (w,) in struct.iter_unpack("<Q", img.read(va, length))]
    return fields, words

def main(spec_path, *, image=None):
    import importlib.util
    spec = importlib.util.spec_from_file_location("spec", spec_path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    img = Img(image if image is not None else m.elf)
    if hashlib.sha256(img.d).hexdigest() != m.sha256:
        raise Refuse("not the pinned ELF")
    fields, words = seal_data(img, m.filter_symbol)
    ns = m.ns.rsplit(".", 1)[0] + ".SealFacts"
    lines = ["/- SPDX-License-Identifier: Apache-2.0 -/", "module", "/-!",
             "# Seal layout and seccomp program", "",
             "Generated by tools/card-gen/sealdata.py from the ELF with sha256",
             f"`{m.sha256}`", "(the pinned image of tools/programs.tsv). Do not edit.",
             "-/", "@[expose] public section", f"namespace {ns}", ""]
    for name, value, source in fields:
        lines += [f"/-- {source} -/", f"def {name} : Nat := {value:#x}"]
    lines += ["", f"/-- {m.filter_symbol} in little-endian 64-bit words. -/",
              "def filterWords : List Nat := ["]
    for j in range(0, len(words), 4):
        lines.append("  " + ", ".join(map(str, words[j:j+4])) + ",")
    lines += ["]", "", f"end {ns}", ""]
    Path(m.defs_path).with_name("SealFacts.lean").write_text("\n".join(lines))


if __name__ == "__main__":
    main(sys.argv[1])
