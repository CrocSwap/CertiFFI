#!/usr/bin/env python3
"""Generic card generator (kit lane G, Doug D1999).

Input: a card spec (python module or JSON) with
  name      Lean namespace suffix, e.g. "LessThanBit"
  words     list of 32-bit instruction words (ints)
  effects   per word: (kind, operands...) -- the DECLARED effect; the tool decodes each word itself and
            refuses on mismatch, so the table is never trusted.
Kinds (straight-line subset, SvebCardKit lemmas):
  ('orr'|'orn'|'and'|'bic', d, n, m)  shifted-register logical, shift 0, 64-bit   (regForm_gprR)
  ('sub', d, n, m)                    SUB shifted register, shift 0, 64-bit       (regForm_gprR)
  ('addasr', d, n, m, sh)             ADD d, n, m, ASR #sh, 64-bit (kit: sh = 63)  (regForm_gprR)
  ('lsr', d, n, sh)                   LSR d, n, #sh (UBFM; kit: d=0, n=8, sh=63)   (regForm_gprR)
  ('ldp', t, t2, lo, hi)              LDP 64-bit signed offset, Rn != sp          (ldp_gpr)
                                      lo/hi name limbs; spec.limbs[name] = (Rn, byte offset) is
                                      checked against the decode (lo at off, hi at off + 8)
  ('ret',)                            RET x30                                     (ret_gpr_K)
Output: per-word Lean text (Steps.stepN; Body/Frame in later pieces).
"""
import hashlib, struct, sys

VERSION = 'card-gen 0.2 (G1)'

def elf_words(path, sha256, symbol):
    """Read a function's instruction words from a pinned ELF64 (little-endian) image.
    Refuses if the file's sha256 differs from the pin, or the symbol is missing/ambiguous.
    Returns (words, vaddr, file offset, size)."""
    data = open(path, 'rb').read()
    got = hashlib.sha256(data).hexdigest()
    if got != sha256:
        raise Refuse(f'ELF sha256 {got} != pinned {sha256}')
    if data[:4] != b'\x7fELF' or data[4] != 2 or data[5] != 1:
        raise Refuse('not an ELF64 little-endian image')
    shoff, = struct.unpack_from('<Q', data, 0x28)
    shentsize, shnum = struct.unpack_from('<HH', data, 0x3a)
    phoff, = struct.unpack_from('<Q', data, 0x20)
    phentsize, phnum = struct.unpack_from('<HH', data, 0x36)
    secs = [struct.unpack_from('<IIQQQQIIQQ', data, shoff + i * shentsize) for i in range(shnum)]
    hits = []
    for sec in secs:
        if sec[1] != 2:  # SHT_SYMTAB
            continue
        strtab = secs[sec[6]]
        for j in range(sec[5] // sec[9]):
            name_off, info, other, shndx, value, size = struct.unpack_from('<IBBHQQ', data, sec[4] + j * sec[9])
            p = strtab[4] + name_off
            name = data[p:data.index(b'\0', p)].decode()
            if name == symbol:
                hits.append((value, size))
    if len(hits) != 1:
        raise Refuse(f'symbol {symbol}: {len(hits)} matches in .symtab')
    value, size = hits[0]
    for i in range(phnum):
        ptype, flags, off, vaddr, paddr, filesz, memsz, align = struct.unpack_from('<IIQQQQQQ', data, phoff + i * phentsize)
        if ptype == 1 and vaddr <= value and value + size <= vaddr + filesz:
            fo = off + (value - vaddr)
            return list(struct.unpack_from(f'<{size // 4}I', data, fo)), value, fo, size
    raise Refuse(f'symbol {symbol} not inside a PT_LOAD segment')

def check_image(m):
    """C1: the spec's words must be the pinned image's bytes at the symbol."""
    ws, va, fo, size = elf_words(m.elf, m.elf_sha256, m.symbol)
    if list(m.words) != ws:
        raise Refuse(f'spec words != ELF bytes at {m.symbol} ({len(m.words)} vs {len(ws)} words)')
    return dict(sha256=m.elf_sha256, symbol=m.symbol, vaddr=va, offset=fo, size=size)

def bits(w, lo, n):
    return (w >> lo) & ((1 << n) - 1)

LOGICAL = {  # kind -> (opc, N, form, op, inv, expr)
    'and': (0, 0, 'And', 'AND', 'false', '{n} &&& {m}'),
    'bic': (0, 1, 'Bic', 'AND', 'true', '{n} &&& ~~~{m}'),
    'orr': (1, 0, 'Orr', 'ORR', 'false', '{n} ||| {m}'),
    'orn': (1, 1, 'Orn', 'ORR', 'true', '{n} ||| ~~~{m}'),
}

class Refuse(Exception):
    pass

def decode(w):
    """Decode a word into an effect tuple, for the supported shapes only."""
    sf = bits(w, 31, 1)
    if bits(w, 24, 5) == 0b01010 and sf == 1:  # logical shifted register
        opc, shift, N, rm, imm6, rn, rd = (bits(w, 29, 2), bits(w, 22, 2), bits(w, 21, 1),
                                           bits(w, 16, 5), bits(w, 10, 6), bits(w, 5, 5), bits(w, 0, 5))
        if shift == 0 and imm6 == 0:
            for k, (o, n_, *_r) in LOGICAL.items():
                if (o, n_) == (opc, N):
                    return (k, rd, rn, rm)
    if bits(w, 24, 5) == 0b01011 and bits(w, 21, 1) == 0 and sf == 1:  # add/sub shifted register
        op, S, shift, rm, imm6, rn, rd = (bits(w, 30, 1), bits(w, 29, 1), bits(w, 22, 2), bits(w, 16, 5),
                                          bits(w, 10, 6), bits(w, 5, 5), bits(w, 0, 5))
        if S == 0 and op == 1 and shift == 0 and imm6 == 0:
            return ('sub', rd, rn, rm)
        if S == 0 and op == 0 and shift == 2:
            return ('addasr', rd, rn, rm, imm6)
    if w & 0xffc00000 == 0xd3400000 and bits(w, 16, 6) == 63 and bits(w, 10, 6) == 63:  # UBFM = LSR #63
        return ('lsr', bits(w, 0, 5), bits(w, 5, 5), 63)
    if w & 0xffc00000 == 0xa9400000:  # LDP 64-bit signed offset: (Rt, Rt2, Rn, byte offset)
        imm7 = bits(w, 15, 7)
        return ('ldp', bits(w, 0, 5), bits(w, 10, 5), bits(w, 5, 5), (imm7 - 128 if imm7 & 64 else imm7) * 8)
    if w == 0xd65f03c0:
        return ('ret',)
    raise Refuse(f'unsupported word {w:#010x}')

def check(words, effects, limbs):
    """limbs: name -> (base register, byte offset) for every loaded value (RG1)."""
    if len(words) != len(effects):
        raise Refuse(f'{len(words)} words but {len(effects)} effects')
    for k, (w, e) in enumerate(zip(words, effects)):
        d = decode(w)
        if d[0] == 'ldp':
            ok = (e[0] == 'ldp' and len(e) == 5 and (e[1], e[2]) == (d[1], d[2])
                  and limbs.get(e[3]) == (d[3], d[4]) and limbs.get(e[4]) == (d[3], d[4] + 8))
        else:
            ok = tuple(d) == tuple(e[:len(d)]) and len(e) == len(d)
        if not ok:
            raise Refuse(f'word {k} {w:#010x}: decodes to {d}, declared {e}')
        if d[0] in ('orr', 'orn', 'and', 'bic', 'sub', 'addasr') and 31 in d[1:]:
            raise Refuse(f'word {k}: register 31 (zr/sp) operand not supported by the kit hWg')
        if d[0] == 'addasr' and d[4] != 63:
            raise Refuse(f'word {k}: kit addAsr_hWg supports only asr #63; needs lane L1')
        if d[0] == 'lsr' and (d[1], d[2], d[3]) != (0, 8, 63):
            raise Refuse(f'word {k}: kit UBFM supports only lsr x0, x8, #63 (U.ux); needs lane L1')
        if d[0] == 'ldp' and (d[3] == 31 or d[1] == 31 or d[2] == 31 or d[1] == d[2]):
            raise Refuse(f'word {k}: LDP with sp/zr or Rt = Rt2 not supported by ldp_gpr')
        if d[0] == 'ldp' and d[3] in (d[1], d[2]):
            raise Refuse(f'word {k}: LDP base overwritten by its own load (conservative; not in the kit golden)')

G = 's.regs.gpr[{}]'
DEC = '(by decide +kernel)'

def asm(e):
    k = e[0]
    if k in LOGICAL or k == 'sub':
        return f'{k} x{e[1]}, x{e[2]}, x{e[3]}'
    if k == 'addasr':
        return f'addasr x{e[1]}, x{e[2]}, x{e[3]}'  # (golden doc form; = add .., asr #63)
    if k == 'lsr':
        return f'lsr x{e[1]}, x{e[2]}, #63'
    raise ValueError(k)

def head(n, w, e, d, expr):
    return (f'/-- Word {n}: `{asm(e)}` ({w:#010x}#32). -/\n'
            f'theorem step{n} (hw : w = {w:#010x}#32) :\n'
            f'    ∃ sExec : State, (∃ sF drawn, ReachExec s sF sExec drawn w) ∧ projRegs sExec = projRegs s ∧ '
            f't.regs._PC = s.regs._PC + 4#64 ∧\n'
            f'      t.mem = sExec.mem ∧ t.regs.gpr = s.regs.gpr.setIfInBounds {d} ({expr}) := by\n')

def step_text(n, w, e):
    k = e[0]
    FI = 'IsaWitness.Forms.Impl.Forms'
    if k in LOGICAL:
        _, d, rn, rm = e
        opc, N, form, op, inv, ex = LOGICAL[k]
        lit = f'⟨1#1, 0#2, {rm}#5, 0#6, {rn}#5, {d}#5⟩'
        expr = ex.format(n=G.format(rn), m=G.format(rm))
        return head(n, w, e, d, expr) + (
            f'  have := regForm_gprR I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw\n'
            f'    (D := {FI}.LogicalShift.{form}.data) (hdata := rfl) (hcf := hw ▸ {DEC})\n'
            f'    (x := ({lit} : {FI}.LogicalShift.{form}.Fields))\n'
            f'    (hx := hw ▸ {DEC})\n'
            f'    (Wr := {FI}.LogicalShift.writeResult .LogicalOp_{op} {inv} false\n'
            f'      ({FI}.LogicalShift.{form}.operands {lit}))\n'
            f'    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ {DEC}) real)\n'
            f'    (hbti := hbti _) (hW := logical_hW _ _ _ {DEC} {DEC} {DEC}) (d := {d})\n'
            f'    (F := fun g => {FI}.LogicalImm.applyOp .LogicalOp_{op} g[{rn}]\n'
            f'      ({FI}.AddSubImm.opnd2 {inv} g[{rm}]))\n'
            f'    (hWg := fun r => logical_hWg _ _ _ {" ".join([DEC]*6)} r) (hend := hend)\n'
            f'  simpa [{FI}.LogicalImm.applyOp, {FI}.AddSubImm.opnd2]\n'
            f'    using this\n')
    if k in ('sub', 'addasr'):
        _, d, rn, rm = e[:4]
        sh = e[4] if k == 'addasr' else 0
        if k == 'sub':
            lit, form, opb = f'⟨1#1, 0#2, {rm}#5, 0#6, {rn}#5, {d}#5⟩', 'Sub', 'true'
            F, hwg, expr = f'g[{rn}] - g[{rm}]', 'sub_hWg', f'{G.format(rn)} - {G.format(rm)}'
        else:
            lit, form, opb = f'⟨1#1, 2#2, {rm}#5, {sh}#6, {rn}#5, {d}#5⟩', 'Add', 'false'
            F, hwg = f'g[{rn}] + g[{rm}].sshiftRight {sh}', 'addAsr_hWg'
            expr = f'{G.format(rn)} + {G.format(rm)}.sshiftRight {sh}'
        return head(n, w, e, d, expr) + (
            f'  exact regForm_gprR I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw\n'
            f'    (D := {FI}.AddSubShift.{form}.data) (hdata := rfl) (hcf := hw ▸ {DEC})\n'
            f'    (x := ({lit} : {FI}.AddSubShift.Fields)) (hx := hw ▸ {DEC})\n'
            f'    (Wr := {FI}.AddSubShift.writeResult false {opb} {lit})\n'
            f'    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_addSub_prog _ _ _ {DEC}) real)\n'
            f'    (hbti := hbti _) (hW := addSub_hW _ _ {DEC}) (d := {d})\n'
            f'    (F := fun g => {F})\n'
            f'    (hWg := fun r => {hwg} _ {" ".join([DEC]*6)} r) (hend := hend)\n')
    if k == 'lsr':
        _, d, rn, sh = e
        expr = f'{G.format(rn)} >>> {sh}'
        return (f'/-- Word {n}: `lsr x{d}, x{rn}, #{sh}` ({w:#010x}, UBFM). -/\n'
                f'theorem step{n} (hw : w = {w:#010x}#32) :\n'
                f'    ∃ sExec : State, (∃ sF drawn, ReachExec s sF sExec drawn w) ∧ projRegs sExec = projRegs s ∧ '
                f't.regs._PC = s.regs._PC + 4#64 ∧\n'
                f'      t.mem = sExec.mem ∧ t.regs.gpr = s.regs.gpr.setIfInBounds {d} ({expr}) := by\n'
                f'  have hm : ({FI}.Bitfield.masks U.ux).isSome = true := {DEC}\n'
                f'  exact regForm_gprR I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw\n'
                f'    (D := {FI}.Bitfield.Ubfm.data) (hdata := rfl) (hcf := hw ▸ {DEC})\n'
                f'    (x := U.ux) (hx := hw ▸ {DEC})\n'
                f'    (Wr := {FI}.Bitfield.writeResult false true U.ux\n'
                f'      (({FI}.Bitfield.masks U.ux).get hm).1\n'
                f'      (({FI}.Bitfield.masks U.ux).get hm).2)\n'
                f'    (hprog := kit_guardedCases_shape _ _ _ _ _ {DEC} _ _ _ (kit_bitfield_prog _ _ _ {DEC} hm) real)\n'
                f'    (hbti := hbti _) (hW := ubfm_hW _ _) (d := {d}) (F := fun g => g[{rn}] >>> {sh})\n'
                f'    (hWg := fun r => U.lsr_wr_gen _ {DEC} _ _ (ubfm_masks_get hm).1 (ubfm_masks_get hm).2 r)\n'
                f'    (hend := hend)\n')
    return None  # ldp/ret are handled in Body (G2)

def steps_section(words, effects):
    out = []
    for n, (w, e) in enumerate(zip(words, effects)):
        t = step_text(n, w, e)
        if t:
            out.append(t)
    return '\n'.join(out)

if __name__ == '__main__':
    import importlib.util
    spec = importlib.util.spec_from_file_location('card', sys.argv[1])
    m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
    check(m.words, m.effects, m.limbs)
    if getattr(m, 'elf', None):
        print('-- image:', check_image(m), file=sys.stderr)
    print(steps_section(m.words, m.effects))
