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
  ('addasr', d, n, m)                 ADD d, n, m, ASR #63, 64-bit                (regForm_gprR)
  ('lsr', d, n)                       LSR d, n, #63 (UBFM; kit supports d=0, n=8)  (regForm_gprR)
  ('ldp', t, t2, lo, hi)              LDP 64-bit signed offset, Rn != sp          (ldp_gpr)
  ('ret',)                            RET x30                                     (ret_gpr_K)
Output: per-word Lean text (Steps.stepN; Body/Frame in later pieces).
"""
import sys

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
        if S == 0 and op == 0 and shift == 2 and imm6 == 63:
            return ('addasr', rd, rn, rm)
    if w & 0xffc00000 == 0xd3400000 and bits(w, 16, 6) == 63 and bits(w, 10, 6) == 63:  # UBFM = LSR #63
        return ('lsr', bits(w, 0, 5), bits(w, 5, 5))
    if w & 0xffc00000 == 0xa9400000:  # LDP 64-bit signed offset
        return ('ldp', bits(w, 0, 5), bits(w, 10, 5), bits(w, 5, 5), bits(w, 15, 7))
    if w == 0xd65f03c0:
        return ('ret',)
    raise Refuse(f'unsupported word {w:#010x}')

def check(words, effects):
    for k, (w, e) in enumerate(zip(words, effects)):
        d = decode(w)
        if d[0] == 'ldp':
            ok = e[0] == 'ldp' and (e[1], e[2]) == (d[1], d[2])
        else:
            ok = tuple(d) == tuple(e[:len(d)]) and len(e) == len(d)
        if not ok:
            raise Refuse(f'word {k} {w:#010x}: decodes to {d}, declared {e}')
        if d[0] in ('orr', 'orn', 'and', 'bic', 'sub', 'addasr') and 31 in d[1:]:
            raise Refuse(f'word {k}: register 31 (zr/sp) operand not supported by the kit hWg')
        if d[0] == 'lsr' and (d[1], d[2]) != (0, 8):
            raise Refuse(f'word {k}: kit UBFM supports only lsr x0, x8, #63 (U.ux); needs lane L1')
        if d[0] == 'ldp' and (d[3] == 31 or d[1] == 31 or d[2] == 31 or d[1] == d[2]):
            raise Refuse(f'word {k}: LDP with sp/zr or Rt = Rt2 not supported by ldp_gpr')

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
        _, d, rn, rm = e
        if k == 'sub':
            lit, form, opb = f'⟨1#1, 0#2, {rm}#5, 0#6, {rn}#5, {d}#5⟩', 'Sub', 'true'
            F, hwg, expr = f'g[{rn}] - g[{rm}]', 'sub_hWg', f'{G.format(rn)} - {G.format(rm)}'
        else:
            lit, form, opb = f'⟨1#1, 2#2, {rm}#5, 63#6, {rn}#5, {d}#5⟩', 'Add', 'false'
            F, hwg = f'g[{rn}] + g[{rm}].sshiftRight 63', 'addAsr_hWg'
            expr = f'{G.format(rn)} + {G.format(rm)}.sshiftRight 63'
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
        _, d, rn = e
        expr = f'{G.format(rn)} >>> 63'
        return (f'/-- Word {n}: `lsr x{d}, x{rn}, #63` ({w:#010x}, UBFM). -/\n'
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
                f'    (hbti := hbti _) (hW := ubfm_hW _ _) (d := {d}) (F := fun g => g[{rn}] >>> 63)\n'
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
    check(m.words, m.effects)
    print(steps_section(m.words, m.effects))
