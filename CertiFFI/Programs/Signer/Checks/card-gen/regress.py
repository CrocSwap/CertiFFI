#!/usr/bin/env python3
"""card-gen regression (reviewer-3 G4 (3)): each negative must be REFUSED, each positive accepted.
Usage: regress.py V1_ELF"""
import importlib.util, os, sys, types
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here)
import cardgen

def load(f):
    sp = importlib.util.spec_from_file_location('s', os.path.join(here, '../../Inputs/golden', f))
    m = importlib.util.module_from_spec(sp); sp.loader.exec_module(m)
    return types.SimpleNamespace(**{k: getattr(m, k) for k in dir(m) if not k.startswith('_')})

def variant(m, **kw):
    v = types.SimpleNamespace(**vars(m)); v.words = list(m.words); v.effects = list(m.effects)
    for k, f in kw.items():
        f(v) if callable(f) else setattr(v, k, f)
    return v

ltb, syn = load('lessThanBit_spec.py'), load('synth_spec.py')
ltb.elf = sys.argv[1]
ltb.words = ltb.bind(ltb.elf)
def full(m, synthetic=False):
    cardgen.check(m.words, m.effects, m.limbs)
    if getattr(m, 'elf', None):
        cardgen.check_image(m)
    elif not synthetic:
        raise cardgen.Refuse('no image')

def flip(i, bit=0):
    def f(v): v.words[i] ^= 1 << bit
    return f
def eff(i, e):
    def f(v): v.effects[i] = e
    return f
def word(i, w):
    def f(v): v.words[i] = w
    return f

NEG = [
  ('flipped word vs the pinned image', variant(ltb, a=flip(5, 0)), False),
  ('flipped word, effect table edited to match (image catches it)',
   variant(ltb, a=word(2, cardgen.encode(('orr', 12, 8, 12))), b=eff(2, ('orr', 12, 8, 12))), False),
  ('wrong ELF sha256', variant(ltb, elf_sha256='0' * 64), False),
  ('ldp wrong base (x2 for x1)', variant(ltb, a=word(0, cardgen.encode_ldp(8, 11, 2, 8))), False),
  ('ldp wrong offset (+24 for +8)', variant(ltb, a=word(0, cardgen.encode_ldp(8, 11, 1, 24))), False),
  ('ldp b-entry from the a base (x0)', variant(ltb, a=word(0, cardgen.encode_ldp(8, 11, 0, 8))), False),
  ('wrong declared effect (orr for orn)', variant(ltb, a=eff(2, ('orr', 12, 8, 9))), False),
  ('ldp Rt = 31', variant(syn, a=word(0, cardgen.encode_ldp(31, 6, 4, 16)), b=eff(0, ('ldp', 31, 6, 'q0', 'q1'))), True),
  ('ldp Rn = sp', variant(syn, a=word(0, cardgen.encode_ldp(5, 6, 31, 16)), limbs={**syn.limbs, 'q0': (31, 16), 'q1': (31, 24)}), True),
  ('ALU zr/sp operand (orr x17, x6, xzr)', variant(syn, a=word(3, cardgen.encode(('orr', 17, 6, 31))), b=eff(3, ('orr', 17, 6, 31))), True),
  ('addasr with shift != 63 (needs L1)', variant(syn, a=word(6, cardgen.encode(('addasr', 7, 5, 6, 3))), b=eff(6, ('addasr', 7, 5, 6, 3))), True),
  ('unsupported word (movz)', variant(syn, a=word(2, (0b110100101 << 23) | (1 << 5))), True),
  ('synthetic spec without --synthetic', syn, False),
]
POS = [('lessThanBit golden (image)', ltb, False), ('synthetic (--synthetic)', syn, True)]

bad = 0
for label, m, synth in NEG:
    try:
        full(m, synth); print(f'FAIL  accepted: {label}'); bad += 1
    except cardgen.Refuse as x:
        print(f'ok    refused: {label}: {str(x)[:90]}')
for label, m, synth in POS:
    try:
        full(m, synth); print(f'ok    accepted: {label}')
    except cardgen.Refuse as x:
        print(f'FAIL  refused: {label}: {x}'); bad += 1
try:
    cardgen.generate(variant(syn, a=eff(4, ('ret',)), b=word(4, cardgen.encode(("ret",)))), '/nonexistent', True)
    print('FAIL  accepted: ret not last'); bad += 1
except cardgen.Refuse as x:
    print(f'ok    refused: ret not last: {x}')
print('REGRESSION', 'PASS' if bad == 0 else f'FAIL ({bad})'); sys.exit(1 if bad else 0)
