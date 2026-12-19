#!/usr/bin/env python3
"""Regenerate lessThanBit's card files from the golden spec into a scratch tree and write the
signature-check file for the elaborated diff (reviewer-3 C3/RG2).
Usage: regen.py <repo> <golden dir (the landed .lean files)> <out dir> <out sig.lean> <v1 ELF>
Exact text: Defs generated blocks, Body, FrameSteps, Frame must be EXACT (FrameSteps/Frame/Body come
from templates/ only, no landed file as input). Steps differs from the golden only in spacing inside
terms ('&&&s.regs'), so Steps is judged by the build + signature diff."""
import importlib.util, os, re, sys
R, G, O, sig = sys.argv[1:5]
sys.path.insert(0, os.path.join(R, 'CertiFFI/Programs/Signer/Checks/card-gen')); import cardgen
sp = importlib.util.spec_from_file_location('s', os.path.join(R, 'CertiFFI/Programs/Signer/Inputs/golden/lessThanBit_spec.py'))
m = importlib.util.module_from_spec(sp); sp.loader.exec_module(m)
if len(sys.argv) == 7:
    cardgen.NS = sys.argv[6].replace("/", ".") + "."
m.elf = sys.argv[5]
m.words = m.bind(m.elf)
cardgen.check(m.words, m.effects, m.limbs); print('image:', cardgen.check_image(m))
rd = lambda f: open(os.path.join(G, f)).read()
defs, steps, body = rd('Defs.lean'), rd('Steps.lean'), rd('Body.lean')
frames = os.path.exists(os.path.join(G, 'Frame.lean'))
ok = True
for label, blk in [('Rs/step/run', cardgen.defs_semantics(m)), ('track', cardgen.defs_track(m)),
                   ('words', cardgen.defs_words(m)), ('LdpSite', cardgen.defs_ldpsite(m))]:
    ok &= blk in defs; print(f'Defs {label}:', 'EXACT' if blk in defs else 'MISSING')
out = {'Defs.lean': defs, 'Body.lean': cardgen.body_file(m)}
i = steps.index('/-- Word 2:'); j = steps.index(f'end {cardgen.NS}{m.name}.Steps')
out['Steps.lean'] = steps[:i] + cardgen.steps_section(m.words, m.effects) + '\n' + steps[j:]
if frames:
    out['FrameSteps.lean'] = cardgen.framesteps_file(m); out['Frame.lean'] = cardgen.frame_file(m)
for f in ['Body.lean'] + (['FrameSteps.lean', 'Frame.lean'] if frames else []):
    same = out[f] == rd(f); ok &= same; print(f'{f[:-5]}:', 'EXACT' if same else 'DIFF')
for f, t in out.items():
    open(os.path.join(O, f), 'w').write(t)
ns = f'{cardgen.NS}{m.name}.'
names = [f'Steps.{n}' for n in re.findall(r'theorem (step\d+) ', cardgen.steps_section(m.words, m.effects))]
names += re.findall(r'theorem (body\d+) ', out['Body.lean'])
top = 'Body'
if frames:
    names += [f'Steps.{n}' for n in re.findall(r'theorem (user\d+) ', out['FrameSteps.lean'])]
    names += re.findall(r'theorem (frame\d+|frameAll) ', out['Frame.lean']); top = 'Frame'
open(sig, 'w').write(f'import {ns}{top}\nset_option pp.explicit true\nset_option pp.proofs true\n' +
                     ''.join(f'#check @{ns}{n}\n#print axioms {ns}{n}\n' for n in names))
print(len(names), 'lemmas in the signature check')
sys.exit(0 if ok else 1)
