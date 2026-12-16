#!/usr/bin/env python3
"""Regenerate lessThanBit's Defs blocks, Steps step lemmas and Body from the golden spec into a scratch
tree, and write the signature-check file for the elaborated diff (reviewer-3 C3/RG2).
Usage: regen.py <repo> <golden dir (Defs/Steps/Body .lean)> <out dir> <out sig.lean>
Prints the exact-text results: Defs blocks and Body must be EXACT (Steps differs from the golden only
in spacing inside terms, e.g. '&&&s.regs', so Steps is judged by the build + signature diff)."""
import importlib.util, os, re, sys
R, G, O, sig = sys.argv[1:5]
sys.path.insert(0, os.path.join(R, 'tools/card-gen')); import cardgen
sp = importlib.util.spec_from_file_location('s', os.path.join(R, 'tools/card-gen/golden/lessThanBit_spec.py'))
m = importlib.util.module_from_spec(sp); sp.loader.exec_module(m)
cardgen.check(m.words, m.effects, m.limbs); print('image:', cardgen.check_image(m))
rd = lambda f: open(os.path.join(G, f)).read()
defs, steps, body = rd('Defs.lean'), rd('Steps.lean'), rd('Body.lean')
ok = True
for label, blk in [('Rs/step/run', cardgen.defs_semantics(m)), ('track', cardgen.defs_track(m)),
                   ('words', cardgen.defs_words(m)), ('LdpSite', cardgen.defs_ldpsite(m))]:
    ok &= blk in defs; print(f'Defs {label}:', 'EXACT' if blk in defs else 'MISSING')
gbody = cardgen.body_file(m)
ok &= gbody == body; print('Body:', 'EXACT' if gbody == body else 'DIFF')
i = steps.index('/-- Word 2:'); j = steps.index(f'end {cardgen.NS}{m.name}.Steps')
gsteps = steps[:i] + cardgen.steps_section(m.words, m.effects) + '\n' + steps[j:]
# the scratch Defs is the golden frame with every generated block substituted in
gdefs = defs
for blk in [cardgen.defs_semantics(m), cardgen.defs_track(m), cardgen.defs_words(m), cardgen.defs_ldpsite(m)]:
    gdefs = gdefs.replace(blk, blk)
for f, t in [('Defs.lean', gdefs), ('Steps.lean', gsteps), ('Body.lean', gbody)]:
    open(os.path.join(O, f), 'w').write(t)
ns = f'{cardgen.NS}{m.name}.'
names = [f'Steps.{n}' for n in re.findall(r'theorem (step\d+) ', cardgen.steps_section(m.words, m.effects))]
names += re.findall(r'theorem (body\d+) ', gbody)
open(sig, 'w').write(f'import {ns[:-1]}.Body\nset_option pp.explicit true\nset_option pp.proofs true\n' +
                     ''.join(f'#check @{ns}{n}\n#print axioms {ns}{n}\n' for n in names))
print(len(names), 'lemmas in the signature check')
sys.exit(0 if ok else 1)
