#!/usr/bin/env python3
"""Splice regenerated step lemmas into the golden Steps.lean frame; write the signature-check file.
Usage: regen_steps.py <repo> <golden Steps.lean> <out Steps.lean> <out sig.lean>"""
import importlib.util, os, re, sys
R, gold, out, sig = sys.argv[1:5]
sys.path.insert(0, os.path.join(R, 'tools/card-gen')); import cardgen
sp = importlib.util.spec_from_file_location('s', os.path.join(R, 'tools/card-gen/golden/lessThanBit_spec.py'))
m = importlib.util.module_from_spec(sp); sp.loader.exec_module(m)
cardgen.check(m.words, m.effects, m.limbs); cardgen.check_image(m)
src = open(gold).read()
i = src.index('/-- Word 2:'); j = src.index('end CertiFFI.Generic.Card.LessThanBit.Steps')
gen = cardgen.steps_section(m.words, m.effects)
open(out, 'w').write(src[:i] + gen + '\n' + src[j:])
ns = 'CertiFFI.Generic.Card.LessThanBit.Steps.'
names = re.findall(r'theorem (step\d+)', gen)
open(sig, 'w').write('import CertiFFI.Generic.Card.LessThanBit.Steps\nset_option pp.explicit true\n'
                     'set_option pp.proofs true\n' + ''.join(f'#check @{ns}{n}\n#print axioms {ns}{n}\n' for n in names))
