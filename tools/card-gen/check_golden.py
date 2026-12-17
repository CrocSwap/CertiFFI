#!/usr/bin/env python3
"""Golden test: regenerate lessThanBit's Steps step lemmas and compare (modulo whitespace) with the
checked-in CertiFFI/Generic/Card/LessThanBit/Steps.lean. Usage: check_golden.py <repo root>"""
import importlib.util, os, re, sys
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import cardgen
spec = importlib.util.spec_from_file_location('s', os.path.join(here, 'golden', 'lessThanBit_spec.py'))
m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
cardgen.check(m.words, m.effects, m.limbs)
print('image:', cardgen.check_image(m))
src = open(os.path.join(sys.argv[1], 'CertiFFI/Generic/Card/LessThanBit/Steps.lean')).read()
i = src.index('/-- Word 2:'); j = src.index('end CertiFFI.Generic.Card.LessThanBit.Steps')
gold = re.sub(r'\s+', '', src[i:j]); gen = re.sub(r'\s+', '', cardgen.steps_section(m.words, m.effects))
print('Steps: EQUAL' if gold == gen else 'Steps: DIFF'); sys.exit(0 if gold == gen else 1)
