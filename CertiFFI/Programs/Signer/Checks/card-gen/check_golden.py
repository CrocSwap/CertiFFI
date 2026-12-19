#!/usr/bin/env python3
"""Golden test: regenerate lessThanBit's Steps step lemmas and compare (modulo whitespace) with the
generated CertiFFI/Programs/Signer/Function/Card/LessThanBit/Steps.lean. Usage: check_golden.py <repo root> <v1 ELF>"""
import importlib.util, os, re, sys
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import cardgen
spec = importlib.util.spec_from_file_location('s', os.path.join(here, '../../Inputs/golden', 'lessThanBit_spec.py'))
m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
m.elf = sys.argv[2]
m.words = m.bind(m.elf)
print('image:', cardgen.check_image(m))
src = open(os.path.join(sys.argv[1], 'CertiFFI/Programs/Signer/Function/Card/LessThanBit/Steps.lean')).read()
def normalize(text):
    # The owner templates replace the generated instruction descriptions with
    # neutral word numbers. Compare the complete sequence of theorem bodies.
    text = re.sub(r"/--.*?-/", "", text, flags=re.S)
    return re.sub(r"\s+", "", text)

i = src.index("theorem step2 ")
j = src.index("end CertiFFI.Programs.Signer.Function.Card.LessThanBit.Steps", i)
gold = normalize(src[i:j])
gen = normalize(cardgen.steps_section(m.words, m.effects))
if gold != gen:
    sys.exit("Steps: DIFF")
print("Steps: EQUAL")
