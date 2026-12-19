# SPDX-License-Identifier: Apache-2.0
"""D2469: every bit in each source instruction is checked. Run from the repo root."""
import sys, os, importlib.util, hashlib
from pathlib import Path
sys.path.insert(0, os.path.abspath("CertiFFI/Programs/Signer/Checks/card-gen"))
from sealdata import seal_data
from factsloc import Img, Refuse

spec = importlib.util.spec_from_file_location("spec", "CertiFFI/Programs/Signer/Inputs/golden/signer_facts_v2_spec.py")
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
raw = Path(sys.argv[1]).read_bytes()
if hashlib.sha256(raw).hexdigest() != m.sha256:
    raise Refuse("wrong v2 ELF")
original = Img(raw)
fields, words = seal_data(original, m.filter_symbol)
if len(fields) != 8 or 8 * len(words) != original.sym(m.filter_symbol)[1]:
    raise AssertionError("incomplete seal data")
class Changed(Img):
    def words(self, name):
        v, ws = super().words(name)
        if name == self.func:
            ws[self.idx] ^= 1 << self.bit
        return v, ws

img = Changed(raw)
tests = 0
for img.func, indices in [
    ("_Z17_mi_page_map_initv", [10, *range(17, 29)]),
    ("_ZL26mi_page_map_set_range_primP9mi_page_smmm", [19, 24]),
    ("_Z23_mi_arenas_page_abandonP9mi_page_sP10mi_theap_s", [17, 18, 20, 29, 34, 35, 36])]:
    for img.idx in indices:
        for img.bit in range(32):
            try:
                seal_data(img, m.filter_symbol)
            except Refuse:
                tests += 1
                continue
            raise AssertionError((img.func, img.idx, img.bit))
print(tests, "instruction bit perturbations rejected")
