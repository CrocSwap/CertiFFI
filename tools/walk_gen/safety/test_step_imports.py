# SPDX-License-Identifier: Apache-2.0
"""A generated file imports the module of every theorem that its loads and stores use."""
import re
import unittest
from pathlib import Path
from types import SimpleNamespace

from . import compose, loop_memory
from ..emit_block import LOOSE_INDEXED, LOOSE_LOADS, LOOSE_STORES
from ..encodings import decode

LIBRARY = Path(__file__).resolve().parents[3] / "CertiFFI" / "Card"
# What `certification._paths` imports for every function.
ALWAYS = ("Certify", "LayoutPlan", "Loop", "LoopControl", "TransferOps", "ByteAccess", "Finish", "LoopEnd", "LoopBranch", "LoopArray",
          "LoadPost", "Return")


def samples():
    """One word for each load and store of one register: size, class, operation and the two bits that choose the form."""
    found = {}
    for size in range(4):
        for top in (0x38000000, 0x39000000):
            for middle in range(8):
                for form in range(4):
                    word = size << 30 | top | middle << 21 | (3 << 13 if middle & 1 else 1 << 15) | form << 10 | 1 << 5 | 2
                    try:
                        row = decode("f", 0, word, compose.ENCODINGS)
                        loop_memory.access(row)
                    except (ValueError, NotImplementedError, AttributeError):
                        continue
                    found.setdefault(row.tag, row)
    return found


class Imports(unittest.TestCase):
    def test_every_step_theorem_is_imported(self):
        imports, defined = {}, {}
        for path in LIBRARY.rglob("*.lean"):
            text, name = path.read_text(), "CertiFFI.Card." + ".".join(path.relative_to(LIBRARY).with_suffix("").parts)
            imports[name] = re.findall(r"^(?:public )?import (CertiFFI\.\S+)", text, re.M)
            for theorem in re.findall(r"^theorem (?:\S+\.)?(step\w*Timed)\b", text, re.M):
                defined.setdefault(theorem, set()).add(name)

        def reach(names):
            seen, todo = set(), list(names)
            while todo:
                name = todo.pop()
                if name in imports and name not in seen:
                    seen.add(name)
                    todo += imports[name]
            return seen
        always, rows = reach("CertiFFI.Card.Entry.CallSafety." + n for n in ALWAYS), samples()
        self.assertEqual(loop_memory.SUPPORTED - rows.keys(), {"strPre"})   # Only on SP, with its own form.
        loose = LOOSE_LOADS | LOOSE_INDEXED | LOOSE_STORES | {"ldrU", "ldrPost"}
        for tag, row, any_address in sorted([(t, r, False) for t, r in rows.items()] + [(t, rows[t], True) for t in loose],
                                            key=lambda x: (x[0], x[2])):
            with self.subTest(tag, any_address=any_address):
                step = loop_memory.step(row, 0, pre="t", post="u", address="a", addr_eq="e", span="s", perm="p", stack="k",
                                        data="d" if tag.startswith("ld") else None, byte_aligned=any_address)
                if any_address:     # Nothing about alignment is asked, and the theorem is the one without it.
                    self.assertNotIn("aligned", step)
                    self.assertRegex(step, r"\bstep\w*NormalTimed\b")
                program = SimpleNamespace(blocks=[SimpleNamespace(steps=[SimpleNamespace(tag=tag)])], skeleton=None, rows=[row],
                                          keep_flags=frozenset(), byte_aligned_loads=frozenset({0} if any_address else ()))
                known = always | reach(compose.scalar_imports(program))
                for theorem in re.findall(r"\bstep\w*Timed\b", step):
                    self.assertTrue(defined[theorem] & known, theorem)


if __name__ == "__main__":
    unittest.main()
