# SPDX-License-Identifier: Apache-2.0
"""A two-trip caller and a page-relative leaf, in two layouts."""
from walk_gen.encodings import signed
from walk_gen.linked import linked
from walk_gen.linked_reuse import Entry, Family
from walk_gen.program import Program


PROFILE = Program("CertiFFI.Programs.DemoProbe", entry="entry", roots=("leaf",),
                  result_x0=("entry",), result_module="Card.Outcome", runtime_module="System",
                  fixed=(("entry", (2,)),), segments=("leaf", "entry"),
                  image_args="DemoProbeArgs", image_disjoint="DemoProbeDisjoint",
                  recorded_module="Function.Card.CTKernel.TableRecorded")
ENTRIES = (
    Entry("entry", "repeat", "repeatSpec", "Before", "After", (), 16, 16),
    Entry("leaf", "read", "leafSpec", "Before", "After", (), 0, 0, (("dataOff", 8),)),
)
FAMILIES = {"read": Family(join="straight"), "repeat": Family(join="loop")}


class Image:
    entry = 0x1000

    def __init__(self, offset, pages, clobber):
        # STP, MOVZ, ADD, BL, SUBS, B.NE, LDP, RET. The leaf computes
        # the data address with ADRP + ADD. The mutation writes X2 instead.
        self.code = {
            "entry": (0xA9BF7BFD, 0xD2800042, 0x91000400, 0x94000000 | ((offset-12)//4),
                      0xF1000442, 0x54FFFFA1, 0xA8C17BFD, 0xD65F03C0),
            "leaf": (0x90000001 | ((pages & 3) << 29) | ((pages >> 2) << 5),
                     0x91002022 if clobber else 0x91002021, 0xD65F03C0),
        }
        self.syms = {"entry": [(self.entry, 32, 2)], "leaf": [(self.entry+offset, 12, 2)]}
        self.loads = (dict(flags=5, vaddr=self.entry, filesz=offset+12),)
        self.secs = {".text": dict(addr=self.entry, size=offset+12)}

    def sym(self, name, *, func):
        assert func
        return self.syms[name][0]

    def words(self, name):
        return self.syms[name][0][0], self.code[name]

    def read(self, _addr, count):
        return bytes(count)


def target(word, addr):
    if word >> 26 == 0b100101:
        return addr + 4 * signed(word & 0x3ffffff, 26)


def example(offset, pages=1, clobber=False):
    frames = {e.symbol: e.frame for e in ENTRIES}
    return linked(PROFILE, Image(offset, pages, clobber), target,
                  lambda fn, *_: (frames[fn["name"]], ()))
