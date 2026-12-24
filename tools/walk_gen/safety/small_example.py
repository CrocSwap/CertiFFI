# SPDX-License-Identifier: Apache-2.0
"""A small example with its result for interrupted executions, at a chosen address and namespace."""
from pathlib import Path
from struct import pack
from tempfile import TemporaryDirectory

from ..encodings import require
from . import certification, interrupted, linked

WORDS = (0xaa0103e0, 0xd65f03c0)  # mov x0, x1; ret
AUTHOR = """\
import PREFIX.Gen.Image
open CertiFFI
namespace PREFIX
open scoped CertiFFI.Card.Entry.CallSafety.Certify
abbrev U := BitVec 64
layout Demo from image using AAPCS64

def plain (x : U) : U := x
certify Demo.plain (x : U @ x1) returns x0 frame 0 keeps abi
  models plain by rfl

end PREFIX
"""


def elf(entry):
    """An executable with the one function `plain`."""
    offset = 0x1000 + entry % 4096
    text = pack("<2I", *WORDS)
    symbols = bytes(24) + pack("<IBBHQQ", 1, 0x12, 0, 1, entry, len(text))
    strings = b"\0plain\0"
    names = b"\0.text\0.symtab\0.strtab\0.shstrtab\0"
    sym = offset + len(text)
    st = sym + len(symbols)
    shst = st + len(strings)
    sh = (shst + len(names) + 7) & ~7
    header = pack("<16sHHIQQQIHHHHHH", b"\x7fELF\x02\x01\x01", 2, 183, 1, entry, 64, sh, 0, 64, 56, 1, 64, 5, 4)
    segment = pack("<IIQQQQQQ", 1, 5, offset, entry, entry, len(text), len(text), 4096)
    sections = ((b".text", 1, 6, entry, offset, len(text), 0, 0, 4, 0),
                (b".symtab", 2, 0, 0, sym, len(symbols), 3, 1, 8, 24),
                (b".strtab", 3, 0, 0, st, len(strings), 0, 0, 1, 0),
                (b".shstrtab", 3, 0, 0, shst, len(names), 0, 0, 1, 0))
    data = (header + segment).ljust(offset, b"\0") + text + symbols + strings + names
    return data.ljust(sh, b"\0") + bytes(64) + b"".join(
        pack("<IIQQQQIIQQ", names.index(name), *rest) for name, *rest in sections)


def modules(entry, prefix):
    """Lean text of every module below `prefix`, with `plain` at the address `entry`."""
    author = AUTHOR.replace("PREFIX", prefix)
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "plain.elf"
        path.write_bytes(elf(entry))
        generated = certification.generate(path, author, prefix, author_module=prefix + ".Demo",
                                           author_namespace=prefix)
        lifted, gaps = interrupted.emit(generated["Image"], linked.load_image(path, ["plain"]), prefix, "Demo",
                                        prefix + ".Demo", author_namespace=prefix)
    require(not gaps and len(lifted) == 2, "no result for interrupted executions")
    return {"Demo": author} | {"Gen/" + name: text for name, text in (generated | lifted).items()}
