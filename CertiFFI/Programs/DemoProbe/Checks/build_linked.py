# SPDX-License-Identifier: Apache-2.0
"""Build the four-entry ELF fixture with the Python standard library."""
import argparse
from hashlib import sha256
from pathlib import Path
from struct import pack


ENTRY = 0x48
RET = 0xd65f03c0
SHA256 = "5fb84279ca40086a807037bf46fdb53c5c1b35efcf8c2f4ebe5c71da915617e3"


def scalar(imm):
    return (0x91000000 | imm << 10, RET)  # add x0, x0, #imm


def fold(cursor, item):
    return (
        0xaa0003e0 | cursor,                   # mov cursor, x0
        0xd2800000,                            # mov x0, #0
        0xb40000a1,                            # cbz x1, return
        0xf8408400 | cursor << 5 | item,       # ldr item, [cursor], #8
        0x8b000000 | item << 16,               # add x0, x0, item
        0xf1000421,                            # subs x1, x1, #1
        0x54ffffa1,                            # b.ne load
        RET,
    )


def elf(entry=ENTRY):
    # Test relinks vary the virtual address and the congruent file offset together.
    text_offset = 0x1000 + entry % 4096
    text = bytearray()
    strings = bytearray(b"\0")
    symbols = bytearray(24)  # STN_UNDEF
    for name, words in (("bump", scalar(1)), ("bump2", scalar(9)),
                        ("total", fold(3, 2)), ("total2", fold(5, 4))):
        symbols.extend(pack("<IBBHQQ", len(strings), 0x12, 0, 1,
                            entry + len(text), 4 * len(words)))
        strings.extend(name.encode("ascii") + b"\0")
        text.extend(pack(f"<{len(words)}I", *words))

    names = b"\0.text\0.symtab\0.strtab\0.shstrtab\0"
    sym = text_offset + len(text)
    st = sym + len(symbols)
    shst = st + len(strings)
    sh = (shst + len(names) + 7) & ~7
    header = pack("<16sHHIQQQIHHHHHH", b"\x7fELF\x02\x01\x01", 2, 183, 1,
                  entry, 64, sh, 0, 64, 56, 1, 64, 5, 4)
    segment = pack("<IIQQQQQQ", 1, 5, text_offset, entry, entry, len(text), len(text), 4096)
    data = (header + segment).ljust(text_offset, b"\0") + text + symbols + strings + names

    def section(name, kind, flags, addr, off, size, link, info, align, stride):
        return pack("<IIQQQQIIQQ", names.index(name), kind, flags, addr,
                    off, size, link, info, align, stride)

    return b"".join((
        data.ljust(sh, b"\0"), bytes(64),
        section(b".text", 1, 6, entry, text_offset, len(text), 0, 0, 4, 0),
        section(b".symtab", 2, 0, 0, sym, len(symbols), 3, 1, 8, 24),
        section(b".strtab", 3, 0, 0, st, len(strings), 0, 0, 1, 0),
        section(b".shstrtab", 3, 0, 0, shst, len(names), 0, 0, 1, 0),
    ))


def build(out: Path):
    data = elf()
    if sha256(data).hexdigest() != SHA256:
        raise ValueError("linked fixture digest mismatch")
    out.write_bytes(data)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path)
    build(parser.parse_args().out)
