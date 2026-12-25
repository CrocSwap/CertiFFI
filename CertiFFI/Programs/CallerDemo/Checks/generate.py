# SPDX-License-Identifier: Apache-2.0
"""Generate the example of an interrupted caller: `pick` calls `scale`, with the result for interrupted executions."""
import argparse
from pathlib import Path
import re
from struct import pack
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3] / "tools"))
from walk_gen.encodings import require
from walk_gen.safety import certification, interrupted

PREFIX = "CertiFFI.Programs.CallerDemo.Function"
PLACE = "CertiFFI/Programs/Signer/Function/Runtime/EntryCard/Interrupted/Caller/Regs.lean"
PICK = (0xa9be7bfd,  # stp x29, x30, [sp, #-32]!
        0x910003fd,  # mov x29, sp
        0xf9000bf3,  # str x19, [sp, #16]
        0xaa0103f3,  # mov x19, x1
        0xb4000060,  # cbz x0, after the addition
        0x94000007,  # bl scale
        0x8b000273,  # add x19, x19, x0
        0xaa1303e0,  # mov x0, x19
        0xf9400bf3,  # ldr x19, [sp, #16]
        0xa8c27bfd,  # ldp x29, x30, [sp], #32
        0xd65f03c0)  # ret
SCALE = (0x8b000400,  # add x0, x0, x0, lsl #1
         0x91001400,  # add x0, x0, #5
         0xd65f03c0)  # ret
FUNCTIONS = (("pick", 0, PICK), ("scale", 48, SCALE))


def entry():
    """The address of `pick`: free executable space behind the code of the signer. The machine example defines it, as
    `pcC`; the theorem `entryPC` in tools/regressions/CallerInterrupted.lean says that both are the same."""
    found = re.findall(r"^def pcC : VA := (0x[0-9a-f]+)#64$", (HERE.parents[3] / PLACE).read_text(), re.M)
    require(len(found) == 1, "the address of the example is not defined once in " + PLACE)
    return int(found[0], 16)


ENTRY = entry()


def elf():
    """An executable with the two functions; `scale` starts at a multiple of 16."""
    offset = 0x1000 + ENTRY % 4096
    text, symbols, strings = b"", bytes(24), b"\0"
    for name, start, words in FUNCTIONS:
        require(len(text) <= start, "overlapping functions")
        text = text.ljust(start, b"\0") + pack(f"<{len(words)}I", *words)
        symbols += pack("<IBBHQQ", len(strings), 0x12, 0, 1, ENTRY + start, 4 * len(words))
        strings += name.encode("ascii") + b"\0"
    names = b"\0.text\0.symtab\0.strtab\0.shstrtab\0"
    sym = offset + len(text)
    st = sym + len(symbols)
    shst = st + len(strings)
    sh = (shst + len(names) + 7) & ~7
    header = pack("<16sHHIQQQIHHHHHH", b"\x7fELF\x02\x01\x01", 2, 183, 1, ENTRY, 64, sh, 0, 64, 56, 1, 64, 5, 4)
    segment = pack("<IIQQQQQQ", 1, 5, offset, ENTRY, ENTRY, len(text), len(text), 4096)
    sections = ((b".text", 1, 6, ENTRY, offset, len(text), 0, 0, 4, 0),
                (b".symtab", 2, 0, 0, sym, len(symbols), 3, 1, 8, 24),
                (b".strtab", 3, 0, 0, st, len(strings), 0, 0, 1, 0),
                (b".shstrtab", 3, 0, 0, shst, len(names), 0, 0, 1, 0))
    data = (header + segment).ljust(offset, b"\0") + text + symbols + strings + names
    return data.ljust(sh, b"\0") + bytes(64) + b"".join(
        pack("<IIQQQQIIQQ", names.index(name), *rest) for name, *rest in sections)


def modules(author, prefix=PREFIX, author_module=PREFIX + ".Demo"):
    names = [name for name, *_ in reversed(FUNCTIONS)]
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "caller.elf"
        path.write_bytes(elf())
        generated = certification.generate(path, author, prefix, author_module=author_module, author_namespace=prefix)
        lifted, gaps = interrupted.emit(generated["Image"], certification.listings(path, author, names), prefix, "Demo",
                                        author_module, author_namespace=prefix)
    require(not gaps and set(lifted) == {"Retry", "Interrupted"}, "no result for interrupted executions")
    return generated | lifted


def render(root):
    dest = root.joinpath(*PREFIX.split("."), "Gen")
    dest.mkdir(parents=True)
    author = (HERE.parent / "Function" / "Demo.lean").read_text(encoding="utf-8")
    for name, source in modules(author).items():
        with (dest / (name + ".lean")).open("x", encoding="utf-8") as output:
            output.write(source)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(allow_abbrev=False)
    cli.add_argument("--out", type=Path, required=True)
    # The owner registry supplies these for every generator.
    for flag in ("elf-v1", "elf", "launch", "rseq", "waypoint"):
        cli.add_argument("--" + flag)
    render(cli.parse_args().out)
