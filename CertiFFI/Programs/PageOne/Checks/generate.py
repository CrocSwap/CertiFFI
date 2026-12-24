# SPDX-License-Identifier: Apache-2.0
"""Generate the first page's example, with its result for interrupted executions."""
import argparse
from pathlib import Path
from struct import pack
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3] / "tools"))
from walk_gen.encodings import require
from walk_gen.safety import certification, interrupted, linked

PREFIX = "CertiFFI.Programs.PageOne.Function"
ENTRY = 0x48
WORDS = (0xaa0103e0, 0xd65f03c0)  # mov x0, x1; ret


def elf(entry=ENTRY):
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


def modules(entry=ENTRY, prefix=PREFIX):
    """Lean text of every module below `prefix`, with `plain` at the address `entry`."""
    author = (HERE.parent / "Function" / "Demo.lean").read_text(encoding="utf-8").replace(PREFIX, prefix)
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "plain.elf"
        path.write_bytes(elf(entry))
        generated = certification.generate(path, author, prefix, author_module=prefix + ".Demo",
                                           author_namespace=prefix)
        lifted, gaps = interrupted.emit(generated["Image"], linked.load_image(path, ["plain"]), prefix, "Demo",
                                        prefix + ".Demo", author_namespace=prefix)
    require(not gaps and len(lifted) == 2, "no result for interrupted executions")
    return {"Demo": author} | {"Gen/" + name: text for name, text in (generated | lifted).items()}


def render(root):
    dest = root.joinpath(*PREFIX.split("."))
    (dest / "Gen").mkdir(parents=True)
    for name, source in modules().items():
        if name != "Demo":  # tracked
            with (dest / (name + ".lean")).open("x", encoding="utf-8") as output:
                output.write(source)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(allow_abbrev=False)
    cli.add_argument("--out", type=Path, required=True)
    # The owner registry supplies these for every generator.
    for flag in ("elf-v1", "elf", "launch", "rseq", "waypoint"):
        cli.add_argument("--" + flag)
    render(cli.parse_args().out)
