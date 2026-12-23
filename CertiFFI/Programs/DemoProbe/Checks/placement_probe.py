# SPDX-License-Identifier: Apache-2.0
"""Emit standalone placement probes for serial Lean checks outside the library."""
import argparse
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parents[3] / "tools"))
from build_linked import ENTRY, build, elf
from walk_gen.safety.linked import emit_image, load_image


def probes(out):
    out.mkdir(parents=True, exist_ok=True)
    original, moved = out / "original.elf", out / "shifted.elf"
    build(original)
    moved.write_bytes(elf(ENTRY + 16))
    names = ("bump", "bump2", "total", "total2")
    before, after = (load_image(path, names) for path in (original, moved))
    prefix = "CertiFFI.Programs.DemoProbe.Function"
    body = emit_image(after, prefix, "Demo")
    module = f"""module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Return

@[expose] public noncomputable section
{body}
namespace {prefix}
open Demo.bump
"""
    # The stale address comes from the original image. The wrong word is
    # another valid ADD-immediate, so decoding alone would not reject it.
    for target, address, word in (
        ("Shifted", after["bump"].pc, after["bump"].words[0]),
        ("StalePC", before["bump"].pc, after["bump"].words[0]),
        ("WrongWord", after["bump"].pc, after["bump2"].words[0]),
    ):
        checks = f"""
example : site image 0 = {address:#x}#64 := by decide +kernel
example : listing.words 0 = {word:#x}#32 := by decide +kernel

end {prefix}
end
"""
        (out / f"{target}.lean").write_text(module + checks)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    probes(parser.parse_args().out)
