# SPDX-License-Identifier: Apache-2.0
"""Generate the linked demo and the placement probes."""
import argparse
from dataclasses import replace
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[3] / "tools")]
from build_linked import build
from fixture import PROFILE, ENTRIES, FAMILIES, example
from walk_gen.cli import generate_from_listings
from walk_gen.encodings import require
from walk_gen.linked_reuse import order, joined_symbols
from walk_gen.record_region import linked_regions
from walk_gen.safety import certification

PREFIX = "CertiFFI.Programs.DemoProbe.Function"


def render_demo(root):
    author = HERE.parent / "Function" / "Demo.lean"
    with TemporaryDirectory() as tmp:
        elf = Path(tmp) / "demo.elf"
        build(elf)
        modules = certification.generate(elf, author.read_text(encoding="utf-8"),
                                         PREFIX, author_module=PREFIX + ".Demo", author_namespace=PREFIX)
    dest = root.joinpath(*PREFIX.split("."), "Gen")
    dest.mkdir(parents=True, exist_ok=True)
    for name, source in modules.items():
        with (dest / (name + ".lean")).open("x", encoding="utf-8") as output:
            output.write(source)


def render(root):
    render_demo(root)
    for label, offset, pages, clobber in (("Near", 32, 1, False),
                                           ("Far", 0x1040, 2, False),
                                           ("Clobber", 32, 1, True)):
        config = replace(PROFILE, kernel_module=label)
        kernel = example(offset, pages, clobber)
        symbols = joined_symbols(order(kernel, ENTRIES), FAMILIES)
        dest = root.joinpath(*config.gen.split("."))
        with config.rendering(), TemporaryDirectory() as tmp:
            stage = Path(tmp)
            items, skipped = generate_from_listings(
                kernel.source, stage, config.gen, config.gen, only_symbols=symbols,
                emit_facts=False, emit_blocks=True, record_symbols=symbols,
                segments_only=True, table_segments=True)
            require(not skipped and len(items) == len(symbols), "missing listing")
            linked_regions(kernel, kernel, stage)
            dest.mkdir(parents=True, exist_ok=True)
            for name in ("Entry", "Leaf", "EntryRecordedRegion"):
                with (dest / (name + ".lean")).open("xb") as output:
                    output.write((stage / (name + ".lean")).read_bytes())


if __name__ == "__main__":
    cli = argparse.ArgumentParser(allow_abbrev=False)
    cli.add_argument("--out", type=Path, required=True)
    # The owner registry supplies these for every generator.
    for flag in ("elf-v1", "elf", "launch", "rseq", "waypoint"):
        cli.add_argument("--" + flag)
    render(cli.parse_args().out)
