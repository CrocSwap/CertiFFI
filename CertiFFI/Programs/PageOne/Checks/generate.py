# SPDX-License-Identifier: Apache-2.0
"""Generate the first page's example, with its result for interrupted executions."""
import argparse
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3] / "tools"))
from walk_gen.encodings import require
from walk_gen.safety.small_example import modules

PREFIX = "CertiFFI.Programs.PageOne.Function"
ENTRY = 0x48


def render(root):
    dest = root.joinpath(*PREFIX.split("."))
    (dest / "Gen").mkdir(parents=True)
    sources = modules(ENTRY, PREFIX)
    author = HERE.parent / "Function" / "Demo.lean"
    require(author.read_text(encoding="utf-8") == sources.pop("Demo"), "the tracked Demo.lean is not the example's")
    for name, source in sources.items():
        with (dest / (name + ".lean")).open("x", encoding="utf-8") as output:
            output.write(source)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(allow_abbrev=False)
    cli.add_argument("--out", type=Path, required=True)
    # The owner registry supplies these for every generator.
    for flag in ("elf-v1", "elf", "launch", "rseq", "waypoint"):
        cli.add_argument("--" + flag)
    render(cli.parse_args().out)
