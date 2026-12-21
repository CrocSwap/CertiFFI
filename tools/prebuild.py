#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Install generated sources and independently replay them before Lake resolves imports."""
import argparse
import os
from pathlib import Path
import subprocess
import sys


def main():
    cli = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    default_inputs = os.getenv("CF_REGEN_INPUTS")
    if not default_inputs:
        cand = Path(os.getenv("CF_INPUTS_DIR", str(Path.home() / ".cache" / "certiffi-inputs"))).expanduser() / "inputs.local"
        if cand.is_file():
            default_inputs = str(cand.resolve())
    cli.add_argument("--inputs", type=Path, default=default_inputs)
    opt = cli.parse_args()
    if opt.inputs is None or not opt.inputs.is_absolute():
        cli.error("supply an absolute --inputs path or export CF_REGEN_INPUTS")
    script = Path(__file__).resolve().with_name("regen.py")
    for mode in ("--install", "--check"):
        result = subprocess.run([sys.executable, "-I", "-B", script, "--inputs", opt.inputs, mode],
                                cwd=script.parents[1])
        if result.returncode:
            return result.returncode
    osw = script.parents[1] / ".lake" / "packages" / "OSWitness"
    osw_gen = osw / "tools" / "generate.py"
    if osw_gen.is_file() and not (osw / ".lake" / "osw" / "profile.json").is_file():
        result = subprocess.run([sys.executable, "-I", str(osw_gen)], cwd=osw)
        if result.returncode:
            return result.returncode
    return 0


if __name__ == "__main__":
    sys.exit(main())
