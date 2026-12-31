#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Install generated sources and independently replay them before Lake resolves imports."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import machine_facts


def main():
    cli = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    default_inputs = os.getenv("CF_REGEN_INPUTS")
    if not default_inputs:
        cand = Path(os.getenv("CF_INPUTS_DIR", str(Path.home() / ".cache" / "certiffi-inputs"))).expanduser() / "inputs.local"
        if cand.is_file():
            default_inputs = str(cand.resolve())
    cli.add_argument("--inputs", type=Path, default=default_inputs)
    cli.add_argument("--recorded-machine-facts", action="store_true",
                     help="take the facts of the pinned GB10 from the records, without reading this machine (for a GB10 that "
                          "is not the pinned one. On the pinned GB10 leave it out: there the build must read the machine "
                          "and stop if it has changed)")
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
    if not (osw / ".lake" / "osw" / "profile.json").is_file():
        if not os.path.lexists(osw):
            print("prebuild: the OSWitness package is missing. Run lake env true, then run python3 tools/prebuild.py again.",
                  file=sys.stderr)
            return 3
        if not osw_gen.is_file():
            print("prebuild: the OSWitness package is damaged or incomplete. It has neither tools/generate.py nor "
                  ".lake/osw/profile.json. To get it again, delete the folder .lake/packages/OSWitness and begin with "
                  "lake env true.", file=sys.stderr)
            return 1
        live = not (opt.recorded_machine_facts or machine_facts.other_computer())
        command = [str(osw_gen)] if live else [
            "-B", str(script.with_name("machine_facts.py")), str(osw), str(opt.inputs.parent / machine_facts.KERNEL_TEXT)]
        result = subprocess.run([sys.executable, "-I", *command], cwd=osw)
        if result.returncode:
            if live:
                print("prebuild: the facts of this machine could not be read, or they are not those of the pinned GB10.\n"
                      "If this is the pinned GB10, the machine or its kernel has changed: stop there.\n"
                      "On another computer with the same kind of processor, or with another kernel, build with the recorded facts:\n"
                      "  python3 tools/fetch-inputs.py --kernel-text && python3 tools/prebuild.py --recorded-machine-facts",
                      file=sys.stderr)
            return result.returncode
    return 0


if __name__ == "__main__":
    sys.exit(main())
