#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Prepare OSWitness on a computer that is not the pinned GB10.

OSWitness' generator reads two facts from the running machine: the ID registers and the kernel text that the kernel maps
into every program (vDSO). It accepts only the values of the pinned GB10 and kernel, by their SHA-256. Here the same
generator, unchanged, gets the recorded values instead: the registers from PROFILE below, the kernel text derived from
Ubuntu's public package, which fetch-inputs.py downloads. The hashes in OSWitness decide, not the functions here. prebuild.py uses this
only on a computer that is certainly not a GB10, or with --recorded-machine-facts. Everywhere else, where OSWitness is
prepared from nothing, it runs the generator as it is, which reads the machine and stops at a difference. Where the
finished files are there already, as in a land with a sealed store, prebuild.py does not read the machine.

  machine_facts.py OSWITNESS_DIR KERNEL_TEXT_FILE"""
import hashlib
import json
from pathlib import Path
import platform
import struct
import sys

KERNEL_TEXT_SHA = "37cc48f20a583ec0afdb5ab0be912e061c08bb116d45dbcf123fe275256845ce"
KERNEL_TEXT = "linux-nvidia-7.0.0-1019/vdso.bin"  # below the folder of fetch-inputs.py
PROFILE = json.loads("""{"ids":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,281479272792081,257,0,0,18695993753633,0,0,0,6,0,0,0,0,0,0,0,9307439214174496,4802739806736386,20738,0,0,0,0,0,2305844186017955840,17592186044416,4294967296,0,0,0,0,0],"midrs":[1091557489,1091557489,1091557489,1091557489,1091557489,1091557457,1091557457,1091557457,1091557457,1091557457,1091557489,1091557489,1091557489,1091557489,1091557489,1091557457,1091557457,1091557457,1091557457,1091557457],"view":[2487533572,4,1000000000]}""")
NAMES = b'\x00.shstrtab\x00.gnu.hash\x00.dynsym\x00.dynstr\x00.gnu.version\x00.gnu.version_d\x00.note\x00.text\x00.altinstructions\x00.dynamic\x00.rodata\x00.comment\x00'  # section names, in the order of `objcopy -S`
NOP = bytes.fromhex("1f2003d5")


def other_computer(cpus=Path("/sys/devices/system/cpu"), machine=platform.machine()):
    """Is this certainly not a GB10? Any doubt (a register file that is missing or unreadable, one processor of the pinned
    kinds) counts as no: then, where OSWitness is prepared from nothing, its generator reads the machine and stops if something
    differs."""
    if machine != "aarch64":
        return True
    try:
        found = {int(p.read_text(), 16) for p in cpus.glob("cpu[0-9]*/regs/identification/midr_el1")}
    except (OSError, ValueError):
        return False
    return bool(found) and found.isdisjoint(PROFILE["midrs"])


def kernel_text(so):
    """The 8192 bytes that the pinned kernel maps, from vdso.so of its package: strip it as the kernel build does, then
    apply its own table of alternative instructions as the kernel does at boot. The hash decides, not this function."""
    table, count, names = *struct.unpack_from("<Q", so, 40), *struct.unpack_from("<HH", so, 60)
    rows = [list(struct.unpack_from("<IIQQQQIIQQ", so, table + 64 * i)) for i in range(count)]
    title = lambda r: so[rows[names][4] + r[0]:].split(b"\0", 1)[0]
    keep = [r for r in rows if r[1] == 0 or r[2] & 2]
    comment, last = ([r for r in rows if title(r) == n][0] for n in (b".comment", b".shstrtab"))
    alternatives, = [r for r in rows if title(r) == b".altinstructions"]
    out = bytearray(so[:max(r[4] + r[5] for r in keep)])
    text = so[comment[4]:comment[4] + comment[5]]
    kept = [(title(r), r) for r in keep + [comment, last]]
    comment[4] = len(out); out += text
    last[4], last[5] = len(out), len(NAMES); out += NAMES
    out += bytes(-len(out) % 8)
    struct.pack_into("<Q", out, 40, len(out)); struct.pack_into("<HH", out, 60, len(kept), len(kept) - 1)
    for name, r in kept:
        out += struct.pack("<IIQQQQIIQQ", NAMES.index(name + b"\0") if name else 0, *r[1:])
    for i in range(alternatives[4], alternatives[4] + alternatives[5], 12):
        old, new, cap, size, new_size = struct.unpack_from("<iiHBB", out, i)
        put, take = i + old, i + 4 + new
        out[put:put + size] = NOP * (size // 4) if cap >> 15 or not new_size else out[take:take + new_size]
    return checked(bytes(out) + bytes(8192 - len(out)))


def checked(data):
    if hashlib.sha256(data).hexdigest() != KERNEL_TEXT_SHA:
        raise SystemExit("machine_facts: this is not the kernel text of the pinned kernel")
    return data


def main(osw, text_file):
    if not Path(text_file).is_file():
        raise SystemExit(f"machine_facts: {text_file} is missing (run: python3 tools/fetch-inputs.py --kernel-text)")
    text = checked(Path(text_file).read_bytes())
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(Path(osw).resolve() / "tools"))
    import generate, host_profile, kernel_text as osw_text
    host_profile.capture = lambda: PROFILE
    osw_text.capture = lambda: text
    print("OSWitness: recorded facts of the pinned GB10 used, checked by their hashes; this machine was not read. "
          "So this build says nothing about this computer.", flush=True)
    generate.generate(generate.DEFAULT, False)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit(__doc__)
    main(*sys.argv[1:])
