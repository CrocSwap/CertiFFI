#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Run with generate.py's five input flags. No outputs survive this test."""
import argparse
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from generate import require
import check_image_repr
import factsloc
import fixtures
import gen_witness_state as witness
from unittest.mock import patch
import launch
import waypoint


def run(args, out, success):
    cmd = [sys.executable, "-I", str(HERE / "generate.py"), "--out", str(out)]
    for key, path in args.items():
        cmd.extend(("--" + key, str(path)))
    proc = subprocess.run(cmd, capture_output=True, timeout=90)
    if success:
        require(proc.returncode == 0, proc.stderr.decode()[-500:])
    else:
        require(proc.returncode != 0, "accepted invalid generation")
        require(not out.exists(), "partial output published")


def snapshot(d):
    return {str(p.relative_to(d)): hashlib.sha256(p.read_bytes()).digest()
            for p in d.rglob("*") if p.is_file()}


def check_waypoint(inputs, img, signer):
    data = inputs["waypoint"].read_bytes()
    base = int(launch.fields(img, inputs["launch"].read_bytes(), inputs["rseq"].read_bytes())["base"], 16)
    check_kit(img, base)
    wp = waypoint.parse(img, data, base)
    entry, = signer.rglob("Waypoint/CardEntry.lean")
    require(waypoint.render(wp) in entry.read_text(), "waypoint output mismatch")
    # Exercise the parser independently of the digest pin.
    rows = [line.split() for line in data.decode("ascii").splitlines()
            if line.strip() and not line.lstrip().startswith("#")]
    for i, j in [(0, 1), (1, 1), (1, 5), (1, 9), (2, 1), (3, -1), (4, 2), (6, 1)]:
        mutated = [r.copy() for r in rows]
        mutated[i][j] = format(int(rows[i][j], 16) ^ (4096 if i == 6 else 1), "x")
        try:
            waypoint.parse(img, "\n".join(" ".join(r) for r in mutated).encode("ascii"), base)
        except ValueError:
            continue
        raise ValueError("accepted malformed waypoint")


def check_kit(img, base):
    addr, words = img.words("signer_arena_seal_mark")
    kit = fixtures.kit_fields(img, base)
    require(kit["kitEntry"] == addr and kit["kitDisplacement"] + 8 == 4 * len(words),
            "current placement mismatch")
    require((kit["kitLo"] << 29 | kit["kitHi"] << 5 | kit["kitRd"]) ==
            words[0] & ~0x9f000000, "ADRP field round trip")

    def refuse(at):
        try:
            fixtures.kit_fields(img, at)
        except ValueError:
            return
        raise ValueError("accepted invalid kit fixture")

    for bad in (0, base + 1, 1 << 55):
        refuse(bad)
    for bad in ((addr + 1, words), (addr, []), (addr, words[:-1]), (addr, [0, *words[1:]])):
        with patch.object(img, "words", return_value=bad):
            refuse(base)
    with patch.object(img, "loads", [dict(seg, flags=0) for seg in img.loads]):
        refuse(base)


def check_witness_pins(owner, stage, historical, live):
    pins = Path("Inputs/witness-r2.tsv")
    parts = [witness.EXPORT / f"LtbSealWitnessR2{k}.lean" for k in ("Sys", "Start", "Chip")]
    sources = [witness.EXPORT / f"LtbSealWitnessR{tag}{k}.lean"
               for tag in ("", "2") for k in ("State", "Check")]
    for rel in [pins, *parts, *sources, Path("Inputs/witness-states.tsv"),
                Path("Function/Card/LessThanBit/WitnessRState.lean")]:
        (owner / rel).parent.mkdir(parents=True, exist_ok=True)
        (owner / rel).write_bytes((witness.OWNER / rel).read_bytes())
    with patch.object(witness, "OWNER", owner):
        witness.check(stage, historical, live)
        for rel in [pins, *parts]:
            path = owner / rel
            original = path.read_bytes()
            path.write_bytes(original + b"changed\n")
            try:
                witness.check(stage, historical, live)
            except ValueError as error:
                require("changed live witness components" in str(error), str(error))
            else:
                raise ValueError(f"accepted altered {rel}")
            finally:
                path.write_bytes(original)
        witness.check(stage, historical, live)


def test(inputs, root):
    a, b = root / "a", root / "b"
    a.mkdir()
    run(inputs, a, True)
    run(inputs, b, True)
    baseline = snapshot(a)
    require(baseline and baseline == snapshot(b), "not reproducible")
    bad = root / "bad"
    fail = root / "refused"
    run({**inputs, "elf": inputs["elf-v1"], "elf-v1": inputs["elf"]}, fail, False)
    run({**inputs, "elf-v1": inputs["elf"]}, fail, False)
    for key, path in inputs.items():
        blob = path.read_bytes()
        bad.write_bytes(blob[:-1] + bytes([blob[-1] ^ 1]))
        run({**inputs, key: bad}, fail, False)
        run({**inputs, key: root / "missing"}, fail, False)
    link = root / "link"
    link.symlink_to(inputs["elf"].resolve())
    run({**inputs, "elf": link}, fail, False)
    # A failed invocation must leave the last complete tree untouched.
    try:
        run(inputs, a, True)
    except ValueError:
        require(snapshot(a) == baseline, "stale output mutated")
    else:
        raise ValueError("accepted a nonempty destination")
    signer = a / "CertiFFI/Programs/Signer"
    defs = signer / "Function/Runtime/Defs"
    image, facts = defs / "SignerImage.lean", defs / "SignerFacts.lean"
    raw = inputs["elf"].read_bytes()
    check_waypoint(inputs, factsloc.Img(raw), signer)
    check_witness_pins(root / "owner", a, inputs["elf-v1"].read_bytes(), raw)

    def audit():
        check_image_repr.check(raw, image, facts)
    audit()
    for path, needle, change in (
            (image, "def seg0 :", "def bad :"),
            (image, "def s0c0 :", "def s0c1 :"),
            (image, "def entryOff : Nat := ", "def entryOff : Nat := 1 + "),
            (facts, "Facts.load0Flags", "Facts.load1Flags"),
            (facts, "Facts.load0Vaddr", "Facts.load1Vaddr"),
            (facts, "Facts.load0Filesz", "Facts.load1Filesz"),
            (facts, "Facts.load0Memsz", "Facts.load1Memsz"),
            (facts, "Facts.entryOff", "Facts.load0Vaddr"),
            (facts, "s0c0,", "s0c1,"),
            (facts, "s0c0,", ""),
            (facts, "s0c0,", "s0c0, s0c0,"),
            (signer / "Interface/Facts.lean", "def span :", "def bad :"),
            (signer / "Interface/Facts.lean", "def loadCount :", "def bad :"),
            (a / "CertiFFI/Programs/Signer/Inputs/facts/signer.tsv", "entryOff\t", "missing\t")):
        before = path.read_text()
        require(needle in before, "missing mutation anchor")
        path.write_text(before.replace(needle, change, 1))
        try:
            audit()
        except (ValueError, KeyError):
            pass
        else:
            raise ValueError("accepted corrupt representation " + needle)
        finally:
            path.write_text(before)
    audit()
    require(snapshot(a) == baseline, "failed restoration")
    print(f"PASS {len(baseline)} outputs twice, 14 input/destination, 8 waypoint, 8 kit, 4 witness and 14 representation controls")


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    for key in ("elf", "elf-v1", "launch", "rseq", "waypoint"):
        cli.add_argument("--" + key, dest=key, required=True, type=Path)
    with tempfile.TemporaryDirectory() as d:
        test(vars(cli.parse_args()), Path(d))
