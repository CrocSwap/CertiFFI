#!/usr/bin/env python3
"""Regenerate the retired cross-target startup census in a private scratch tree."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import tempfile

RECIPE = json.loads(Path(__file__).with_name("recipe.json").read_bytes())
ELF = RECIPE["sha256"]
CENSUS = RECIPE["census_sha256"]
REL = Path("CertiFFI/Programs/Signer/Function/Census/StartupCalls.lean")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def pinned(path, expected):
    if path.is_symlink() or not path.is_file():
        raise ValueError("expected a regular file")
    data = path.read_bytes()
    if digest(data) != expected:
        raise ValueError("input digest mismatch")
    return data


def rows(text):
    """Project all observed startup rows. Preserve the historical cross-target union."""
    calls = {}
    clones = set()
    for line in text.splitlines()[1:]:
        fields = line.split("\t")
        if len(fields) < 7:
            raise ValueError("short census row")
        name, number, targets, phase, evidence, _, args = fields[:7]
        if phase != "startup" or "strace" not in evidence:
            continue
        if not re.fullmatch("[a-z_][a-z_0-9]*", name) or not number.isdecimal():
            raise ValueError("invalid syscall")
        if calls.setdefault(name, int(number)) != int(number):
            raise ValueError("conflicting syscall numbers")
        if name == "clone3" and "1" in targets.split(","):
            flags, = re.findall(r"flags=(0x[0-9a-f]+)", args)
            clones.add(int(flags, 16))
    if not calls or len(set(calls.values())) != len(calls):
        raise ValueError("missing or ambiguous syscall names")
    flags, = clones
    return sorted(calls.items()), flags


def render(text):
    calls, flags = rows(text)
    pairs = ",\n   ".join(f'("{name}", {nr})' for name, nr in calls)
    return f"""-- Generated historical evidence. Outside the release import closure.
module
public import OSWitness.Linux.LifeWitness
public section
namespace CertiFFI.Programs.Signer.Function.Census
open OSWitness.Linux
def startupCalls : List (String × Nat) :=
  [{pairs}]

def signerCloneFlags := BitVec.ofNat 64 {flags}

theorem clone3Row_signer_admits (u : OSWitness.Contract.UserSide) (k : LinuxK)
    (tid : Nat) (a : OSWitness.Machine.VA) (pf ct pt st ss tl : Nat) (v : BitVec 64)
    (h0 : readLE (space.content k u) a 8 = some {flags})
    (h8 : readLE (space.content k u) (a + 8#64) 8 = some pf)
    (h16 : readLE (space.content k u) (a + 16#64) 8 = some ct)
    (h24 : readLE (space.content k u) (a + 24#64) 8 = some pt)
    (h40 : readLE (space.content k u) (a + 40#64) 8 = some st)
    (h48 : readLE (space.content k u) (a + 48#64) 8 = some ss)
    (h56 : readLE (space.content k u) (a + 56#64) 8 = some tl)
    (hv : 0 < v.toNat) (ht : v.toNat ∉ k.threads) :
    ∃ e u', clone3Row ⟨args4 a 88#64 0#64 0#64, u, k, tid⟩ (.done e u') ∧
      e.ret = .ok v ∧ e.k'.threads = v.toNat :: k.threads :=
  B5Witness.clone3Row_thread_admits u k tid a {flags} (by decide)
    pf ct pt st ss tl v h0 h8 h16 h24 h40 h48 h56 hv ht

end CertiFFI.Programs.Signer.Function.Census
end
""".encode()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("elf", "census", "out"):
        p.add_argument("--" + name, type=Path, required=True)
    args = p.parse_args()
    if RECIPE["outputs"] != [str(REL)]:
        p.error("unexpected output map")
    if Path(__file__).resolve().parents[5] in args.out.resolve().parents:
        p.error("generated census must stay outside the checkout")
    pinned(args.elf, ELF)
    payload = render(pinned(args.census, CENSUS).decode())
    if args.out.is_symlink() or args.out.exists() or args.out.parent.resolve() != args.out.parent.absolute():
        p.error("choose a new output directory below a real directory")
    with tempfile.TemporaryDirectory(dir=args.out.parent) as td:
        root = Path(td) / "generation"
        target = root / REL
        target.parent.mkdir(parents=True)
        target.write_bytes(payload)
        target.chmod(0o644)
        receipt = dict(elf=ELF, census=CENSUS, generator=digest(Path(__file__).read_bytes()),
                       module=str(REL), sha256=digest(payload), mode="100644")
        (root / "receipt.json").write_text(json.dumps(receipt, sort_keys=True) + "\n")
        root.rename(args.out)


if __name__ == "__main__":
    main()
