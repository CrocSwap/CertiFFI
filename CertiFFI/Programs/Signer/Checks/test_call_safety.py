# SPDX-License-Identifier: Apache-2.0
"""Exercise the trial inventory against the pinned signer image."""
import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from call_safety import TEN, calls, inventory, load, require


def rejects(fn, reason):
    try:
        fn()
    except ValueError as exc:
        require(reason in str(exc), f"unexpected rejection: {exc}")
        return
    raise AssertionError(f"expected {reason}")


def check(elf):
    functions, specs = load(elf)
    data = inventory(functions, specs)
    edges = data["edges"]
    require((len(data["entry"]), len(edges), sum(c in data["entry"] for c, _ in edges))
            == (37, 305, 303), "entry closure drift")
    require((len(data["selected"]), len(data["prefix"]), len(data["children"]),
             len(data["required"])) == (10, 40, 11, 47), "trial closure drift")
    ids = {s.symbol: i for i, s in enumerate(specs)}
    verify = ids["ct_ecdsa_verify_key"]
    require([i for c, i in sorted(data["prefix"]) if c == verify] == [10, 14, 19],
            "missing intervening verify import/test")
    require((ids["ct_ge_cmov"], 11) in data["required"] - data["prefix"],
            "missing transitive child call")
    rejects(lambda: inventory(functions, specs, dict(TEN, ct_fe_inv=(0,))), "not a BL")
    rejects(lambda: inventory(functions, specs, dict(TEN, ct_fe_inv=(7, 7))), "invalid selector")
    rejects(lambda: inventory(functions, specs, dict(TEN, ct_fe_neg=(7,))), "missing trial caller")
    rejects(lambda: calls([functions[0], functions[0]]), "duplicate entry")
    # A branch into the second instruction is not an entry. A last-word BL lacks a resume.
    rejects(lambda: calls([dict(va=0, words=[0x94000001, 0])]), "unregistered BL")
    rejects(lambda: calls([dict(va=0, words=[0x94000000])]), "missing resume")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--elf", type=Path, required=True)
    check(cli.parse_args().elf)
    print("ECDSA trial inventory passed")
