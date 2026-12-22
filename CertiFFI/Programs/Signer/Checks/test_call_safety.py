# SPDX-License-Identifier: Apache-2.0
"""Exercise the trial inventory against the pinned signer image."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from call_safety import GEN, emit_context, stage, TEN, calls, inventory, load, predecessors, require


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
    with TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        name = GEN + "Context.lean"
        files = {name: emit_context(specs)}
        a = stage(root / "a", files)
        require(a == stage(root / "b", files) and (root / "a" / name).read_text() == files[name],
                "staged source drift")
        try:
            stage(root / "a", files)
        except FileExistsError:
            pass
        else:
            raise AssertionError("overwrote existing stage")
        rejects(lambda: stage(root / "c", {**files, GEN + "../Z.lean": ""}), "invalid generated")
        rejects(lambda: stage(root / "c", {**files, GEN + "context.lean": ""}), "duplicate generated")
        require(not (root / "c").exists(), "partial stage")
    from call_start import plans, projections
    schedule = plans(functions, specs, data)
    for k, _ in data["selected"]:
        p = schedule[specs[k].symbol]
        roots = projections(p.spec, p.depth)
        require(roots[0]["size"] >= p.spec.frame and roots[0]["reg"] == "h.sp", "bad SP root")
        for b in p.spec.buffers:
            r = roots[b.reg + 1 if b.reg is not None else 32]
            require(bool(r["write"]) == b.writable and r["size"] == b.size, "bad window")
    edges = data["edges"]
    require((len(data["entry"]), len(edges), sum(c in data["entry"] for c, _ in edges))
            == (37, 305, 303), "entry closure drift")
    require((len(data["selected"]), len(data["prefix"]), len(data["children"]),
             len(data["required"])) == (10, 40, 11, 47), "trial closure drift")
    # A later BL in a loop precedes the next visit. A skipped earlier BL does not.
    rows = [0x14000002, 0x94000000, 0x94000000, 0x94000000, 0x54ffffc1, 0xd65f03c0]
    require(predecessors("loop", rows, (2,)) == {0, 2, 3, 4}, "loop predecessor mismatch")
    rejects(lambda: predecessors("loop", rows, (1,)), "unreachable selector")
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
