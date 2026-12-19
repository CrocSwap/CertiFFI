# SPDX-License-Identifier: Apache-2.0
"""C17. Check the migrated inventory and optionally replay every joint witness in Lean."""
import argparse
import hashlib
import re
import subprocess
import sys
import tempfile
from collections import Counter, defaultdict
from pathlib import Path

CHECKS = Path(__file__).resolve().parent
ROOT = CHECKS.parents[4]
HERE = CHECKS.parents[1] / "Inputs" / "witness"
sys.path[:0] = [str(CHECKS), str(ROOT / "tools")]
import lint


def require(ok, why):
    if not ok:
        raise ValueError(why)


def lines(name):
    return [s for s in (HERE / name).read_text().splitlines() if s and not s.startswith("#")]


def rows(name, sizes):
    for i, line in enumerate(lines(name), 1):
        row = line.split("\t")
        require(len(row) in sizes and all(x.strip() for x in row), f"{name}:{i} malformed")
        yield row


def unique(entries, label):
    result = {}
    for key, val in entries:
        require(key not in result, f"duplicate {label} {key}")
        result[key] = val
    require(result, f"empty {label}")
    return result


def inventory():
    claims = unique(rows("claims.tsv", {2}), "claim")
    expected = unique((((group, c, w), (owner, purpose))
                       for group, c, w, owner, purpose in rows("pairs.tsv", {5})), "pair")
    actual = {}
    primary = set()
    extra = defaultdict(list)
    for group in ("witnesses", "coverage"):
        for row in rows(group + ".tsv", {4, 5} if group == "witnesses" else {5}):
            c, w, kind, note, *pur = row
            require(kind == "joint" and c in claims, f"unregistered or nonjoint {c}")
            if group == "witnesses":
                require(c not in primary, f"duplicate primary {c}")
                primary.add(c)
            else:
                extra[c].append("\t".join(row))
            key = (group, c, w)
            require(key in expected and key not in actual, f"unexpected or duplicate pair {key}")
            require(not pur or pur[0] in lint.KINDS, f"bad purpose {c}")
            actual[key] = pur[0] if pur else "legacy"
    require(primary == set(claims), "primary registry does not cover exact claim inventory")
    require(extra and actual == {k: p for k, (_, p) in expected.items()},
            "missing pair or changed purpose")
    scan = lines("scan.txt")
    require(scan and scan == sorted(set(scan)), "empty, repeated or unordered scan modules")
    require(all(m.startswith("CertiFFI.") for m in scan), "scan only downstream declarations")
    require({owner for owner, _ in expected.values()} <= set(scan), "missing witness module")
    require(set(lines("modules.txt")) == set(claims.values()) | {o for o, _ in expected.values()},
            "claim or witness module inventory mismatch")
    passes = [[v[i] for v in extra.values() if i < len(v)] for i in range(max(map(len, extra.values())))]
    owners = dict(claims)
    for (_, _, witness), (owner, _) in expected.items():
        require(owners.setdefault(witness, owner) == owner, f"conflicting owners for {witness}")
    return Counter((c, w) for _, c, w in expected), passes, scan, owners


def check_log(text, expected):
    checked = Counter()
    for line in text.splitlines():
        if line.startswith(("FAIL\t", "WARN\tUNUSED", "REGISTRY_ERR", "BASELINE_ERR")):
            raise ValueError(line)
        fields = line.split("\t")
        if len(fields) == 4 and fields[0] == "OK" and fields[3].startswith("witness="):
            claim = fields[2].split(" (via export alias ", 1)[0]
            match = re.fullmatch(r"witness=(\S+) std3", fields[3])
            require(match, f"unverified result {claim}")
            checked[claim, match[1]] += 1
    require(checked == expected, f"missing or extra Lean result: {list(expected - checked)[:1]} "
            f"{list(checked - expected)[:1]}")
    require(re.search(r"^SUMMARY\t.*\tfailed=0$", text, re.M), "missing clean Lean summary")


def replay(expected, passes, scan, owners):
    tool = ROOT / ".lake/packages/IsaWitness/tools/checks/d2049_witness.lean"
    cmd = ["lean", "--run", tool, "--registry", HERE / "witnesses.tsv",
           "--baseline", HERE / "baseline.tsv", "--check-all-rows",
           "--allowlist", "Sail.SailReal.Laws", "--cited-mods", ",".join(lines("cited-mods.txt")),
           "--cited-legacy-allow", ",".join(lines("cited-legacy.txt"))]
    with tempfile.TemporaryDirectory() as tmp:
        manifest = Path(tmp) / "owners.tsv"
        manifest.write_text("".join(f"{m}\t{key}\n" for key, m in sorted(owners.items())))
        subprocess.run(["lean", "--run", CHECKS / "Owners.lean.in", manifest, HERE / "scan.txt"], check=True, cwd=ROOT)
        for i, alternatives in enumerate(passes):
            path = Path(tmp) / f"extra-{i}.tsv"
            path.write_text("\n".join(alternatives) + "\n")
            cmd.extend(["--coverage-pass", path])
        result = subprocess.run(cmd + scan, cwd=ROOT, stdout=subprocess.PIPE, text=True)
        print(result.stdout, end="")
        result.check_returncode()
        check_log(result.stdout, expected)


def static():
    from owner_records import table
    pinned = unique(((n, d) for d, n in rows("inventory.sha256", {2})), "pin")
    require(set(pinned) == {"baseline.tsv", "cited-legacy.txt", "cited-mods.txt", "claims.tsv",
                            "lint-baseline.tsv", "lint-modules.txt", "modules.txt", "pairs.tsv",
                            "purpose.tsv", "scan.txt"}, "incomplete witness inventory pins")
    for name, digest in pinned.items():
        require(hashlib.sha256((HERE / name).read_bytes()).hexdigest() == digest,
                f"unexpected inventory change in {name}")
    result = inventory()
    for name in ("witnesses.tsv", "coverage.tsv"):
        require(lint.purpose(HERE / name, HERE / "purpose.tsv", table(ROOT, "claims"),
                             ROOT / "tools/gates.py"), "witness purpose violation")
    require(lint.lint(["--all", ROOT]), "witness lint violation")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--joint", action="store_true", help="also check compiled proofs under lake env")
    args = parser.parse_args()
    result = static()
    if args.joint:
        replay(*result)
    print(f"C17 pairs={sum(result[0].values())} passes={len(result[1])} joint={args.joint}")
