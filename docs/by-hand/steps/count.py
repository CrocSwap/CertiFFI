# SPDX-License-Identifier: Apache-2.0
"""How often each kind of instruction occurs in the exported functions of shared libraries. Nothing is proved here.

    python3 -B docs/by-hand/steps/count.py FILE.so ... > docs/by-hand/steps/counts.txt

Reads the files with readelf and objdump, decodes every instruction with the tool's own decoder, and asks `listing` for
each one whether `paths` writes its step. Vector instructions are decoded by `listing`."""
import collections, pathlib, re, subprocess, sys
root = pathlib.Path(__file__).resolve().parents[3]
sys.path[:0] = [str(root), str(root / "tools")]
from walk_gen.encodings import decode
from walk_gen.safety.compose import ENCODINGS
from walk_gen.safety.step_table import TABLE
from tools.open_door.listing import rows_of
from tools.open_door.vectors import is_vector

ASIDE = {"paciasp", "autiasp", "bti"}
VECTOR = "vector "        # before the kind of a vector instruction: only `listing` decodes these


def output(*command):
    return subprocess.run(command, capture_output=True, text=True, check=True).stdout.splitlines()


def refused(word):
    """`listing` names a reason why `paths` writes no step for this instruction. Of the three in ASIDE it says that the tool
    gives no pass; `paths` writes their steps if the library names them."""
    rows, gaps = rows_of("f", (word,))
    return bool(gaps) and not (rows[0] and rows[0].tag in ASIDE)


def known(kind):
    return kind in TABLE or kind.startswith(VECTOR)


def vector(word):
    """The kind of a vector instruction that `listing` knows, and whether it names a reason against its step."""
    try:
        rows, gaps = rows_of("f", (word,))
    except Exception:
        return None, True
    return (VECTOR + rows[0].tag, bool(gaps)) if rows[0] and is_vector(rows[0]) else (None, True)


def main():
    kinds, unknown, seen = collections.Counter(), collections.Counter(), {}
    lost = collections.Counter()
    functions = shipped = aside = calls = 0
    for path in sys.argv[1:]:
        symbols = set()
        for line in output("readelf", "-W", "--dyn-syms", path):
            f = line.split()
            if len(f) >= 8 and f[3] == "FUNC" and f[6] != "UND" and f[2].isdigit() and int(f[2]):
                symbols.add((int(f[1], 16), int(f[2])))
        code = {}
        for line in output("objdump", "-d", "-w", path):
            if m := re.match(r"\s*([0-9a-f]+):\s+([0-9a-f]{8})\s+(\S+)", line):
                code[int(m[1], 16)] = int(m[2], 16), m[3]
        for start, size in sorted(symbols):
            whole = without = True
            call = False
            for at in range(start, start + size, 4):
                if at not in code:
                    continue
                word, name = code[at]
                if word not in seen:
                    try:
                        seen[word] = decode("f", 0, word, ENCODINGS, allow_dit_sys=True).tag, refused(word)
                    except Exception:
                        seen[word] = vector(word)
                kind, bad = seen[word]
                without &= not bad or name in ASIDE
                if kind is None:
                    unknown[name] += 1
                    whole = False
                    continue
                kinds[kind] += 1
                call |= kind == "bl"
                if bad and known(kind):
                    lost[kind] += 1
                whole &= not bad
            functions += 1
            shipped += whole
            aside += without
            calls += without and call
    total = sum(kinds.values()) + sum(unknown.values())
    steps = sum(n for kind, n in kinds.items() if known(kind)) - sum(lost.values())
    print(f"{functions} functions, {total} instructions, {steps} of them with a step ({100 * steps / total:.1f} %)")
    print(f"functions with a step for every instruction: {shipped}")
    print(f"the same, leaving paciasp, autiasp and bti aside: {aside}, {calls} of them with calls")
    print("not known to the decoder: " + ", ".join(f"{name} {n}" for name, n in unknown.most_common(12)))
    print("no step: " + ", ".join(f"{kind} {n}" for kind, n in kinds.most_common() if not known(kind)))
    print("has a theorem, but not with these operands: " + ", ".join(f"{kind} {n}" for kind, n in lost.most_common()))
    print(f"vector instructions with a step, not in the table below: {sum(n for kind, n in kinds.items() if kind.startswith(VECTOR))}")
    for kind, n in sorted(kinds.items(), key=lambda item: (-item[1], item[0])):
        if kind in TABLE:
            print(f"{kind}\t{n}\t{100 * n / total:.2f}")


main()
