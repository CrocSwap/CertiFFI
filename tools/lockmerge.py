#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""git merge driver for tools/lock.tsv (boss D2426, rule 4: removes friction; not a check).

A 3-way merge per row (kind, path): a row changed (added, removed or rehashed) on one side only takes that side;
a row both sides changed the same way is kept; a row both sides changed differently is a CONFLICT (exit 1), because the right hash is that of the merged file,
which only a relock over the merged tree knows: the driver writes ONE row for it, with no markers (sve-v: markers
broke tools/relock.py), ours' row if both sides keep it, else the side that keeps it (the stricter lock); the lander
relocks, and a lander who does not is still caught by G-lock, since that row's hash matches neither merged file. So when two branches touch disjoint locked files (the stacked-land case) the merged lock equals a
relock of the merged tree; otherwise the lander relocks as before. G-lock and the boss pin are unchanged: a wrong
lock still fails G-lock.

A refusal (a malformed or duplicated row, or differing headers) writes git's own 3-way text merge (git merge-file,
with conflict markers) into OURS and exits 1: git does not text-merge after a failing driver, it would leave OURS
unmarked and a lander could commit it, dropping theirs' rows (reviewer-2 MED-1).

Install once per clone (unset, git uses its ordinary text merge; .gitattributes names the driver):
  git config merge.phasec-lock.name "phasec lock.tsv per-row 3-way merge"
  git config merge.phasec-lock.driver "python3 tools/lockmerge.py %O %A %B"
usage: lockmerge.py ANCESTOR OURS THEIRS  (the result is written to OURS)"""
import subprocess
import sys


class Refuse(Exception):
    pass


def refuse(why):
    """reviewer-2 MED-1: leave git's text merge, with markers, in OURS; never OURS unmarked."""
    r = subprocess.run(["git", "merge-file", "-L", "ours", "-L", "base", "-L", "theirs",
                        sys.argv[2], sys.argv[1], sys.argv[3]])
    # reviewer-2 LOW-2: merge-file exits with its conflict count (<= 127), or negative (255) on its own error, which
    # leaves OURS unchanged
    if r.returncode < 0 or r.returncode > 127:
        print("lockmerge: refused (%s); git merge-file failed (rc %d): OURS left unchanged, "
              "resolve by hand" % (why, r.returncode), file=sys.stderr)
    else:
        print("lockmerge: refused (%s); wrote git's text merge%s into the lock" %
              (why, " with conflict markers" if r.returncode else ""), file=sys.stderr)
    sys.exit(1)


def parse(p):
    lines = [l.rstrip("\n") for l in open(p, encoding="utf-8") if l.strip()]
    rows = {}
    for l in lines[1:]:
        f = l.split("\t")
        if len(f) < 2 or (f[0], f[1]) in rows:   # reviewer-2 LOW-2: a malformed or duplicated row is an error
            raise Refuse("malformed or duplicate row %r" % l)
        rows[(f[0], f[1])] = l
    return (lines[0] if lines else ""), rows


def merge(o, a, b):
    (ho, ro), (ha, ra), (hb, rb) = o, a, b
    if not (ho == ha == hb):
        return None, ["header differs"]
    # reviewer-2 LOW-1: ours' order (relock.py keeps a lock's row order), each row only theirs has placed right
    # after its predecessor in theirs, so a driver-merged lock is byte-identical to the text merge + relock
    keys = list(ra)
    prev = None
    for k in rb:
        if k not in keys:
            keys.insert(keys.index(prev) + 1 if prev in keys else 0, k)
        prev = k
    keys += [k for k in ro if k not in keys]           # (rows both sides removed stay removed below)
    out, bad = [], []
    for k in keys:
        x, y, z = ro.get(k), ra.get(k), rb.get(k)
        if y == z: r = y
        elif y == x: r = z
        elif z == x: r = y
        else:
            bad.append(k[1])           # sve-v (stack6v3): one row, no markers; relock recomputes its hash
            r = y if y is not None else z
        if r is not None:
            out.append(r)
    return [ha] + out, bad


if __name__ == "__main__":
    if len(sys.argv) != 4:
        sys.exit(__doc__)
    try:
        sides = [parse(a) for a in sys.argv[1:4]]
    except Refuse as e:
        refuse(e)
    res, bad = merge(*sides)
    if res is None:
        refuse(bad[0])
    with open(sys.argv[2], "w", encoding="utf-8") as f:
        f.write("".join(l + "\n" for l in res))
    for p in bad:
        print("lockmerge: CONFLICT %s: both sides changed its row; kept one row, relock the merged tree (tools/relock.py)" % p,
              file=sys.stderr)
    sys.exit(1 if bad else 0)
