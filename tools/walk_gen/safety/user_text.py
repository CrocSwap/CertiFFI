"""Compare the file that Lean compiles with the user's file.

The generator copies the user's file and adds a head and the proofs of pass 1. A fault there could change a
model, and the certificate would speak about another function than the user wrote. This module therefore uses
nothing from the modules that write the file. Lean's parser says where each proof stands.

The text of the added proofs is not compared with anything. It stands inside a proof, so it cannot change a
definition, and the kernel checks the proof. Lean reads CRLF as LF, and so does this comparison.
"""
import json
from hashlib import sha256

HEAD = "import {0}.Gen.Image\nopen CertiFFI {0}\nopen scoped CertiFFI.Card.Entry.CallSafety.Certify\n"
BUDGET = b"set_option maxHeartbeats 2000000\n"
WHAT = "the file that Lean compiles is not your file with the proofs added"
FAULT = "This is a fault of the tool, not of your file. Report this to the tool owner"


def _refuse(what):
    raise ValueError(f"{what}. {FAULT}")


def _same(user, copy, what):
    if user != copy:
        ours, theirs = user.split(b"\n"), copy.split(b"\n")
        line = next((i for i, (a, b) in enumerate(zip(ours, theirs), 1) if a != b), min(len(ours), len(theirs)) + 1)
        _refuse(f"{what}: line {line} differs")


def _lf(data):
    return data.replace(b"\r\n", b"\n")


def files(path, out, ns, attempt, proofs):
    """Read the user's own file again. `out` holds the run's copy of it, the digest from the start of the run and
    the file that Lean compiles. Returns the digest of the bytes that were compared, for `result.json`."""
    user = path.read_bytes()
    digest = json.loads((out / "before.json").read_text())["author"]
    if not sha256(user).hexdigest() == digest == sha256((out / "input.lean").read_bytes()).hexdigest():
        raise ValueError("your file changed during the run, or the tool did not keep it as it was. Run it again "
                         "and leave the file alone until the end. If this message comes back, report it to the tool "
                         "owner")
    compiled(user, (out / "Author.lean").read_bytes(), ns, attempt, proofs)
    return digest


def begin(user, copy, ns, attempt):
    """Where the user's text begins in the file that Lean compiles. The user's file can start with the same line
    that the tool adds for its proofs."""
    head = HEAD.format(ns).encode()
    if not copy.startswith(head):
        _refuse(f"{WHAT}: the first lines, which the tool writes itself, are not as expected")
    own = user.startswith(BUDGET) and not copy.startswith(BUDGET * 2, len(head))
    return len(head) + len(BUDGET) * (attempt == 1 and copy.startswith(BUDGET, len(head)) and not own)


def _around(i, proofs):
    """The tool puts one blank before a proof, and a new line before and after the last one."""
    return (b"\n    ", b"\n") if i == len(proofs) else (b" ", b"")


def lines(user, copy, ns, attempt, proofs, skipped=()):
    """From a place in the file that Lean compiles, as its messages name it, to the line in the user's file. The
    result is None for the head, for a proof that the tool added and for the `skipped` byte ranges of the copy. Only
    for files that `compiled` has passed."""
    user, copy = _lf(user), _lf(copy)
    at, rows = begin(user, copy, ns, attempt), copy.split(b"\n")
    added = []
    for i, (start, stop) in enumerate(proofs if attempt == 1 else (), 1):
        gap, after = _around(i, proofs)
        added.append((start - len(gap), stop + len(after)))

    def line(number, column):
        place = sum(len(row) + 1 for row in rows[:number - 1]) + len(rows[number - 1].decode()[:column].encode())
        if place < at or any(a <= place < b for a, b in (*added, *skipped)):
            return None
        return 1 + copy.count(b"\n", at, place) - sum(copy.count(b"\n", a, b) for a, b in added if b <= place)
    return line


def compiled(user, copy, ns, attempt, proofs):
    """`user` and `copy` are the bytes of both files. `proofs` has the first and last byte position of each
    `by` block of a certify line in the copy."""
    user, copy = _lf(user), _lf(copy)
    at = begin(user, copy, ns, attempt)
    if attempt == 2:
        return _same(user, copy[at:], WHAT)
    kept = []
    for i, (start, stop) in enumerate(proofs, 1):
        gap, after = _around(i, proofs)
        if not (at <= start - len(gap) and copy[start - len(gap):start + 2] == gap + b"by"
                and start < stop and copy.startswith(after, stop)):
            _refuse(f"{WHAT}: proof {i} is in the wrong place")
        kept.append(copy[at:start - len(gap)])
        at = stop + len(after)
    if not proofs:
        _refuse(f"{WHAT}: it contains no proof")
    _same(user, b"".join(kept) + copy[at:], WHAT)


def offered_many(user, copy, ns, proofs):
    """The file for pass 2 with several certify lines: the user's file with ` by` and a proof after each certify line,
    and nothing else. Each proof starts on the next line; comments in it are the tool's."""
    user, copy = _lf(user).rstrip(), _lf(copy)
    at, what = begin(user, copy, ns, 2), "the file that the tool wrote for pass 2"
    if len(proofs) < 2:
        _refuse(f"{what} does not have a proof for each certify line")
    kept = []
    for start, stop in proofs:
        if not (at <= start - 1 and copy[start - 1:start + 3] == b" by\n" and start < stop):
            _refuse(f"{what} has a proof in the wrong place")
        kept.append(copy[at:start - 1])
        at = stop
    _same(user, b"".join(kept) + copy[at:].rstrip(), f"{what} does not contain your text unchanged")


def offered(user, copy, ns, proofs):
    """The file for pass 2 is the user's file with ` by` after the certify line, and then the proof. The user gives
    it back as their own, so nothing else may stand in it. Only comments may follow the proof."""
    user, copy = _lf(user).rstrip(), _lf(copy)
    at, what = begin(user, copy, ns, 2), "the file that the tool wrote for pass 2"
    if len(proofs) != 1:
        _refuse(f"{what} does not have exactly one proof")
    (start, stop), = proofs
    rest = user[max(0, start - 1 - at):]
    _same(user, copy[at:start - 1] + copy[start + 2:start + 2 + len(rest)], f"{what} does not contain your text unchanged")
    if (copy[start - 1:start + 2] != b" by" or not copy.startswith(b"\n", start + 2 + len(rest))
            or stop < start + 2 + len(rest)
            or any(line.strip() and not line.lstrip().startswith(b"--") for line in copy[stop:].split(b"\n"))):
        _refuse(f"{what} contains more than your text and one proof")
