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


def begin(copy, ns, attempt):
    """Where the user's text begins in the file that Lean compiles."""
    head = HEAD.format(ns).encode()
    if not copy.startswith(head):
        _refuse(f"{WHAT}: the first lines, which the tool writes itself, are not as expected")
    return len(head) + len(BUDGET) * (attempt == 1 and copy.startswith(BUDGET, len(head)))


def compiled(user, copy, ns, attempt, proofs):
    """`user` and `copy` are the bytes of both files. `proofs` has the first and last byte position of each
    `by` block of a certify line in the copy."""
    user, copy = _lf(user), _lf(copy)
    at = begin(copy, ns, attempt)
    if attempt == 2:
        return _same(user, copy[at:], WHAT)
    kept = []
    for i, (start, stop) in enumerate(proofs, 1):
        # The tool puts one blank before a proof, and a new line before and after the last one.
        gap, after = (b"\n    ", b"\n") if i == len(proofs) else (b" ", b"")
        if not (at <= start - len(gap) and copy[start - len(gap):start + 2] == gap + b"by"
                and start < stop and copy.startswith(after, stop)):
            _refuse(f"{WHAT}: proof {i} is in the wrong place")
        kept.append(copy[at:start - len(gap)])
        at = stop + len(after)
    if not proofs:
        _refuse(f"{WHAT}: it contains no proof")
    _same(user, b"".join(kept) + copy[at:], WHAT)


def offered(user, copy):
    """The file for pass 2 is the user's file with ` by` after the certify line, and then the proof."""
    user, copy = _lf(user).rstrip(), _lf(copy)
    same = next((i for i, (a, b) in enumerate(zip(user, copy)) if a != b), min(len(user), len(copy)))
    # The user's text can go on with the same letters as ` by`.
    if not any(copy.startswith(b" by" + user[i:] + b"\n", i) for i in range(max(0, same - 3), same + 1)):
        _same(user, copy[:len(user)], "the file that the tool wrote for pass 2 does not contain your text unchanged")
        _refuse("the file that the tool wrote for pass 2 does not contain your text unchanged")
