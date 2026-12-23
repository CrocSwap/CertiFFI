# SPDX-License-Identifier: Apache-2.0
"""Handwritten instruction cases for graph and proof rendering tests."""
from .encodings import decode
from .kernel_encodings import ALL_ENCODINGS


def listing(*ops, encodings=ALL_ENCODINGS):
    forms = {name: (base, layout) for name, base, _, layout in encodings}
    result = []
    for i, (tag, *fields) in enumerate(ops):
        base, layout = forms[tag]
        assert len(layout) == len(fields)
        word = base
        for x, (pos, bits) in zip(fields, layout):
            word |= (x % (1 << bits)) << pos
        result.append(decode("test", i, word, encodings))
    return result


def fold(base=6, cursor=9, count=5, value=8, acc=7):
    return [
        ("orr", 1, 0, base, 0, 31, cursor),
        ("movz", 1, 0, 0, acc),
        ("cbz", 1, 5, count),
        ("ldrPost", 1, 8, cursor, value),
        ("addShift", 1, 0, value, 0, acc, acc),
        ("subsImm", 1, count, count, 1, 0),
        ("condBranch", -3, 1),
        ("ret", 30),
    ]


def compare(a, b):
    return ("subsShift", 1, 0, b, 0, a, 31)


def rotated():
    # The first trip jumps over the common increment. Both body paths
    # return to that increment, and one skips the second load.
    return [("cbz", 1, 9, 4), ("jump", 4),
            ("subsImm", 1, 4, 4, 1, 0), ("addImm", 1, 2, 2, 16, 0),
            ("condBranch", 5, 0), ("ldrU", 1, 0, 2, 9),
            ("cbz", 1, -4, 9), ("ldrU", 1, 1, 2, 8),
            ("jump", -6), ("ret", 30)]


def copy(up=False, src=6, dst=7, n=3, p=11, x=13):
    body = ([("movz", 1, 0, 0, p), ("ldrbReg", p, 3, 0, src, x),
             ("strbReg", p, 3, 0, dst, x), ("addImm", 1, p, p, 1, 0), compare(n, p)]
            if up else [("orr", 1, 0, dst, 0, 31, p), ("ldrbPost", 1, src, x),
                        ("subsImm", 1, n, n, 1, 0), ("strbPost", 1, p, x)])
    return [("cbz", 1, len(body)+2, n), *body, ("condBranch", 1-len(body), 1), ("ret", 30)]


def split(p=4, e=5, a=11, x=13):
    zero = ("orr", 1, 0, 31, 0, 31, a)
    tail = [("orr", 1, 0, a, 0, 31, p), ("ret", 30)]
    return [compare(p, e), ("condBranch", 8, 0), zero, ("ldrPost", 1, 8, p, x),
            compare(p, e), ("eorShift", 1, 0, a, 0, x, a),
            ("condBranch", -3, 1), *tail, zero, *tail]


def compare_bytes(p=6, q=7, n=8, a=10, b=11):
    return [("cbz", 1, 7, n), ("ldrbPost", 1, p, a), ("ldrbPost", 1, q, b),
            ("subsShift", 0, 0, b, 0, a, a), ("condBranch", 4, 1),
            ("subsImm", 1, n, n, 1, 0), ("condBranch", -5, 1),
            ("orr", 0, 0, 31, 0, 31, a), ("orr", 0, 0, a, 0, 31, p), ("ret", 30)]


def pointer_fold(src=5, cursor=6, limit=7, elem=9, acc=8):
    return [("orr", 1, 0, src, 0, 31, cursor), ("movz", 1, 0, 0, acc),
            compare(cursor, limit), ("condBranch", 5, 0),
            ("ldrPost", 1, 8, cursor, elem), ("eorShift", 1, 0, elem, 0, acc, acc),
            compare(limit, cursor), ("condBranch", -3, 1), ("ret", 30)]


def fill(dst=4, n=7, p=12, ix=6, x=3):
    return [("cbz", 1, 6, n), ("subImm", 1, p, dst, 1, 0),
            ("orr", 1, 0, n, 0, 31, ix), ("subsImm", 1, n, n, 1, 0),
            ("strbReg", ix, 3, 0, p, x), ("condBranch", -3, 1), ("ret", 30)]
