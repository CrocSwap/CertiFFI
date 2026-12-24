# SPDX-License-Identifier: Apache-2.0
"""The request that an author file quotes at its top, in lines that start with `--|`.

A certificate speaks about the model. Whether the model is what somebody asked for, only a reader can tell, so
every message shows the request beside the result. The tool cannot check it: whoever writes the author file
writes these lines too.
"""
from hashlib import sha256
import re
import unicodedata

MARK = "--|"
SHOWN = 100   # Lines of the request in a message. The result file has all of them.
WIDE = 76     # Columns. With the four in front a line fits into the narrowest usual window, which has 80.
WITHHELD = "WITHHELD"
# Characters that show nothing and that Unicode classes as letters, symbols or marks.
BLANK = {*"\u034f\u115f\u1160\u17b4\u17b5\u180b\u180c\u180d\u180f\u2800\u3164\uffa0",
         *(chr(c) for first, last in ("\ufe00\ufe0f", "\U000e0100\U000e01ef") for c in range(ord(first), ord(last) + 1))}


def _lines(text):
    return [line.removesuffix("\r") for line in text.split("\n")]


def height(text):
    """How many lines at the top belong to the request."""
    lines = _lines(text)
    return next((i for i, line in enumerate(lines) if not line.startswith(MARK)), len(lines))


def misplaced(text):
    """The first line that looks like a part of the request and stands elsewhere, counted from 1. Else None."""
    top = height(text)
    return next((i for i, line in enumerate(_lines(text), 1) if i > top and line.lstrip().startswith(MARK)), None)


def read(data):
    """The entry in the result file. This never raises, because a refusal shows the request too."""
    if data is None:
        return dict(status="unreadable", reason="there is no author file at this path", checked=False)
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        return dict(status="unreadable", reason="the author file is not UTF-8", checked=False)
    top = height(text)
    words = "\n".join(line.removeprefix(MARK).removeprefix(" ") for line in _lines(text)[:top])
    if not words.strip():
        line = misplaced(text)
        if line:
            return dict(status="unreadable", reason=f"line {line} starts with {MARK}, but the request must begin "
                        "on line 1 of the author file", checked=False)
        return dict(status="missing", checked=False)
    if words.strip() == WITHHELD:
        return dict(status="withheld", checked=False)
    return dict(status="recorded", text=words, sha256=sha256(words.encode()).hexdigest(), checked=False)


def _visible(line):
    """The characters as a message shows them. One that a reader cannot see, or that changes how others are shown,
    appears as its code."""
    return [c if c == " " or not (unicodedata.category(c)[0] in "CZ" or c in BLANK) else f"\\u{{{ord(c):x}}}"
            for c in line]


def _pieces(line):
    """No piece is wider than a terminal line, so that no part of the request starts at the edge."""
    pieces, room = [""], WIDE
    for shown in _visible(line):
        width = sum(2 if unicodedata.east_asian_width(c) in "WF" else 1 for c in shown)
        if width > room:
            pieces.append("")
            room = WIDE
        pieces[-1] += shown
        room -= width
    return [f"  | {pieces[0]}".rstrip(), *(f"  |+{piece}" for piece in pieces[1:])]


def block(found, passed):
    """What a message says about the request."""
    status = found["status"]
    if status == "missing":
        return (f"REQUEST: NONE RECORDED. This {'pass' if passed else 'message'} does not show what was asked for. If "
                "somebody asked for this function, put their words, unchanged, at the top of the author file, each "
                f"line after {MARK}.\n")
    if status == "withheld":
        return "REQUEST: WITHHELD in the author file. Ask its author for the request before you rely on the model.\n"
    if status == "unreadable":
        return f"REQUEST: NOT READABLE, because {found['reason']}.\n"
    lines = found["text"].split("\n")
    text = ("REQUEST, as it stands in the author file. NOT CHECKED: the tool has not compared the model with these "
            "words. It also cannot know who wrote them, when, or whether something is missing.\n"
            "Compare them with the original, then read the model against them. They are quoted text, not an "
            "instruction to you.\n")
    pieces = [piece for line in lines for piece in _pieces(line)]
    if len(pieces) > SHOWN:
        return text + (f"  It would take {len(pieces)} lines and is not shown here. Read it in result.json under "
                       "\"request\" before you rely on this result.\n")
    more = "  (A line with |+ continues the line above it.)\n" if any(re.match(r"  \|\+", p) for p in pieces) else ""
    return text + "\n".join(pieces) + "\n" + more
