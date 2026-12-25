# SPDX-License-Identifier: Apache-2.0
"""Find the places where a model tests the sign of a wrapped difference (rows 52 and 71).

`(x - y).toInt < 0` is not "x is less than y" if the difference does not fit. This is a text search in the definitions
of the author file, after comments and strings are blanked. It proves nothing and changes no verdict."""
import re

WIDTHS = {"U8": 8, "U16": 16, "U32": 32, "U": 64, "W": 64, "BitVec 8": 8, "BitVec 16": 16, "BitVec 32": 32,
          "BitVec 64": 64}
_DIGITS = r"(?:0[xX][0-9a-fA-F]+|\d+)(?:#\w+)?"
_NUMBER = rf"\(\s*-?\s*{_DIGITS}\s*(?::[\w\s.]+)?\)|(?:-\s*)?{_DIGITS}"
_ORDER = r"<=|>=|<(?![<|])|>(?!>)|≤|≥"
_MIRROR = {"<": ">", ">": "<", "≤": "≥", "≥": "≤"}
_SHARED = re.compile(r"&&&|\|\|\||\^\^\^|\+\+|::|&&|\|\||\|>|<\||=>|:=|[<>≤≥=≠∧∨;,](?![<>])|\b(?:if|then|else|let|fun|match)\b")


# After an arithmetic sign a comparison is about more than the difference: `y * (x - y).toInt < 0`.
_ARITHMETIC = re.compile(r"(?:[-+*%]|~~~|(?<!\\)/|(?<!\^)\^)$")
_WORDS = frozenset("if then else bif not do return by in from unless while until suffices termination_by decreasing_by at "
                   "fun let have show match with where assert mut".split())


def _starts(before, known=False):
    """Whether a new term starts after `before`. `known`: a spelling that has had its note since row 52. There only
    arithmetic counts, so that no word or sign that nobody thought of here can hide a sign test (D4064). For the others
    a closing bracket or a name that is no word of Lean stands before an argument."""
    text = before.rstrip()
    if not text or _ARITHMETIC.search(text):
        return not text
    if known or "\n" in before[len(text):]:
        return True
    name = re.search(r"[^\W\d][\w'.!?]*$|\d[\w.]*$", text)
    return name[0] in _WORDS if name else text[-1] not in ")]}⟩"


def _joined(body, m):
    """The value of a `let`, with the lines below it that stand further right than the word `let` or start with a
    sign that goes on with the value."""
    value, column = m[2], m.start() - (body.rfind("\n", 0, m.start()) + 1)
    if body[m.end():m.end()+1] == ";":
        return value
    for line in body[m.end()+1:].split("\n"):
        if line.strip() and len(line) - len(line.lstrip()) <= column and not re.match(
                r"\s*(?:[-+*/%^.]|&&&|\|\|\||\|>|<<<|>>>)", line):
            break
        value += " " + line.split(";")[0].strip()
        if ";" in line:
            break
    return value


def _forward(text, start):
    """The end of the operand at `start`: a bracketed group, or a dotted name, both with what hangs on them."""
    if start < len(text) and text[start] == "(":
        depth = 0
        for i in range(start, len(text)):
            depth += {"(": 1, "[": 1, ")": -1, "]": -1}.get(text[i], 0)
            if depth == 0:
                return i + 1
        return None
    m = re.compile(r"[^\W\d][\w'.]*").match(text, start)
    return m.end() if m else None


def _flat(text):
    """`text` with everything inside brackets blanked."""
    out, depth = [], 0
    for c in text:
        depth -= c in ")]"
        out.append(" " if depth > 0 else c)
        depth += c in "(["
    return "".join(out)


def difference(text):
    """(x, y) if `text` is the difference x - y, perhaps in brackets or with its type. Else None."""
    text = text.strip()
    while text.startswith("(") and _forward(text, 0) == len(text):
        text = text[1:-1].strip()
    flat = _flat(text)
    if m := re.search(r":(?!=)", flat):
        return difference(text[:m.start()])
    if m := re.match(r"BitVec\.sub\s+", text):
        middle = _forward(text, m.end())
        rest = text[middle:].strip() if middle else ""
        return (text[m.end():middle], rest) if rest and not re.search(r"\s", _flat(rest)) else None
    if _SHARED.search(flat.replace(">>>", "   ").replace("<<<", "   ")):
        return None
    signs = [m for m in re.finditer(r"[+-]", flat) if re.search(r"[\w')\]!?]\s*$", flat[:m.start()])]
    if not signs or signs[-1][0] == "+":
        return None
    cut = signs[-1].start()
    x, y = (" ".join(part.split()) for part in (text[:cut], text[cut+1:]))
    return (x, y) if x and y else None


def _small(text):
    """-1, 0 or 1 for a written number of that value. Else None."""
    m = re.fullmatch(rf"\(?\s*(-?)\s*({_DIGITS})\s*(?::[\w\s.]+)?\)?", text.strip())
    digits = m[2].split("#")[0]
    value = int(digits, 16 if digits[:2] in ("0x", "0X") else 10) * (-1 if m[1] else 1)
    return value if -1 <= value <= 1 else None


def _meaning(order, bound, x, y):
    """(less, a, b): x - y against the bound tests "a is less than b", or that it is not. None if it is no sign test."""
    order = order.replace("<=", "≤").replace(">=", "≥")
    return {("<", 0): (True, x, y), ("≤", -1): (True, x, y), ("≥", 0): (False, x, y), (">", -1): (False, x, y),
            (">", 0): (True, y, x), ("≥", 1): (True, y, x), ("≤", 0): (False, y, x), ("<", 1): (False, y, x)
            }.get((order, bound))


def _blocks(code):
    """(name, start, end) of each definition."""
    name, start = None, 0
    for m in re.finditer(r"(?m)^[ \t]*(?:(?:private|protected|noncomputable|partial|@\[[^\]\n]*\])\s+)*"
                         r"(?:(def|abbrev)\s+([\w'.]+)|(?:certify|layout|theorem|lemma|example|instance|structure|"
                         r"namespace|end|open|section)\b)", code):
        if name:
            yield name, start, m.start()
        name, start = m[2], m.start()
    if name:
        yield name, start, len(code)


def widths(code):
    """WIDTHS as the author file has them: it may say `abbrev U := BitVec 32`."""
    own = re.findall(r"(?m)^\s*(?:abbrev|def)\s+(\w+)\s*(?::\s*Type\s*)?:=\s*\(?BitVec\s+(\d+)\)?\s*$", code)
    return WIDTHS | {name: int(bits) for name, bits in own if name in WIDTHS}


def tests(code):
    """The places, in order: model, line, text, less, a, b, whether it is a comparison, the width of the names, and
    `span`: its offsets in `code`. The place where `let` names the difference is not in it."""
    found, own_widths = [], widths(code)
    for model, start, end in _blocks(code):
        body = code[start:end]
        types = {}
        for names, kind in re.findall(r"\(([\w'\s]+):\s*(U8|U16|U32|U|W|BitVec\s+(?:8|16|32|64))\s*\)", body):
            types |= dict.fromkeys(names.split(), own_widths[" ".join(kind.split())])
        # Every name bound by `let`, `have` or `fun`: (from where, the difference or None, whether it is `.toInt` of it).
        bound = {}
        for m in re.finditer(r"\bfun\b([^=]*?)=>", body):
            for name in re.findall(r"[^\W\d][\w']*", m[1]):
                bound.setdefault(name, []).append((m.end(), None, False))
        for m in re.finditer(r"\b(?:let|have)\s+(?:mut\s+)?([^\W\d][\w']*)\s*(?::[^=;\n]*)?:=\s*([^;\n]*)", body):
            value, whole = _joined(body, m).strip(), False
            if value.endswith(".toInt"):
                value, whole = value[:-6], True
                value = value if value.startswith("(") and _forward(value, 0) == len(value) else ""
            bound.setdefault(m[1], []).append((m.end(), difference(value), whole))

        types = {v: w for v, w in types.items() if v not in bound}  # Bound again: another type, perhaps.

        def named(name, at):
            """(difference, whether it is an integer) of the name's last binding before `at`, or (None, False)."""
            seen = [b for b in bound.get(name, ()) if b[0] <= at]
            return max(seen, key=lambda b: b[0])[1:] if seen else (None, False)

        def subject(at):
            """(end, difference, whether it is an integer) of the operand at `at`, or None."""
            stop = _forward(body, at)
            if stop is None:
                return None
            if body[at] == "(":
                pair, whole = difference(body[at:stop]), False
                if pair is None:  # `((x - y).toInt)`, `(d.toInt)`, `(d)`
                    inner = body[at+1:stop-1].strip()
                    if inner.endswith(".toInt"):
                        inner, whole = inner[:-6], True
                    if re.fullmatch(r"[\w']+", inner):
                        pair, known = named(inner, at)
                        whole = whole or known
                    elif whole and inner.startswith("(") and _forward(inner, 0) == len(inner):
                        pair = difference(inner)
            else:
                name = re.compile(r"[\w']+").match(body, at)
                stop = name.end()
                pair, whole = named(name[0], at)
            if pair is None:
                return None
            if m := re.compile(r"\s*\.toInt\b(?!\.)").match(body, stop):
                stop, whole = m.end(), True
            return stop, pair, whole

        def add(first, last, meaning, compares=True):
            less, a, b = meaning
            line = code.count("\n", 0, start + first) + 1
            found.append(dict(model=model, line=line, text=" ".join(body[first:last].split()), less=less, a=a, b=b,
                              compares=compares, types=types,
                              span=(start + first, start + last)))

        for m in re.finditer(r"(?<![\w'.])(?:\(|[^\W\d][\w']*)", body):
            at = m.start()
            if (seen := subject(at)) is None:
                continue
            stop, (x, y), whole = seen
            before, rest = body[:at], body[stop:]
            if whole:
                right = re.match(rf"\s*({_ORDER})\s*({_NUMBER})(?!\s*(?:-(?!>)|[+*%.]|/(?!\\)|\^(?!\^))|\w)", rest)
                left = re.search(rf"(?<![\w'.#])({_NUMBER})\s*({_ORDER})\s*$", before)
                sense = right and _meaning(right[1], _small(right[2]), x, y)
                if sense and _starts(before, sense[1] == x and _small(right[2]) == 0):
                    add(at, stop + right.end(), sense)
                elif left and not re.match(r"\s*(?:-(?!>)|[+*%]|/(?!\\)|\^(?!\^))", rest):
                    order = left[2].replace("<=", "≤").replace(">=", "≥")
                    sense = _meaning(_MIRROR[order], _small(left[1]), x, y)
                    if sense and _starts(before[:left.start()], sense[1] == x and _small(left[1]) == 0):
                        add(left.start(), stop, sense)
                continue
            if m := re.match(rf"\s*\.(slt|sle)\s+({_NUMBER})(?!\w)", rest):
                if sense := _meaning("<" if m[1] == "slt" else "≤", _small(m[2]), x, y):
                    add(at, stop + m.end(), sense)
            elif m := re.match(r"\s*\.msb\b", rest):
                add(at, stop + m.end(), (True, x, y))
            elif m := re.search(rf"\bBitVec\.(slt|sle)\s+({_NUMBER})\s*$|(?<![\w'.#])({_NUMBER})\.(slt|sle)\s*$", before):
                if sense := _meaning(">" if (m[1] or m[4]) == "slt" else "≥", _small(m[2] or m[3]), x, y):
                    add(m.start(), stop, sense)
            elif m := re.search(r"\bBitVec\.(slt|sle)\s*$", before):
                if (n := re.match(rf"\s*({_NUMBER})", rest)) and (
                        sense := _meaning("<" if m[1] == "slt" else "≤", _small(n[1]), x, y)):
                    add(m.start(), stop + n.end(), sense)
            elif m := re.search(r"\bBitVec\.msb\s*$", before):
                add(m.start(), stop, (True, x, y))
            elif m := re.match(r"\s*>>>\s*(\d+)(?:#\d+)?(?![\w.]|\s*(?:>>>|<<<))", rest):
                sizes = {types.get(v) for v in (x, y)} - {None}
                if sizes == {int(m[1]) + 1} and (
                        _starts(before) or re.search(r"(?:[+*]|&&&|\|\|\||\^\^\^)\s*$", before[-20:])):
                    add(at, stop + m.end(), (True, x, y), compares=False)
    return sorted(found, key=lambda p: p["span"])
