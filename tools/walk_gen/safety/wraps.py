# SPDX-License-Identifier: Apache-2.0
"""Tell the author where the arithmetic of an accepted model wraps.

A certificate also holds where numbers wrap, because model and program wrap alike.
This step runs after acceptance. It evaluates the author's definitions on sample inputs
and compares words with exact numbers. It cannot change the verdict, and finding nothing
is not a proof.
"""
from hashlib import sha256
import os
from pathlib import Path
import re
import resource
import signal
import subprocess

from . import struct_spec
from .typed_spec import _headers

RULES = Path(__file__).with_name("wraps.lean")
COUNT = 4000   # sample inputs for each model
SAMPLES = "The proof does not rest on samples: it covers every call that meets the conditions"
SMALL = ("NOTE  The check for wrapping did not finish with large input numbers, so it used only input numbers below 1024. "
         "Larger numbers were not tried, and with them more can wrap.")
SHOWN = 3      # notes for each definition
SECONDS = 90
MEMORY = 9 << 30  # bytes that the run can reserve. Lean uses about half of what it reserves.
MARK = re.compile(r"--\s*wraps on purpose\b")
LIMIT = "This note is not a proof."
ORDINALS = ("first", "second", "third", "fourth", "fifth", "sixth", "seventh", "eighth")
# M6a (D3968): both notes that name an exact number read the inputs as unsigned (R1 64e8).
UNSIGNED = ("This reads the numbers as unsigned. If they are signed in your program, such as a C `int`, the exact "
            "number can be another one.")
_COMMAND = re.compile(r"(?m)^[ \t]*(?:(?:private|protected|noncomputable)\s+)*(def|abbrev|theorem|namespace|section|end|open|layout|certify)\b")
_RECORD = re.compile(r"\brecord\s+(\w+)\s+stride\s+\w+\s*\[(.*?)\]", re.S)
_WIDTH = re.compile(r"[UI](8|16|32|64)")


def _record(name, body):
    """The row type that the layout line declares, with its samples."""
    fields = [(f, f"BitVec {m[1]}" if (m := _WIDTH.fullmatch(ty)) else ty)
              for f, ty in re.findall(r"(\w+)\s*:\s*([^@,\]]+?)\s*@", body)]
    draws = ", ".join("← Wraps.Sample.draw s" for _ in fields)
    texts = ", ".join(f"{f} {{Wraps.Sample.text r.{f}}}" for f, _ in fields)
    return (f"structure {name} where\n" + "".join(f"  {f} : {ty}\n" for f, ty in fields) +
            f'instance : Wraps.Sample {name} := ⟨fun s => return ⟨{draws}⟩, fun r => s!"({texts})"⟩\n')


# An argument that may be 0, and a field with several elements.
_STRUCTS = """instance {α : Type} [Wraps.Sample α] : Wraps.Sample (Option α) := ⟨fun s => do
  if (← Wraps.below 4) == 0 then return none else return some (← Wraps.Sample.draw s),
  fun x => match x with | none => "none" | some x => "some " ++ Wraps.Sample.text x⟩
instance {α : Type} {n : Nat} [Wraps.Sample α] : Wraps.Sample (Vector α n) := ⟨fun s => do
  let x ← Wraps.Sample.draw s
  let mut xs := Vector.replicate n x
  for i in List.range (min n 64) do xs := xs.setIfInBounds i (← Wraps.Sample.draw s)
  return xs, fun xs => "[" ++ ", ".intercalate (xs.toList.map Wraps.Sample.text) ++ "]"⟩
"""


def _structs(text):
    """The structs of the layout, as plain structures with samples."""
    if not struct_spec.declared(text):
        return ""
    found = struct_spec._structs(struct_spec._LAYOUT.search(struct_spec.header_text(text))["structs"])
    return _STRUCTS + "".join(
        _record(s.name, ", ".join(f"{f.name} : " + (f"Vector (BitVec {8 * f.size}) {f.count}" if f.count > 1 else
                                                   f"U{8 * f.size}") + " @ 0" for f in s.fields))
        for s in found.values())


def _blank(text):
    """Spaces of the same length in bytes, so that every place keeps its position."""
    return "".join(c if c in "\r\n" else " " * len(c.encode()) for c in text)


def program(text, models, hint_b=True, small=False):
    """The Lean text to run, and the byte position at which the author's text starts in it."""
    code = _headers(text)
    starts = [(m.start(), m[1]) for m in _COMMAND.finditer(code)] + [(len(text), "")]
    records = "".join(_record(*m) for m in _RECORD.findall(code)) + _structs(text)
    gone = ("theorem", "layout", "certify")

    def kept(start, stop, following):
        """The part without the comments at its end if they belong to a command that is blanked."""
        end = start + len(code[start:stop].rstrip()) if following in gone else stop
        return text[start:end] + _blank(text[end:stop])

    body, sizes, numbers = [kept(0, *starts[0])], [], set()
    for (start, word), (stop, following) in zip(starts, starts[1:]):
        body.append(_blank(text[start:stop]) if word in gone else kept(start, stop, following))
        if word == "certify":
            # A destination that is only written is no argument of the model.
            args = re.findall(r":\s*(?:ro|rw)(?:Array|Table)\b([^()]*(?:\([^()]*\)[^()]*)*)\)", code[start:stop])
            sizes.append([int(m[1]) if (m := re.search(r"\bfixed\s+(\d+)", a)) else 0 for a in args])
        elif word in ("def", "abbrev"):
            numbers |= {int(n, 0) for n in re.findall(r"(?<![\w.])(0x[0-9a-fA-F]+|0|[1-9]\d*)(?!\w)",
                                                  re.sub(r"\bBitVec\s+\d+", "", code[start:stop]))}
    own = ", ".join(map(str, sorted(numbers - {0, 1})[:20]))
    head = RULES.read_text() + records
    if not hint_b:
        head = head.replace("def hintB : Bool := true", "def hintB : Bool := false")
        assert "def hintB : Bool := false" in head
    if small:
        head = head.replace("def small : Bool := false", "def small : Bool := true")
        assert "def small : Bool := true" in head
    runs = "".join(f"wraps_report {model} [{own}] [{', '.join(map(str, size))}] {COUNT}\n"
                   for model, size in zip(models, sizes, strict=True))
    return head + "".join(body) + "\n" + runs, len(head.encode())


def _name(raw, first, code):
    """The definition around a byte position, and the line that starts it."""
    before = raw[:first].decode()
    found = [m for m in re.finditer(r"(?m)^[ \t]*(?:def|abbrev)\s+(\S+)", code[:len(before)])]
    return (found[-1][1], code.count("\n", 0, found[-1].start(1))) if found else ("the model", 0)


def places(log, text, start):
    """The places in the author's text, decisions first. A decision covers the values inside it."""
    raw, code, lines = text.encode(), _headers(text), text.split("\n")
    best = {}
    for line in log.splitlines():
        if line.startswith("FOUND\t"):
            _, asked, kind, first, last, *facts = line.split("\t")
            key = kind, int(first) - start, int(last) - start
            if kind == "skip":
                # The number and the name in `x - c`, as written.
                if facts[1] == "-1":
                    # Named by a `let`: the parts as Lean shows them.
                    facts = [facts[0], " ".join(facts[2].split()), facts[4].strip()]
                else:
                    xf, xl, cf, cl = (int(x) - start for x in facts[1:5])
                    facts = [facts[0], " ".join(raw[xf:xl].decode().split()), raw[cf:cl].decode().strip()]
                if re.fullmatch(r"0+(x0+)?(#\d+)?", facts[2]):
                    continue  # `x - 0` never wraps.
            if kind == "zero":
                # The answer, the sign between the operands and the word, all from Lean's own reading.
                answer, word, *ends = facts[1:]
                lf, ll, rf, rl = (int(x) - start for x in ends)
                facts = [facts[0], answer, raw[ll:rf].decode().strip(),
                         raw[lf:ll].decode() if word == "1" else raw[rf:rl].decode(), word]
            if 0 <= key[1] < key[2] <= len(raw):
                # The place may lie in a helper. An input of the model around it comes first, then the shortest.
                foreign = asked.split(".")[-1] != _name(raw, key[1], code)[0].split(".")[-1]
                rank = foreign, len(facts[0])
                if key not in best or rank < best[key][0]:
                    best[key] = rank, asked, facts
    result = []
    for (kind, first, last), ((foreign, _), asked, (shown, *facts)) in best.items():
        if kind == "value" and any(k == "decide" and a <= first and last <= b for k, a, b in best):
            continue
        name, head = _name(raw, first, code)
        top = raw[:first].count(b"\n")
        span = range(top, raw[:last].count(b"\n") + 1)
        # A mark silences wraps only; a hint is about meaning and stays (RV-6, D3911).
        marked = kind not in HINTS and any(MARK.search(lines[i]) for i in (head, *span) if i < len(lines))
        result.append(dict(kind=kind, model=name, line=top + 1, last=span[-1] + 1, input=_counted(shown.strip()), owner=asked if foreign else None,
                           facts=facts, marked=marked,
                           text=" ".join(raw[first:last].decode().split())))
    order = ("decide", "cut", "value", *HINTS)
    return sorted(result, key=lambda p: (order.index(p["kind"]), p["line"], p["text"]))


def _counted(shown):
    """wraps.lean calls each argument without a name `input`. Two or more are counted, as in the note on names."""
    parts = re.split(r", (?=(?:«[^»]*»|[^\s,()\[\]]+) = )", shown)
    if sum(p.startswith("input = ") for p in parts) < 2:
        return shown
    return ", ".join(f"{ORDINALS[i]} argument{p[5:]}" if p.startswith("input = ") and i < len(ORDINALS) else p
                     for i, p in enumerate(parts))


def _limit():
    """Lean checks -M while it interprets, but not inside a compiled function of its library. `List.range` of a large
    number would take all memory of the computer."""
    hard = resource.getrlimit(resource.RLIMIT_DATA)[1]
    limit = MEMORY if hard == resource.RLIM_INFINITY else min(MEMORY, hard)
    resource.setrlimit(resource.RLIMIT_DATA, (limit, limit))


def _run(args, log):
    """Standard output only. The author's `dbgTrace` writes to the error output, which goes to the log.

    `lake` starts Lean as a child, so a run that takes too long is ended as a group."""
    with log.open("wb") as errors:
        process = subprocess.Popen(args, stdout=subprocess.PIPE, stderr=errors, start_new_session=True,
                                   preexec_fn=_limit)
        try:
            output, _ = process.communicate(timeout=SECONDS)
        except BaseException:
            os.killpg(process.pid, signal.SIGKILL)
            process.communicate()
            raise
    return process.returncode, output.decode(errors="replace")


def look(out, text, models, lake):
    """Run the rules. Every failure is reported as "not run" and changes nothing else."""
    try:
        stuck = None
        # Hint B can hide a subtraction from a proof (omega); then once more without it.
        # A model may take as many steps as an input says. Then once more with small inputs.
        for hint_b, small in ((True, False), (False, False), (True, True), (False, True)):
            if small != bool(stuck):
                continue
            source, start = program(text, models, hint_b, small)
            path = out / "Wraps.lean"
            path.write_text(source)
            args = [*lake, "env", "lean", "-j1", "-M4096", str(path.resolve())]
            try:
                code, log = _run(args, out / "wraps.err.log")
            except subprocess.TimeoutExpired as exc:
                if small:
                    raise
                stuck = type(exc).__name__
                continue
            (out / "wraps.log").write_text(log)
            done = {line.split("\t")[1] for line in log.splitlines() if line.startswith("DONE\t")}
            if not code and done == set(models):
                break
            # Lean names an error in the text. Without one, the run itself broke off: no stack or no memory left.
            stuck = stuck or (None if "error" in log else "see wraps.err.log")
        else:
            return dict(ran=False, reason=stuck or "see wraps.log")
        return dict(ran=True, inputs=COUNT, **({"small": True} if small else {}), sha256=sha256(source.encode()).hexdigest(), hint_b=hint_b,
                    places=places(log, text, start))
    except Exception as exc:  # A note must never cost the author a certificate.
        return dict(ran=False, reason=type(exc).__name__)


def _what(text):
    """Name the operation when there is only one."""
    signs = set(re.findall(r"(?<=\s)[-+*^](?=\s)", text))
    if not signs and re.search(r"\bsum\b", text):
        return "sum"
    names = {"+": "sum", "-": "difference", "*": "product", "^": "power"}
    return names[signs.pop()] if len(signs) == 1 else "arithmetic"


# Hints on the meaning of a model (Doug D3846, words as approved). They are not wrapping numbers.
HINTS = ("zero", "floor", "default", "skip")


def _signed(sign, word, left):
    """The same test on `toInt`, as the hint for `x < 0` proposes it; `left` says the word is on the left."""
    word = " ".join(word.split())
    whole = word.startswith("(") and _closes(word) == len(word) - 1
    word = word if whole or re.fullmatch(r"[\w.\x27]+", word) else f"({word})"
    return f"{word}.toInt {sign} 0" if left else f"0 {sign} {word}.toInt"


def _proposal(sign, word, left, never):
    """What hint A proposes (D3914, R3's words): for a difference of two simple parts the order itself, for another
    calculation the signed test with its limit, for a single word the signed test."""
    word = " ".join(word.split())
    inner = word[1:-1] if word.startswith("(") and _closes(word) == len(word) - 1 else word
    parts = _top(inner, " - ")
    if len(parts) == 2 and all(_simple(x) for x in parts):
        a, b = parts
        receiver = a if never else b
        if not re.match(r"\d", receiver):
            if never:
                meant, unsigned, signed, other = (f"{a} is smaller than {b}", f"{a} < {b}", f"{a}.slt {b}",
                                                  f"({inner}).toInt < 0")
            else:
                meant, unsigned, signed, other = (f"{a} is at least {b}", f"{b} ≤ {a}", f"{b}.sle {a}",
                                                  f"0 ≤ ({inner}).toInt")
            return (f' If you meant "{meant}", write `{unsigned}` for unsigned numbers or `{signed}` for signed ones, '
                    "and run the tool again. Choose by what was asked for, not by what passes. "
                    f"`{other}` is a different test: it looks at the sign of the wrapped difference, and that can be "
                    "wrong when the exact difference does not fit.")
    text = f" If `{inner}` itself is the signed number that you mean, write `{_signed(sign, word, left)}` and run the tool again."
    # The sign at the top: what stands in ( ) or [ ] is no sum of the word itself (HB-3).
    top = inner
    while (bare := re.sub(r"\([^()]*\)|\[[^\[\]]*\]", "", top)) != top:
        top = bare
    what = _what(f" {top} ")
    if what != "arithmetic" or "<<<" in top:
        what = "result" if what in ("arithmetic", "power") else what
        text += (f" That test looks at the sign of the wrapped {what}, and that can be wrong when the exact {what} "
                 "does not fit.")
    return text


def _top(text, sep):
    """The parts of the text between `sep` outside of brackets."""
    parts, depth, start, i = [], 0, 0, 0
    while i < len(text):
        depth += (text[i] == "(") - (text[i] == ")")
        if depth == 0 and text.startswith(sep, i):
            parts.append(text[start:i])
            start = i = i + len(sep)
            continue
        i += 1
    return parts + [text[start:]]


def _simple(part):
    """A name, a number, or a bracket without + - * ^."""
    if re.fullmatch(r"[\w.\x27]+", part):
        return True
    return part.startswith("(") and _closes(part) == len(part) - 1 and not re.search(r"[-+*^]", part)


def _closes(text):
    """Where the bracket that opens the text closes."""
    depth = 0
    for i, c in enumerate(text):
        depth += (c == "(") - (c == ")")
        if depth == 0:
            return i
    return -1


def _note(p):
    shown = p["text"] if len(p["text"]) <= 60 else p["text"][:57] + "..."
    head = f"NOTE  `{shown}` in {p['model']}, line {p['line']} of the author file. "
    given = p["input"] if len(p["input"]) <= 200 else p["input"][:197] + "..."
    if p.get("owner"):
        given += f" (input of {p['owner']}, which uses {p['model']})"
    if p["kind"] == "zero":
        answer, sign, word, side = p["facts"]
        never = answer == "false"
        return (f"NOTE  `{shown}` in {p['model']}, line {p['line']} of the author file, is {'never' if never else 'always'} true, "
                f"because `{sign}` reads words as unsigned numbers. This pass is about the model with that meaning."
                + _proposal(sign, word, side == "1", never))
    if p["kind"] == "skip":
        x, c = p["facts"]
        return (f"Not checked: `{shown}` in {p['model']}, line {p['line']} of the author file. This form is often a range test that wraps "
                f"on purpose. For `{x}` below {c} the difference wraps. Check that you mean this.")
    if p["kind"] == "floor":
        return (head + f"For some inputs the second number is larger, for example {given}. On natural numbers the "
                f"result is then 0, not {p['facts'][0]}, and this pass is about the model with that 0. "
                "Is that what you want?")
    if p["kind"] == "default":
        return (head + f"For some inputs there is no such element, for example {given}. The model then uses "
                f"{p['facts'][0]}, and this pass is about the model with that {p['facts'][0]}. Is that what you want?")
    if p["kind"] == "decide":
        words, exact, left, right = p["facts"]
        return (head + f"Input for which the {_what(p['text'])} wraps: {given}. "
                f"In the model and in the program the test is {words}. With exact numbers "
                f"it would compare {left} with {right} and be {exact}. {UNSIGNED}")
    number, word, bits, *step = p["facts"]
    if p["kind"] == "cut":
        return head + f"Input for which the number does not fit in {bits} bits: {given}. {number} becomes {word}."
    return (head + f"Input for which the {_what(p['text'])} wraps: {given}. "
            # In a loop, or after an earlier wrap, the number need not be that of the whole result (D4156).
            f"{'At one step the' if step else 'The exact'} number is {number}, in {bits} bits it becomes {word}. {UNSIGNED}")


def message(found):
    """The lines after PASS. Whatever `found` holds, this returns a text."""
    try:
        return _message(found)
    except Exception as exc:
        return _message(dict(ran=False, reason=type(exc).__name__))


def _message(found):
    if not found["ran"]:
        return (f"NOTE  The check for wrapping numbers did not run ({found['reason']}). "
                "The certificate does not depend on it.")
    loud = [p for p in found["places"] if not p["marked"] and p["kind"] != "skip"]
    skipped = [p for p in found["places"] if p["kind"] == "skip"]
    # A marked place stays visible, with its line. A test that changes its answer is named as such.
    quiet = dict.fromkeys(f"{p['model']} line {p['line']}" + " (a test changes its answer)" * (p["kind"] == "decide")
                          for p in found["places"] if p["marked"])
    lines, count = [], {}
    for p in loud:
        key = p["model"], p["kind"] in HINTS
        count[key] = count.get(key, 0) + 1
        if count[key] <= SHOWN:
            lines.append(_note(p))
    lines += [f"NOTE  {n - SHOWN} more {'hint' if hint else 'place'}{'s' * (n - SHOWN > 1)} in `{model}`. "
              'See "wraps" in result.json.' for (model, hint), n in count.items() if n > SHOWN]
    # Each range test that the check skips, at most SHOWN for each definition (NW-1, D3883).
    count = {}
    for p in skipped:
        count[p["model"]] = count.get(p["model"], 0) + 1
        if count[p["model"]] <= SHOWN:
            lines.append(_note(p))
    lines += [f"{n - SHOWN} more like this in result.json." for n in count.values() if n > SHOWN]
    wraps = [p for p in loud if p["kind"] not in HINTS]
    if wraps:
        # M5 (D3968, R3 last-words.md).
        lines.insert(0, "NOTE  Numbers wrap in the model. The pass promises the wrapped value. If the program also keeps "
                        "the upper part, as for a 128-bit product, this pass says nothing about that part.")
        # Under a hint, "this" would be read as the hint; the mark answers wraps only (R3 7123).
        lines.append("If the wrapping is meant, write `-- wraps on purpose` on the line, "
                     "or on the line of the def for all of it. "
                     + "This does not answer the other notes. " * any(p["kind"] in HINTS for p in loud)
                     + f"This search for wrapping tried only {found['inputs']} sample inputs for each model. "
                     "The check on wrapping does not report every case: for example, not `x + 9` close to the largest value. "
                     + SAMPLES + ".")
    if quiet:
        lines.append(f"NOTE  Marked by the author as `wraps on purpose`, with the line of the author file: {', '.join(quiet)}.")
    if not wraps:
        lines.append(f"No {'other ' * bool(quiet or skipped)}wrapping found in + - * ^, `sum` or `BitVec.ofNat`, "
                     f"of the kinds that this check looks for, on {found['inputs']} sample inputs for each model. "
                     + LIMIT + " It does not report every case: for example, not `x + 1` at the largest value or "
                     "`x + 9` close to it, not "
                     "`x - 100` for an unsigned `x` below 100, not a number that "
                     "`setWidth` cuts, and not bits lost by a shift. "
                     + SAMPLES + ", also those for which the model wraps.")
    if found.get("small"):
        lines.append(SMALL)
    return "\n".join(lines)
