# SPDX-License-Identifier: Apache-2.0
"""Open goals of the comparison in a small file of their own, so that the author can try a proof in seconds.

A proof there proves nothing about the program. Only a run of pass 2 does. The file is written from what Lean printed, and
Lean cannot always read its own output again. So it stays only if Lean has just read it without an error.
"""
import os
import re
import signal
import subprocess
from pathlib import Path

from . import struct_spec, wraps
from .typed_spec import _headers

FILE = "Goals-alone.lean"
SECONDS = 20
MOST = 5        # goals in the file
HEAD = """-- Open goals, each alone, to try a proof quickly. A proof here says nothing about the program: only a run of the tool does.
-- The rules for author files hold for this proof, too.
-- Replace a `sorry` by your proof and run this in the repository:  lake env lean FILE
"""
LIBRARY = "import CertiFFI.Card.Entry.CallSafety.Certify\nopen CertiFFI\n"
WORDS = ("{0} in the output folder has each open goal alone, with your definitions. Lean reads that file in seconds, so try a "
         "proof there first. Its third line says how. It says nothing about the program: only a run of the tool does.")
_UP = str.maketrans("⁰¹²³⁴⁵⁶⁷⁸⁹", "0123456789")


def goals(errors):
    """[(facts, statement)] of each goal that Lean lists as unsolved. A fact is (names, type)."""
    found, facts, line = [], [], None
    active = False
    for text in [*errors.splitlines(), "end"]:
        if text.startswith("  ") and active and line is not None:
            line.append(text)
            continue
        line = None
        if re.search(r"unsolved goals\s*$", text):
            active, facts = True, []
        elif active and text.startswith("⊢ "):
            line = [text[2:]]
            found.append((facts, line))
            facts = []
        elif active and (m := re.match(r"([^\s:][^:]*?) : (.*)", text)) and not re.match(r"error|warning|info", text):
            line = [m[2]]
            facts.append((m[1].split(), line))
        elif text and not text.startswith("case "):
            active = False
    return [([(names, "\n".join(kind)) for names, kind in facts], "\n".join(goal)) for facts, goal in found]


def example(facts, goal):
    """The goal as a statement of its own. Lean marks names that cannot be written with a dagger; they get a number."""
    whole = "\n".join([*(kind for _, kind in facts), goal])
    # Only a word that nothing else names may go. A condition always stays: without it a true goal can be false.
    def needed(name, kind):
        return ("✝" not in name or not re.fullmatch(r"BitVec \d+", kind) or
                re.search(rf"(?<![\w.]){re.escape(name)}(?![\w¹²³⁴-⁹⁰])", whole))
    kept = [([n for n in names if needed(n, kind)], kind) for names, kind in facts]
    given = "".join(f" ({' '.join(names)} : {kind})" for names, kind in kept if names)
    text = f"example{given} :\n    {goal} := by\n  sorry\n"
    return re.sub(r"✝([⁰¹²³⁴-⁹]*)", lambda m: f"_{int(m[1].translate(_UP) or 0) + 1}", text)


def _types(text):
    """The structs and records of the layout line as plain structures."""
    fields = {m[1]: [(f, _width(kind)) for f, kind in re.findall(r"(\w+)\s*:\s*([^@,\]]+?)\s*@", m[2])]
              for m in wraps._RECORD.finditer(_headers(text))}
    if struct_spec.declared(text):
        for s in struct_spec._structs(struct_spec._LAYOUT.search(struct_spec.header_text(text))["structs"]).values():
            fields[s.name] = [(f.name, f"BitVec {8 * f.size}" if f.count == 1 else f"Vector (BitVec {8 * f.size}) {f.count}")
                              for f in s.fields]
    return "".join(f"structure {name} where\n" + "".join(f"  {f} : {kind}\n" for f, kind in parts) + "\n"
                   for name, parts in fields.items())


def _width(kind):
    m = re.fullmatch(r"[UI](8|16|32|64)", kind)
    return f"BitVec {m[1]}" if m else kind


def definitions(text):
    """The author's file without the certify commands, with the types of the layout line in its place."""
    code = _headers(text)
    starts = [(m.start(), m[1]) for m in wraps._COMMAND.finditer(code)] + [(len(text), "")]
    start = text[:starts[0][0]]
    kept = "".join(_types(text) if word == "layout" else "" if word == "certify" else text[a:b]
                   for (a, word), (b, _) in zip(starts, starts[1:]))
    return (start + kept).strip() + "\n"


def _reads(lake, path):
    """Whether Lean reads the file without an error, in the time."""
    process = subprocess.Popen([*lake, "env", "lean", "-j1", "-M8192", str(path)], stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, start_new_session=True)
    try:
        said, _ = process.communicate(timeout=SECONDS)
    except BaseException as exc:
        os.killpg(process.pid, signal.SIGKILL)
        process.communicate()
        if isinstance(exc, subprocess.TimeoutExpired):
            return False
        raise
    return process.returncode == 0 and b"declaration uses `sorry`" in said


def write(out, errors, build):
    """The name of the file, or None. `build` is the command that built the author's part."""
    path = out / FILE
    try:
        found = goals((out / errors).read_text())[:MOST]
        if not found or any(":=" in kind for facts, _ in found for _, kind in facts):
            return None
        body = definitions((out / "input.lean").read_text()) + "\n" + "\n".join(example(*x) for x in found)
        for library in ("", LIBRARY):
            path.write_text(library + HEAD.replace("FILE", str(path.resolve())) + "\n" + body)
            if _reads(build[:build.index("build")], path.resolve()):
                return path.name
    except Exception:  # A help for the author must never cost a run its result.
        pass
    path.unlink(missing_ok=True)
    return None
