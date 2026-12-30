# SPDX-License-Identifier: Apache-2.0
"""Add small lemmas about the states to Paths.lean, for a proof that stops at a time limit.

    python3 -B -m tools.open_door.states --function NAME --out DIR

DIR is the folder that `paths` wrote to. At the end of DIR/OpenDoor/NAME/Paths.lean it adds, for each state of each path,
one lemma for the stack pointer, and one for memory, registers and flags where the step leaves them alone. The tactic
`flat_NAME` rewrites with all of them. Then Lean doesn't have to compare two whole states. Each function has its own tactic,
so that a proof can import the files of a callee. `check` lets the line with the tactic through as long as you leave this part as
it is. Run the command again after `paths`; twice is the same as once. It replaces
everything behind its own heading: write nothing below that line. A state in a form that it does not know is named and left
out. If Lean refuses a lemma, run `paths` again and go on without this command.

Lean checks every lemma. A mistake here can make a file fail or leave a lemma out. It can't prove anything wrong.
"""
import argparse
import pathlib
import re
import sys

from . import naming

MARK = "\n/-! ## Written by tools.open_door.states: the parts of each state. Write nothing below this line. -/\n"
OPENS = """open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
"""
PATH = re.compile(r"^namespace (path\d+)\n(.*?)\n^end \1$", re.S | re.M)
STATE = re.compile(r"^def (after\d+|out) (.*?) : StateSnap :=\s*(.*?)(?=\n\n|\ntheorem|\ndef|\Z)", re.S | re.M)
PART = {"sp": 1, "V": 3, "g": 0, "fl": 2}


def split(text):
    """The parts of `a, b, c` at the commas outside all brackets."""
    out, depth, cur = [], 0, ""
    for ch in text:
        depth += (ch in "([{⟨") - (ch in ")]}⟩")
        if ch == "," and depth == 0:
            out.append(cur.strip())
            cur = ""
        else:
            cur += ch
    return out + [cur.strip()]


PAIR = re.compile(r"ByteAccess\.savePair (\(after\d+ [^()]*\)|t) ⟨[\d, ]+⟩ (\(.*\))$", re.S)


def parts(rhs):
    """What a state says of its stack pointer, memory, registers and flags; None for a form that is not known."""
    if pair := PAIR.match(rhs):         # `stp x29, x30, [sp, #-32]!`: new memory and stack pointer, no flags, the registers as before
        return {"sp": pair[2], "g": f"{pair[1]}.g"}
    if rhs.startswith("(⟨") and rhs.endswith("⟩ : StateSnap)"):
        rhs = rhs[1:-len(" : StateSnap)")]
    if rhs.startswith("⟨") and rhs.endswith("⟩"):
        fields = split(rhs[1:-1])
        return {name: fields[i] for name, i in PART.items()} if len(fields) == 4 else None
    changed = re.match(r"\{ (\(after\d+ [^()]*\)|t) with (\w+) := .* \}$", rhs, re.S)
    if changed and (changed[2] not in PART or len(split(rhs[1:-1])) != 1):
        return None
    if not changed and not re.fullmatch(r"\(after\d+ [^()]*\)", rhs):
        return None
    before = changed[1] if changed else rhs
    return {name: f"{before}.{name}" for name in PART if not (changed and changed[2] == name)}


def lemmas(text):
    """The Lean text for all paths, the names in it by path, and the states left out."""
    body, names, left = [], {}, []
    for path in PATH.finditer(text):
        here = names.setdefault(path[1], [])
        body.append(f"namespace {path[1]}")
        for state in STATE.finditer(path[2]):
            name, binders, rhs = state[1], state[2], state[3].strip()
            found = parts(rhs)
            if found is None:
                left.append(f"{path[1]}.{name}")
                continue
            args = " ".join(re.findall(r"\((\w+) :", binders))
            # `rw`, not `dsimp only` or `rfl`: with those the kernel compares the two whole states first, and after a step that moves
            # the stack pointer it runs out of memory there.
            pair = ", ByteAccess.savePair" if PAIR.match(rhs) else ""
            for part, value in found.items():
                value = re.sub(r"^\(+(after\d+ [^()]*)\)+\.(\w+)$", r"(\1).\2", value).replace("(t).", "t.")
                # A new stack pointer is said, too. New registers, memory or flags are not.
                if part != "sp" and not re.fullmatch(r"(t|\(+after\d+ [^()]*\)+)\." + part, value):
                    continue
                body.append(f"theorem {name}_{part} {binders} : ({name} {args}).{part} = {value} := by rw [{name}{pair}]")
                here.append(f"{path[1]}.{name}_{part}")
        body.append(f"end {path[1]}")
    return body, names, left


def namespace(text):
    """The last namespace OpenDoor... in front of the first path, or None. The names of the lemmas and of the tactic come from it."""
    first = PATH.search(text)
    return (re.findall(r"^namespace (OpenDoor\.\S+)$", text[:first.start()], re.M)[-1:] or [None])[0] if first else None


def written(text):
    """The text behind the imports, the number of lemmas and the states left out."""
    body, names, left = lemmas(text)
    if not any(names.values()):
        raise SystemExit("ERROR: no path with a state in this file")
    space = namespace(text)
    if space is None:
        raise SystemExit("ERROR: no namespace OpenDoor... before the first path")
    groups = [[*some, "base31"] for some in names.values() if some]
    tactic = "; ".join("(try simp only [" + ", ".join(f"{space}.{n}" for n in some) + "])" for some in groups)
    # `public`: Paths.lean is a module. Without it the proof file can use neither the lemmas nor the tactic.
    return "\n".join(["@[expose] public noncomputable section", OPENS + "set_option linter.unusedVariables false", f"namespace {space}", *body,
                      "theorem base31 (g : Vector (BitVec 64) 31) (sp : BitVec 64) : baseOf g sp 31 = sp := rfl", f"end {space}",
                      "/-- Writes the parts of a state of a path as those of the state before the path. -/",
                      f'macro "flat_{space.split(".")[1]}" : tactic => `(tactic| ({tactic}))', "end", ""]), sum(map(len, names.values())), left


def flat_line(text, name):
    """The number of the line with the tactic `flat_NAME` in `text`, a whole Paths.lean, or None. For `check`, which refuses every other macro.
    Only if everything behind the heading is, letter by letter, what this command writes for the text in front of it, for the function `name`. So nothing
    but the names of its own lemmas can stand in the line, and nothing can stand behind it that adds to it."""
    head, mark, tail = text.partition(MARK)
    if not mark or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", name) or namespace(head) != f"OpenDoor.{name}.Steps.{name}":
        return None
    try:
        new, _, _ = written(head)
    except SystemExit:          # No state, so no lemma and no tactic.
        return None
    return (head + mark + new).count("\n") - 2 if tail == new else None


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--function", required=True)
    parser.add_argument("--out", required=True, type=pathlib.Path)
    opts = parser.parse_args(argv)
    if found := naming.SPELLED.fullmatch(opts.function):
        raise SystemExit(f"ERROR: states takes only your own name for the function, here: --function {found[1]}")
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", opts.function):
        raise SystemExit("ERROR: --function: letters, digits and _ only")
    file = opts.out / "OpenDoor" / opts.function / "Paths.lean"
    if not file.is_file():
        raise SystemExit(f"ERROR: missing: {file}. Run paths first")
    text = file.read_text(encoding="utf-8").split(MARK)[0]
    new, count, left = written(text)
    file.write_text(text + MARK + new, encoding="utf-8")
    print(f"{count} lemmas added to {file}")
    for name in left:
        print(f"left out, a form that this script does not know: {name}")


if __name__ == "__main__":
    sys.exit(main())
