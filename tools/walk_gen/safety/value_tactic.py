# SPDX-License-Identifier: Apache-2.0
"""Pass-1 proof of the pure value obligations of a loop with an author's invariant.

The author's functions are unfolded by their equations. Nothing here is trusted: Lean
checks the proof, and an obligation that stays open is left for the author to read.
"""
import re

from . import typed_spec as typed

NAME = rf"{typed._IDENT}(?:\.{typed._IDENT})*"
COMMAND = re.compile(rf"(?m)^[ \t]*(?:(?:noncomputable[ \t]+)?(def|abbrev)[ \t]+({NAME})"
                     rf"|(namespace|section|end)\b[ \t]*({NAME})?|(theorem|layout|certify|open)\b)")


def _binders(text):
    """Leading bracketed binders, and the rest."""
    i = 0
    while (m := re.compile(r"\s*[({]").match(text, i)):
        depth, j = 1, m.end()
        while depth and j < len(text):
            depth += (text[j] in "({") - (text[j] in ")}")
            j += 1
        i = j
    return text[:i].strip(), text[i:]


def definitions(source):
    """Author functions by qualified name, as (binders, rest). Type abbreviations are left out."""
    text = typed._headers(source)
    found = list(COMMAND.finditer(text))
    scopes, out = [], {}
    for m, after in zip(found, [*found[1:], None], strict=True):
        word, name, scope, label, _ = m.groups()
        if scope == "end":
            if scopes:
                scopes.pop()
        elif scope:
            scopes.append(label if scope == "namespace" else None)
        elif name:
            binders, rest = _binders(text[m.end():after.start() if after else len(text)])
            if word == "def" or binders:
                out[".".join([s for s in scopes if s] + [name])] = binders, rest.strip()
    return out


def _uses(text, names):
    """Definitions mentioned by full name, or by the last part inside a namespace."""
    words = set(re.findall(NAME, text))
    return [n for n in names if any(n == w or n.endswith("." + w) or w.startswith(n + ".") for w in words)]


def reachable(roots, defs):
    found, todo = [], _uses(roots, defs)
    while todo:
        n = todo.pop(0)
        if n not in found:
            found.append(n)
            todo += _uses(" ".join(defs[n]), defs)
    return found


def fuel(name, defs):
    """Recognize f x y := g x y (measure), where g recurses on a step bound given last."""
    binders, rest = defs[name]
    m = re.fullmatch(rf"(?s)(?::[^=]*)?:=\s*({NAME})\s+(.*?)\s*\(([^()]*)\)", rest)
    if not m or not binders or len(callee := _uses(m[1], defs)) != 1 or callee == [name]:
        return None
    g, = callee
    _, body = defs[g]
    if not re.match(r"(?s):.*?\bNat\s*→\s*[^|]*\|\s*0\s*=>.*\|\s*\w+\s*\+\s*1\s*=>", body):
        return None
    if not re.fullmatch(rf"(?:{typed._IDENT}\s*)+", m[2]):
        return None
    args = " ".join(m[2].split())
    bound = " ".join(m[3].split())
    names = " ".join(re.findall(rf"({typed._IDENT}(?:\s+{typed._IDENT})*)\s*:", binders))
    return g, args, bound, " ".join(binders.split()), names


def _fuel_steps(name, defs, all_names):
    """More steps than the measure do not change the result, so f unfolds like a direct recursion."""
    g, args, bound, binders, names = fuel(name, defs)
    others = ", ".join(n for n in all_names if n != name)
    # Lean reads one tactic per line, so all four must start in the same column.
    return f"""(
          have enough : ∀ (fuelN fuelM : Nat) {binders}, {bound} ≤ fuelN → {bound} ≤ fuelM →
              {g} {args} fuelN = {g} {args} fuelM := by
            intro fuelN
            induction fuelN <;> intro fuelM <;> cases fuelM <;> grind [{g}]
          have fold : ∀ {binders} (fuelN : Nat), {bound} ≤ fuelN → {g} {args} fuelN = {name} {args} :=
            fun {names} fuelN h => enough fuelN ({bound}) {names} h (Nat.le_refl _)
          have unroll : ∀ {binders}, {name} {args} = {g} {args} ({bound} + 1) :=
            fun {names} => (fold {names} _ (Nat.le_succ _)).symm
          grind [{others}])"""


def tactic(source, interface, model, short=False):
    """The short form does not unfold recursive functions. It shows the author what is left to prove."""
    lines = ["rfl", "omega", f"(simp [{model}] <;> omega)"]
    defs = definitions(source)
    names = reachable(f"{model} {interface.invariant} {interface.measure}", defs)
    if names and not short:
        # Projections of the value tuple are reduced only inside an alternative. The goals an
        # author reads are those a pass-2 proof starts from.
        plain = "(try dsimp only at *); "
        lines += [f"({plain}omega)",
                  f"({plain}grind [{', '.join(names)}, BitVec.toInt_eq_toNat_cond])",
                  f"({plain}grind [{', '.join(n + '.eq_def' for n in names)}])"]
        lines += [_fuel_steps(n, defs, names).replace("(\n", "(\n          try dsimp only at *\n", 1)
                  for n in names if fuel(n, defs)]
    lines.append("skip")
    choices = "\n".join("        | " + line for line in lines)
    return ("\n    by\n      constructor\n      all_goals intros\n"
            f"      all_goals first\n{choices}\n")
