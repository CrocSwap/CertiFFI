# SPDX-License-Identifier: Apache-2.0
"""For the tests of the search form: does a generated text use a name that nobody states?

A name counts as known if the text states it before that line, if the same theorem or
definition binds it, if a module that the text imports declares it (read from the
sources), or if it stands in OUTSIDE, the list of names from Lean and from the packages,
or if it is the full new name of a fact that moved out of CertiFFI (docs/moved-names.tsv).
This reads text only. It does not see a wrong type, a wrong field after most local
names, or a name that is bound in another part of the same theorem.
"""
from functools import lru_cache
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[3]
NAME = r"[^\W\d][\w'!?₀-₉]*"
TOKEN = re.compile(rf"(?<![\w.'#`]){NAME}(?:\.(?:{NAME}|«[^»]*»))*")
DECLARE = re.compile(r"^[ \t]*(?:@\[[^\]]*\]\s*)*((?:(?:public|private|protected|noncomputable|meta|scoped|local|partial|unsafe|"
                     r"nonrec)\s+)*)(theorem|lemma|def|abbrev|structure|inductive|class|opaque|axiom|instance|"
                     rf"namespace|section|end|open|mutual)\b[ \t]*({NAME}(?:\.{NAME})*)?", re.M)
WORDS = frozenset("""
theorem lemma def abbrev structure where inductive namespace section end open variable set_option in public import module
expose noncomputable attribute local instance private by have let show from fun if then else match with at do using
exact refine rw simp only simpa omega decide rfl intro rintro obtain cases rcases change unfold constructor subst first
apply done fail clear suffices replace calc trivial congr ext repeat all_goals any_goals skip next case generalize
Prop Type Sort true false kernel and or not forall exists erw dsimp norm_num split native_decide nofun induction
exacts show_term termination_by decreasing_by infer_instance conv rename_i specialize left right assumption try
""".split())
# Names of Lean itself and of the packages under CertiFFI. A new one is added here by hand.
OUTSIDE = frozenset("""
AddSubImm.Fields AddSubImm.cin AddSubImm.opnd2 AddSubShift.Fields AddSubShift.result ArmFull.Functions.AddWithCarry
BitVec BitVec.add_assoc BitVec.add_zero BitVec.eq_of_toNat_eq BitVec.getLsbD BitVec.ofInt BitVec.ofNat BitVec.setWidth
BitVec.shiftLeft_zero BitVec.signExtend BitVec.sle BitVec.slt BitVec.zero_or Bool Bool.not_and Bool.not_not Bool.not_or
Conditional.CcmnImm.operands Conditional.CcmnReg.operands Conditional.CcmpImm.operands Conditional.CcmpReg.operands
Conditional.Csel.operands Conditional.Csinc.operands Conditional.Csinv.operands Conditional.Csneg.operands Eq IsaWitness.Forms.Impl.LdstKit.loadVal List List.findIdx?_eq_some_iff_findIdx_eq.mp
List.findIdx_le_length List.getElem_zip List.length_zip List.range LogicalImm.flags LogicalImm.masks LogicalShift.Orr.operands LogicalShift.result
MaskImmediate.Fields MoveWide.Fields Nat Nat.le_refl Nat.min_self Option Option.getD Option.getD_some Or.inl Or.inr
Sail.BitVec.castWidth Sail.BitVec.updateSubrange Sail.BitVec.zeroExtend State Translate.el0ReadByte? Vector
Vector.replicate Vector.setIfInBounds_eq_of_size_le absurd beq_iff_eq.mpr congrArg decide_eq_false decide_eq_true none seeReset some
""".split())


@lru_cache(None)
def moved():
    """The new names in docs/moved-names.tsv: they stand in IsaWitness or OSWitness, whose sources are not read here."""
    rows = (ROOT / "docs/moved-names.tsv").read_text(encoding="utf-8").splitlines()
    return frozenset(row.split("\t")[1] for row in rows if "\t" in row and not row.startswith("#"))


# The one local rule that certification.module writes. Its words are syntax, not names. Any other text is read as usual.
BOUNDS_RULE = "local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)"


def modules(rows, plan):
    """The texts for one function, in the order of their imports. The examples may be missing."""
    from . import certification, exit_fold, exit_witnesses, linked
    fn = linked._function("f", 0x80001000, [r.word for r in rows], ())
    texts = [certification._paths("N", "Demo", {"f": fn}, {"f": plan.program}, finish=True),
             certification.module(["N.Gen.Paths", *("CertiFFI.Card.Entry.CallSafety." + n for n in
                                                    ("LoopExit", "LoopExitValue", "ExitCertify"))],
                                  certification.section("N.Demo.f", exit_fold.emit_reduction(plan)))]
    try:
        body = exit_witnesses.emit(fn, plan, "N", "Demo")
    except ValueError:
        return texts
    parts = certification._witness_modules("N", "N.Author", body)
    return [*texts, parts["Cases"], parts["Witnesses"]]


def _plain(text):
    """Without comments and strings, with the same lines."""
    blank = lambda m: re.sub(r"[^\n]", " ", m[0])
    text = re.sub(r"/-.*?-/", blank, text, flags=re.S)
    text = re.sub(r'"(?:[^"\\\n]|\\.)*"', blank, text)
    return re.sub(r"--[^\n]*", blank, text)


def _declared(text):
    """(place, full name) of every public declaration. A star marks a type: a name after a dot must then be declared, too."""
    stack = []
    for m in DECLARE.finditer(text):
        kind, name = m[2], m[3]
        if kind in ("namespace", "section", "mutual"):
            stack.append(name if kind == "namespace" else None)
        elif kind == "end":
            if stack:
                stack.pop()
        elif kind != "open" and name and "private" not in m[1]:
            inside = [] if name.startswith("_root_.") else [n for n in stack if n]
            full = ".".join([*inside, name.removeprefix("_root_.")])
            yield m.start(3), full
            if kind in ("structure", "inductive", "class"):
                yield m.start(3), full + "*"


@lru_cache(None)
def _module(name):
    """The declarations and the public imports of one module of this repository."""
    path = ROOT / (name.replace(".", "/") + ".lean")
    if not path.is_file():
        return frozenset(), ()
    text = _plain(path.read_text())
    return (frozenset(n for _, n in _declared(text)),
            tuple(re.findall(r"^(?:public\s+)?import\s+(?:all\s+)?(CertiFFI\.\S+)", text, re.M)))


@lru_cache(None)
def library(imports):
    seen, todo, names = set(), list(imports), set()
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            here, more = _module(name)
            names |= here
            todo += more
    return frozenset(names)


def _bound(text):
    """Names that a theorem or definition binds itself."""
    out = set()
    for m in re.finditer(rf"\b(?:have|let|suffices|replace|generalize)\s+({NAME})\s*[:({{\[]", text):
        out.add(m[1])
    for m in re.finditer(r"(?:\b(?:fun|with)\b|[∀∃])([^\n]*?)(?:=>|,\s|:|;|\n|$)", text):
        out.update(re.findall(NAME, m[1]))
    for m in re.finditer(r"\b(?:intro|rintro|obtain)\b([^\n]*?)(?::|;|\n|$)", text):
        out.update(re.findall(NAME, m[1]))
    for m in re.finditer(rf"[(\[{{⦃]\s*((?:{NAME}\s+)+):(?!=)", text):
        out.update(m[1].split())
    # The fields of a structure, and of one given field by field.
    out.update(re.findall(rf"^  ({NAME}) :(?!=)", text, re.M))
    for m in re.finditer(rf"^\s+((?:{NAME}\s+)+):=", text, re.M):
        out.update(m[1].split())
    return out


def unstated(*texts, given=()):
    """The names that the modules, given in the order of their imports, use and nobody states.

    `given` holds the names that the author file states. The answer also says where each name stands.
    """
    before, missing, imports, fields, typed = set(given), {}, set(), {}, {}
    for text in texts:
        text = _plain(text)
        imports |= set(re.findall(r"^(?:public )?import (CertiFFI\.\S+)", text, re.M))
        known = library(tuple(sorted(imports)))
        starts = [m.start() for m in re.finditer(r"^(?=\S)", text, re.M)] + [len(text)]
        opened, spaces, shared = [], [], set()
        for a, b in zip(starts, starts[1:]):
            part = text[a:b]
            head = part.split(None, 1)[0]
            if head == "namespace":
                spaces.append(part.split()[1])
                continue
            if head in ("section", "@[expose]"):
                spaces.append("")
                continue
            if head == "end":
                if spaces:
                    spaces.pop()
                continue
            if head == "open":
                opened += [n.removeprefix("_root_.") for n in part.split()[1:]]
                continue
            if head in ("module", "public", "import", "set_option", "attribute") or part.strip() == BOUNDS_RULE:
                continue
            here = ".".join(filter(None, spaces)).split(".")
            roots = ["", *(".".join(here[:k + 1]) for k in range(len(here))), *opened]
            roots += [f"{r}.{o}" for r in roots[:len(here) + 1] if r for o in opened]
            bound = _bound(part)
            if head == "variable":
                shared |= bound
            stated = own = None
            for _, own in _declared(part):
                stated = own if f" _root_.{own}" in part.split("\n")[0] else ".".join(filter(None, [*here, own]))
                break
            typed |= {m[1]: fields[m[2]] | {n.split(".")[-1] for n in before if f".{m[2]}." in n}
                      for m in re.finditer(rf"\(({NAME}) : ({NAME})\b", part) if m[2] in fields}
            for m in TOKEN.finditer(part):
                name = m[0].removeprefix("_root_.")
                first, second = (name.split(".") + [""])[:2]
                if second and first in typed and second not in typed[first]:
                    missing.setdefault(name, part[:60].split("\n")[0])
                if name in WORDS or first in bound or first in shared or name == own or m[0] == f"_root_.{stated}":
                    continue
                if re.match(r"\s*:=", part[m.end():]) and part[:m.start()].rstrip()[-1:] == "(":
                    continue  # a named argument
                if name in OUTSIDE or name in moved() or name == "_":
                    continue
                steps = name.split(".")

                def stands(root, k):
                    full = ".".join(filter(None, [root, *steps[:k]]))
                    return any(full in names and (k == len(steps) or full + "*" not in names) for names in (known, before))
                if not any(stands(root, k) for k in range(len(steps), 0, -1) for root in roots):
                    missing.setdefault(name, part[:60].split("\n")[0])
            if stated:
                if head == "structure":
                    fields[own] = set(re.findall(rf"^  ({NAME}) :(?!=)", part, re.M))
                before |= {f"{stated}*", stated} if head in ("structure", "inductive", "class") else {stated}
    return missing
