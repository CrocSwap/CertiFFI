# SPDX-License-Identifier: Apache-2.0
"""Check one ELF against a user-supplied value model and ABI. See docs/MATRIX.md."""
import argparse
import fcntl
import shutil
import sys
import unicodedata
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
from textwrap import indent
import time

from . import (alone, call_graph, certification, differ, divide_value, elfwords, exit_spec, flags, hand, known_call,
               linked, map_spec, map_witnesses, record_spec, request_text, result_regs, sign_tests, step_limit,
               struct_spec, struct_text, struct_witnesses, table_spec, typed_spec, user_text, value_loop, value_tactic,
               value_trace, wraps, write_run, write_spec)
from . import interrupted as interrupts
from .loop_memory import EXTENDS_PRE
from .certification import form
from .compiled import STAGE as CHECKER, CheckerError, Compiled
from .compose import Gap
from .local_dispatch import witness_kinds
from ..encodings import require

# It imports Claim.lean.
CLAIM = "CertiFFI.Card.Entry.CallSafety.StepLimit"
# Acceptance needs it for the theorem on interrupted calls. It imports InterruptedClaim.lean.
INTERRUPTED_CLAIM = "CertiFFI.Card.Entry.InterruptedTwin"
ARRAY_CALLS = "CertiFFI.Card.Entry.CallSafety.ArrayCalls"    # Claim.ArrayCalls, in a module of its own.
BY_HAND = "The proof came from outside and was checked. The model was not judged.\n"
REPEATS = ("With a proof by hand almost any model can pass that agrees with the code, also one that only repeats the code. "
           "So read the model.\n")
NO_WRAPS = ("The check for wrapping numbers did not run. So this message has no notes on numbers that wrap in the model. "
            "Check yourself where they can wrap.\n")
CERTIFY = "CertiFFI.Card.Entry.CallSafety.Certify"
# The search header has a module of its own. Both declare syntax in the namespace above.
READERS = {"search": "CertiFFI.Card.Entry.CallSafety.ExitCertify", "struct": "CertiFFI.Card.Entry.CallSafety.StructCertify"}
ACCEPT = Path(__file__).with_name("accept.lean")


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def write_json(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


# Default-ignorable or blank characters that Unicode does not class as marks or controls.
BLANK = set("\u115f\u1160\u2800\u3164\uffa0")


def visible(text):
    """Refuse characters that a reader cannot see, or that alter how others are shown."""
    # The request keeps every character. The message shows such a one as its code. Only a single \r is refused there
    # too: Python reads it as the end of a line and Lean does not, so later lines would get a wrong number.
    top = request_text.height(text)
    for number, line in enumerate(re.split(r"\r?\n", text), 1):
        if number <= top:
            require("\r" not in line, f"author file line {number}: unusual invisible character U+000D")
            continue
        quoted = re.search(r"«(?:\d[^»]*|[^»]*[^\w.$»][^»]*)»", line)
        require(not quoted, f"author file line {number}: the name {quoted and quoted[0]} reads like an expression")
        for c in line:
            kind = unicodedata.category(c)
            require(c == " " or not (kind[0] in "CMZ" or c in BLANK),
                    f"author file line {number}: unusual invisible character U+{ord(c):04X}")


def without_underscore(names):
    """D4143: `_a` counts as `a`, unless the two stand side by side. The bare `_` stays."""
    bare = [n.lstrip("_") or n for n in names]
    return bare if len(set(bare)) == len(set(names)) else list(names)


def reordered(certify, parameters):
    """Names that the header and the model share, if they stand in another order. Else None. Given as they are written."""
    header = re.findall(r"\(([^\s():]+):", certify)
    a, b = without_underscore(header), without_underscore(parameters)
    both = {n for n in a if n in b and n != "_"}
    if [n for n in a if n in both] == [n for n in b if n in both]:
        return None
    return [w for w, n in zip(header, a) if n in both], [w for w, n in zip(parameters, b) if n in both]


def _arguments(certify):
    """The name, type and register of each argument of a certify line, and for each the type in one spelling."""
    header = [(ours, " ".join(t.split()), reg) for ours, t, reg in
              re.findall(r"\(([^\s():]+)\s*:\s*((?:\([^()]*\)|[^()@])*?)\s*@\s*(x\d+)", certify)]
    # `U` is `BitVec 64`, and two arrays can be swapped although only one of them is written to. Lean gives the line
    # without its spaces.
    widths = {name.replace(" ", ""): bits for name, bits in _WIDTHS.items()}

    def same(kind):
        array, word = re.fullmatch(r"((?:ro|rw)Array)?(.*)", re.sub(r"[\s()]", "", kind)).groups()
        return bool(array), widths.get(word) or (int(word[1:]) if re.fullmatch(r"[UI](?:8|16|32|64)", word) else word)
    return header, [same(t) for _, t, _ in header]


def _with_register(name, kind, register):
    """An array is named without its register."""
    return f"`{name}`" if "Array" in kind else f"`{name}` ({register.upper()})"


_ORDINALS = wraps.ORDINALS


def unnamed(model, certify, parameters):
    """N2: the model gives no names to two arguments of one type, so no other hint can find them exchanged. Else ""."""
    header, types = _arguments(certify)
    open_ = [i for i, (kind, name) in enumerate(zip(types, parameters)) if name == "_"]
    open_ = [i for i in open_ if sum(types[i] == types[j] for j in open_) > 1]
    if not open_:
        return ""
    said = ", its ".join(f"{_ORDINALS[i]} gets {_with_register(*header[i])}" for i in open_)
    said = said.replace(" gets", " argument gets", 1)
    first, *rest = said.split(", ", 1)
    return (f"NOTE  The tool cannot compare the names of the arguments with the certify line, because `{model}` takes "
            f"them by cases or gives them no names. Its {first} of the certify line{', ' + rest[0] if rest else ''}. "
            "Check that the model means them in this order.\n")


def exchanged(call):
    """N3: a call that gives variables to parameters which bear the names of one another. Else "".

    Only names that change places in a circle count, two or more. `beyond a c` for the parameters b, a gives no warning,
    although `a` goes to `b`: a recursion such as `gcd b (a % b)` moves its arguments on like this all the time."""
    ours, theirs = call["arguments"], call["parameters"]
    a, b = without_underscore(ours), without_underscore(theirs)
    # An unnamed parameter and an argument that is no variable take no part.
    place = {n: i for i, n in enumerate(b) if n not in ("", "_")}
    step = {i: place[n] for i, n in enumerate(a[:len(b)]) if n not in ("", "_") and n in place and place[n] != i and b[i] != "_"}

    def returns(start):
        i = start
        for _ in b:
            i = step.get(i)
            if i is None or i == start:
                return i == start
        return False
    pairs = [f"`{theirs[i]}` is your `{ours[i]}`" for i in range(min(len(a), len(b))) if returns(i)]
    if not pairs:
        return ""
    return (f"WARNING: in {call['in']}, line {call['line']} of the author file, you call `{call['text']}`, but "
            f"`{call['callee']}` names its arguments {', '.join(theirs)}, in this order. So inside `{call['callee']}`, "
            f"{', '.join(pairs[:-1])} and {pairs[-1]}. Check that you mean this. The warning does not change the result of "
            "the check.\n")


def rebound(found):
    """A `let` or a `fun` gives the name of an argument a new meaning, as in `let (a, b) := (b, a)`."""
    where, names = found["in"], [f"`{n}`" for n in found["names"]]
    line = f", line {found['line']} of the author file" if found.get("line") else ""
    listed = ", ".join(names[:-1]) + " and " + names[-1] if len(names) > 1 else names[0]
    if len(names) > 1:
        said = (f"gives the names {listed} new meanings. From there on they are not the arguments {listed} of `{where}`. Read the "
                "rest of the model with the new meanings.")
    else:
        said = (f"gives the name {listed} a new meaning. From there on {listed} is not the argument {listed} of `{where}`. Read the "
                "rest of the model with the new meaning.")
    return f"WARNING: in {where}{line}, a `let` or a `fun` {said} The warning does not change the result of the check.\n"


def name_hints(models, certify, parameters, calls, again):
    """The hints on names. None of them changes a verdict (D4045), and a failure of one leaves the others. The message says
    that a hint may be missing. `calls` or `again` is None if the checker gave none."""
    out = dict(renamed=[], unnamed=[], exchanged=[], rebound=[], names_failed=False)
    parts = lambda: zip(models, certify, parameters, strict=True)
    for key, lines in (
            # Row 23: only where the tool does not warn of another order already.
            ("renamed", lambda: [renamed(m, c, names) for m, c, names in parts() if not reordered(c, names)]),
            ("unnamed", lambda: [unnamed(m, c, names) for m, c, names in parts()]),
            ("exchanged", lambda: dict.fromkeys(exchanged(call) for call in calls)),
            ("rebound", lambda: [rebound(found) for found in again])):
        try:
            out[key] = [line for line in lines() if line]
        except Exception:
            out["names_failed"] = True
    return out


NAMES_FAILED = ("WARNING: The tool could not compare the names of the arguments. Compare the order of the arguments in the "
                "certify line, in the model and in every call yourself. This is a fault of the tool. Report it to the tool "
                "owner. The warning does not change the result of the check.\n")


def renamed(model, certify, parameters):
    """Row 23 (runtime-arch/d3552/pass-lines.md no. 4, R3 b779): the places where the certify line and the model use
    different names, only among arguments of a type that stands there at least twice. Else ""."""
    header, types = _arguments(certify)
    bare = zip(without_underscore([ours for ours, _, _ in header]), without_underscore(parameters))
    pairs = [(_with_register(*ours), theirs) for ours, kind, theirs, (a, b) in zip(header, types, parameters, bare)
             if a != b and theirs != "_" and types.count(kind) > 1]
    if not pairs:
        return ""
    said = ", ".join(f"{ours} is `{theirs}`" for ours, theirs in pairs)
    return (f"The certify line and `{model}` use different names: {said}. The tool goes by their order, not by their "
            f"names. Check that {'they mean' if len(pairs) == 1 else 'each pair means'} the same.\n")


def other_result(text, certify):
    """What a C caller gets wrong about a certify line, as Lean read it, whose result is not in x0. Else None."""
    line = re.sub(r"\s+", "", certify)
    # A name cannot hold a bracket, so this is the return clause and not an argument.
    found = re.search(r"\)returns(?:[^@()]*@)?(x\d+)", line)
    if not found or found[1] == "x0":
        return None
    symbol = re.match(r"certify([^(]*)", line)[1]
    start = re.search(rf"\bcertify\s+{re.escape(symbol)}(?=[\s(])", typed_spec._headers(text)).start()
    # C returns 16 bytes in x0 and x1.
    rule = ("of up to 8 bytes in x0. Only a result of 16 bytes also uses x1" if found[1] == "x1" else
            "in x0, so a C caller does not see this value")
    return (f"author file line {text.count(chr(10), 0, start) + 1}: The certify line reads the result from {found[1]}. "
            f"A C function returns a number or an address {rule}")


SHOWN = 60  # Lines of the author file in the pass message. The result file has all of them.


# R3 17a8 (2): the model under PASS was judged by nobody.
UNJUDGED = "The tool does not check that this model is what was asked for. Compare the two yourself.\n"


PROOF = ("This pass rests on a proof in the author file. This proof has {lines}. Lean has checked it. It adds no "
         "assumption to those that every pass has.\n")
PROOFS = ("This pass rests on proofs in the author file. Together they have {lines}. Lean has checked them. They add no "
          "assumption to those that every pass has.\n")


def proof_size(source, proofs, theorems):
    """The lines of the author's `theorem` declarations and behind each `by`, without empty lines and comments.

    `source` is the text that Lean read. The spans are its bytes, from accept.lean. `theorems` has the certify lines, too."""
    raw, masked = source.encode(), typed_spec._headers(source)
    def count(start, stop):
        a, b = len(raw[:start].decode()), len(raw[:stop].decode())
        return {source.count("\n", 0, a) + i for i, line in enumerate(masked[a:b].split("\n")) if line.strip()}
    own = [t for t in theorems if not any(t[0] <= p[0] < t[1] for p in proofs)]
    lines = set()
    for start, stop in own:
        lines |= count(start, stop)
    for start, stop in proofs:
        lines |= count(start + 2 * (raw[start:start + 2] == b"by"), stop)
    return dict(lines=len(lines), theorems=len(own))


def rests(report):
    """One line after pass 2. In pass 1 the tool makes the proof, and lemmas of the author have no part in it."""
    if report.get("attempt") != 2 or "proof_size" not in report:
        return ""
    n, theorems = report["proof_size"]["lines"], report["proof_size"]["theorems"]
    lines = f"{n} line{'s' * (n != 1)}"
    text = PROOFS if len(report.get("proofs", ())) > 1 else PROOF    # One proof for each certify line.
    return text.format(lines=f"{lines}, counting the `theorem` declarations and what follows `by`" if theorems else f"{lines} after `by`")


def shown(parts, asked):
    """The declarations that a pass speaks about, for the reader to check. `accept.lean` took them from the
    author file as it was compiled, and Lean's print from the compiled definitions. `asked` is the line on the
    request that follows the model (asked_line)."""
    definitions = {d["name"]: d for p in parts for d in p["definitions"]}
    layouts = dict.fromkeys(p["layout"] for p in parts if p["layout"])
    # A definition inside a namespace gets its full name in front.
    texts = [*layouts, *(d["text"] if d["name"] == d["written"] else f"{d['name']}:\n{d['text']}"
                         for d in definitions.values()), *(p["certify"] for p in parts)]
    text = ("YOUR CLAIM AND YOUR MODEL, as they stand in the author file, without the comments before and after each "
            "definition (a `/-- -/` comment stays):\n")
    if sum(t.count("\n") + 1 for t in texts) > SHOWN:
        model = [p["certify"].split()[-1] for p in parts]
        text += ((f"Model: {model[0]}" if len(model) == 1 else f"Models in the same order: {', '.join(model)}")
                 + ", as defined in the author file.\n")
        text += ("    " + ", ".join(definitions) + "\n" + asked + "WARNING: The text is longer than " + str(SHOWN) + " lines, so it is not "
                 "shown here. Read it in result.json under \"shown\" before you rely on this pass.\n")
    else:
        text += indent("\n".join(texts), "    ") + "\n"
        prints = [f"{n} := {d['printed']}" for n, d in definitions.items() if d["printed"]]
        if prints:
            text += "How Lean reads your definitions, with all brackets:\n" + indent("\n".join(prints), "    ") + "\n"
        # Row 67 (R3's words): Lean's print of a `where` helper is not shown.
        for h in dict.fromkeys(h for d in definitions.values() for h in d.get("helpers", ())):
            text += f"The helper `{h}` is shown only as you wrote it, not with the brackets as Lean reads them.\n"
        text += asked
    model = [p["certify"].split()[-1] for p in parts]
    compiled = [f"`{n}`" for n, d in definitions.items() if not d["printed"] and not d["type"]]
    if compiled:
        names = ", ".join(compiled[:-1]) + " and " * (len(compiled) > 1) + compiled[-1]
        text += (f"WARNING: for {names} you see only your own text, not how Lean reads it, because Lean rewrites a match "
                 f"or a recursion. This is a limit of the tool, not a fault found in {names}. Check the brackets in your "
                 "text yourself.\n")
    return text


def shown_warnings(parts):
    """The warnings about the names and arguments of the shown text. They stand above the request and the claim
    (R3 1bf7, notes.md)."""
    model = [p["certify"].split()[-1] for p in parts]
    # A character or a text in quotes is no name (row 17).
    kinds = {l: "text" if l.startswith(("`\x27", "`\"")) else "name" for p in parts for l in p["letters"]}
    text = "".join(f"WARNING: The {kind} {letter}. It may look like another letter. Check that you mean this {kind}.\n"
                   for letter, kind in kinds.items())
    for m, p in zip(model, parts):
        # `#2` is the second argument, which has no name in the model.
        named = [a for a in p["unused"] if not a.startswith("#")]
        if named:
            text += (f"WARNING: `{m}` never uses its argument{'s' if len(named) > 1 else ''} "
                     f"{', '.join(f'`{a}`' for a in named)}. Check that this is what you mean.\n")
        places = [_ORDINALS[int(a[1:]) - 1] for a in p["unused"] if a.startswith("#")]
        if places:
            text += (f"WARNING: `{m}` never uses its {' and '.join([', '.join(places[:-1]), places[-1]][len(places) < 2:])} "
                     f"argument{'s' if len(places) > 1 else ''}. Check that this is what you mean.\n")
    return text


def vector(reason):
    """A word that no form can decode is often a vector instruction. The class is in bits 25 to 28.

    Other frequent ones are LDRSB, LDRSH and LDRSW that move the pointer before they read.
    The post-index form decodes, so only the pre-index form reaches this test.
    """
    word = re.search(r"walker form at \S+ (0x[0-9a-f]{8})$", reason)
    bits = int(word[1], 16) if word else 0
    # Bits 11:10 = 11 is the pre-index form. LDRSW (size 2) with bit 22 set is unallocated.
    if bits & 0x3FA00C00 == 0x38800C00 and bits >> 30 != 3 and not (bits >> 30 == 2 and bits >> 22 & 1):
        return f". This instruction {EXTENDS_PRE}"
    if bits & 0x0C000000 != 0x0C000000:
        return ""
    return f". {flags.VECTOR}"


def narrow_count(text, words):
    """If the code first reads the declared count register as 32 bits, say so. The C type was too small."""
    bounds = re.findall(r"\blength\s+x([0-9]+)", typed_spec._headers(text))
    if len(set(bounds)) != 1:
        return ""
    r = int(bounds[0])
    for w in words:
        rn, rm = w >> 5 & 31, w >> 16 & 31
        if w & 0x7E000000 == 0x34000000:  # CBZ and CBNZ
            read = w & 31 == r
        elif w & 0x1C000000 == 0x10000000:  # Immediate operand. ADR and wide moves read no register.
            read = rn == r and w & 0x1F000000 != 0x10000000 and w & 0x1F800000 != 0x12800000
        else:
            read = w & 0x0E000000 == 0x0A000000 and r in (rn, rm)
        if not read:
            continue
        extended = w & 0x1F200000 == 0x0B200000 and rm == r and w >> 13 & 3 == 2  # UXTW or SXTW
        if w >> 31 and not extended:
            return ""
        return (f"The count in x{r} seems to be read as 32 bits, but length x{r} means all 64 bits. "
                "Use size_t for the count.")
    return ""


def and_then(reason, more):
    """One more sentence behind a reason. Most reasons have no full stop at their end, some have one."""
    if not more:
        return reason
    reason = reason.rstrip()
    return f"{reason}{'' if reason.endswith(('.', '!', '?')) else '.'} {more}"


def preamble(ns, *, budget=False):
    """Lines before the author's text. The budget matches that of the generated modules.

    accept.lean allows these lines only.
    """
    return (f"import {ns}.Gen.Image\nopen CertiFFI {ns}\n"
            f"open scoped {CERTIFY}\n" + "set_option maxHeartbeats 2000000\n" * budget)


def declared_shape(abi):
    """The declared interface, for the checker to state on its own.

    Lists are constructor applications of Certify, or typed lists. Nothing here
    comes from the generated modules.
    """
    if isinstance(abi, (value_loop.ValueInterface, table_spec.Interface)):
        return abi.shape()
    if isinstance(abi, record_spec.RecordInterface):
        fields = [["RecordField.mk", name, ty, off]
                  for (name, ty), (off, _) in zip(abi.labels, abi.fields, strict=True)]
        return ["RecordShape.mk", abi.input, abi.length, abi.selector, abi.result, 0,
                abi.stride, abi.row, ["list", "RecordField", *fields]]
    if isinstance(abi, exit_spec.Search):
        return abi.declared
    if isinstance(abi, (map_spec.Map, struct_spec.StructInterface)):
        return abi.terms
    if isinstance(abi, write_spec.Overlap32):
        bound = ["Bound.length", abi.length]
        args = [["Arg.rw", 32, abi.target, bound], ["Arg.ro", 32, abi.argument, bound]]
        result, relation = ["Result.void"], ["Relation.overlap", 0, 1]
    elif isinstance(abi, write_spec.Fixed32):
        args = [["Arg.rw", 32, abi.target, ["Bound.fixed", 4]]]
        result, relation = ["Result.void"], ["Relation.single"]
    elif abi.parameters:
        return ["WordArrayShape.mk", abi.input, abi.length,
                ["list", "Nat", *abi.parameters], abi.result, abi.frame]
    elif abi.extra_inputs:
        return ["MultiShape.mk", ["list", "Nat", *abi.inputs], abi.result, abi.frame]
    else:
        bound = ["none"] if abi.length is None else ["some", abi.length]
        return ["BoundShape.mk", abi.end, abi.input, bound, abi.result, abi.frame]
    return ["WriteShape.mk", ["list", "Arg", *args], result, relation, 0]


COMPARE = "CertiFFI.Card.Entry.CallSafety.CompareValue"
# Rules that state a goal over plain values before any case split.
PLAIN = (f"{COMPARE}.lowWord, {COMPARE}.lowValue, {COMPARE}.lowExtend, {COMPARE}.lowSub, "
         "apply_ite (BitVec.setWidth 32), BitVec.setWidth_add _ _ (by decide : 32 ≤ 64), "
         "BitVec.setWidth_and, BitVec.setWidth_or, BitVec.setWidth_xor, "
         "BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq")
# Bytes and halfwords arrive in wider registers and are masked or extended.
NARROW = ", ".join([*(f"{COMPARE}.{name} (w := {w}) (by decide)" for name in ("maskByte", "maskHalf") for w in (32, 64)),
                    *(f"{COMPARE}.lowPart {n} (by decide : {n} ≤ 64)" for n in (8, 16)),
                    *(f"BitVec.setWidth_setWidth_of_le _ (by decide : {n} ≤ {w})"
                      for n in (8, 16) for w in (32, 64))])
BRANCH = "CertiFFI.Card.Entry.CallSafety.BranchValue"
# A constant word indexed by a value lists the values whose bit is set. UBFX is a shifted mask.
LITERALS = ("BitVec.reduceToNat, BitVec.reduceSetWidth, Nat.reduceLog2, Nat.reducePow, Nat.reduceSub, "
            "Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte")
BITS = (f"BitVec.ofNat_eq_ofNat, {BRANCH}.shiftedOne, {BRANCH}.shiftedMask, "
        f"{BRANCH}.listBits, {BRANCH}.fieldValue, Nat.zero_testBit, {LITERALS}, "
        "not_false_eq_true, Bool.false_eq_true, or_false, ne_eq, Decidable.not_not")
# The first two join a constant that MOVZ and MOVK build in two steps.
CONDITIONS = ("Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', "
              f"{COMPARE}.oneBit, {COMPARE}.signFill, BitVec.slt_eq_decide, BitVec.sle_eq_decide, "
              "BitVec.toInt_signExtend_of_le, -BitVec.toInt_add, -BitVec.toInt_sub")
# The unsigned values determine the signed ones, also for a sum that wraps.
RANGES = ("BitVec.reduceXOr, BitVec.reduceAnd, BitVec.reduceOr, BitVec.saddOverflow, BitVec.ssubOverflow, Bool.or_eq_true, decide_eq_true_eq, "
          "BitVec.toInt_add, BitVec.toInt_sub, BitVec.toInt_neg, "
          "BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64)")
SIGNED = ("Int.bmod_def, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofInt, ← BitVec.toNat_inj")
# Single bits and low masks are remainders.
SINGLE = (f"{BRANCH}.maskValue, {BRANCH}.getBit, BitVec.msb_eq_decide, decide_eq_true_eq, BitVec.toNat_add, "
          "BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_umod, BitVec.toNat_ushiftRight, "
          f"Nat.shiftRight_eq_div_pow, Nat.div_one, Nat.mul_one, {LITERALS}")
# EON computes `x ^^^ ~~~y`. Authors and compilers also write `~~~(x ^^^ y)`, which linear arithmetic does not relate to it.
NOT_XOR = "(simp only [← BitVec.not_xor_right, ← BitVec.not_xor_left, BitVec.xor_comm]; done)"
# Close an equation between conditional values. Every case is linear arithmetic.
# No full `rfl` here: with a large constant, as in (a + 65535) / 65536, it can reach the limit of the recursion depth.
# `first` does not catch that error, so nothing after it would run. FULL has the full `rfl` and comes after all others.
CASES = (f"first | with_reducible rfl | grind only | {NOT_XOR} | ((repeat' split) <;> first | with_reducible rfl | bv_omega | "
         f"((try simp only [{RANGES}] at *); simp only [{SIGNED}] at *; bv_omega))")
# The same for block proofs, which also test single bits.
BLOCK_CASES = (f"first | with_reducible rfl | grind only | {NOT_XOR} | ((repeat' split) <;> first | with_reducible rfl | bv_omega | "
               f"((try simp only [{RANGES}] at *); simp only [{SIGNED}, {SINGLE}] at *; bv_omega))")
# The full `rfl`, for a helper that no rule can name, such as one after `where`. Only before the attempt that shows the goal.
FULL = "((repeat' split) <;> first | with_reducible rfl | bv_omega | rfl)"
# For a goal that broad simp has shortened, before FULL. `decide` is for a goal of numbers alone; it fails at once if a variable is left.
SHORTENED = "first | with_reducible rfl | grind only | decide"
# `x == a || x == b` is compiled to one masked comparison if a and b differ in one bit. The first
# rewrite fails if there is no such mask, so other goals cost little here.
ONE_BIT = ("(have oneOff : ∀ {w : Nat} (m k c : BitVec w), (~~~k).toNat = 2 ^ (~~~k).toNat.log2 → "
           "((m &&& k = c) = (c &&& ~~~k = 0#w ∧ (m = c ∨ m = c ||| ~~~k))) := "
           "(by intro w m k c h; "
           "have low : (~~~k).toNat.log2 < w := "
           "(Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (h ▸ (~~~k).isLt); "
           "obtain ⟨n, h, low⟩ : ∃ n, (~~~k).toNat = 2 ^ n ∧ n < w := ⟨_, h, low⟩; "
           "have e : ~~~k = BitVec.twoPow w n := (by apply BitVec.eq_of_toNat_eq; "
           "rw [h, BitVec.toNat_twoPow, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) low)]); "
           "have bits : ∀ i, i < w → k.getLsbD i = !decide (n = i) := (by intro i hi; "
           "have t := congrArg (fun z => z.getLsbD i) e; "
           "simp only [BitVec.getLsbD_not, BitVec.getLsbD_twoPow, low, hi, decide_true, Bool.true_and] at t; "
           "rw [← t, Bool.not_not]); "
           "apply propext; simp only [BitVec.eq_of_getLsbD_eq_iff, BitVec.getLsbD_and, BitVec.getLsbD_or, "
           "BitVec.getLsbD_not]; grind); "
           "simp (disch := decide +kernel) only [oneOff]; "
           "(try simp only [BitVec.reduceNot, BitVec.reduceAnd, BitVec.reduceOr, BitVec.reduceEq, "
           "true_and, false_and, or_assoc]))")
# Packed bit fields. A shift moves inside a mask, then both sides are compared one bit at a time. A sum or a product
# is a name here. The first bit that differs ends the attempt, so other goals cost little. It is the first attempt, since
# the others can use up the budget on such a goal.
PACKED = ("BitVec.ushiftRight_and_distrib, BitVec.shiftLeft_and_distrib, BitVec.reduceUShiftRight, BitVec.reduceHShiftRight, "
          "BitVec.reduceShiftLeft, BitVec.reduceHShiftLeft, BitVec.reduceAnd, BitVec.reduceOr, BitVec.ofNat_eq_ofNat, "
          "BitVec.natCast_eq_ofNat, List.getElem?_eq_getElem, Option.getD_some")
# Bytes that the machine puts side by side (rev, rev16). Lean writes their width as a sum such as 8 + 8, so its own rules for
# the bits of a joined value do not fit. As shifts joined by `|||` they do.
JOINED = ("(have joinedBits : ∀ {n m : Nat} (x : BitVec n) (y : BitVec m), @HAppend.hAppend (BitVec n) "
          "(BitVec m) (BitVec (n + m)) _ x y = (BitVec.setWidth (n + m) x <<< m ||| BitVec.setWidth (n + m) "
          "y : BitVec (n + m)) := by (intro n m x y; apply BitVec.eq_of_getLsbD_eq; intro i hi; rw "
          "[BitVec.getLsbD_append]; simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, "
          "BitVec.getLsbD_setWidth]; rcases Nat.lt_or_ge i m with h | h <;> first | (simp [h, hi]; done) | "
          "(simp [Nat.not_lt.mpr h, hi, BitVec.getLsbD_of_ge y i h]; intro _; omega))); ")
# REV has a name of its own in the library. As joined bytes it is read like rev16. `certification` imports the two
# lemmas for a program with a REV. Without it the names are unknown, and `try` leaves the goal as it was.
_REV, _LOOP = "CertiFFI.Card.Entry.CallSafety.Scalar.reverseValue", "CertiFFI.Card.Entry.CallSafety.StoreLoop"
REVERSED = (f"(try simp only [(show ∀ v : BitVec 64, {_REV} false v = BitVec.setWidth 64 ({_LOOP}.reverse32 (BitVec.setWidth 32 v)) "
            f"from fun v => (BitVec.setWidth_eq _).symm.trans ({_LOOP}.Low.rev32 (Nat.le_refl 64) rfl)), "
            f"(show ∀ v : BitVec 64, {_REV} true v = {_LOOP}.reverse64 v from fun v => (BitVec.setWidth_eq _).symm.trans "
            f"(({_LOOP}.Low.rev64 (BitVec.setWidth_eq v)).trans (BitVec.setWidth_eq _))), {_LOOP}.reverse32, {_LOOP}.reverse64]); ")
BITWISE = ("first | done | (apply BitVec.eq_of_getLsbD_eq; intro i hi; "
           "(repeat (first | (exfalso; omega) | (rcases i with _ | i; · (simp [BitVec.getLsbD_rotateRight, "
           "BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]; done)))); done)")
# Turn every comparison the same way round and name each intermediate value once. Equal values
# share a name, so two chains of conditional updates agree step by step, in any order of the
# steps, without following their combinations.
CHAIN = ("gt_iff_lt, ge_iff_le, ne_eq, ← BitVec.not_lt, ← Int.not_lt, ite_not, BitVec.ofNat_eq_ofNat, "
         f"BitVec.add_comm, {BRANCH}.subIf, {BRANCH}.addIf")


# Two words are equal if all their bits are. For goals that differ in how they pick, move or join bits: masks, shifts by
# a number, rotations, `++`, sign extension, byte reversal, products with a power of two, also inside a condition. Each
# bit becomes a statement about single bits of the arguments. The first one that does not hold ends the attempt.
# `first` does not catch a heartbeat limit, so `maxSteps` and the limits of grind keep the attempt below it.
def _reversed(bits, wide):
    """The bits of a REV: byte `k` of the result is byte `n - 1 - k` of the source. The library puts in one byte after the
    other, which `rfl` sees. `lane` says what one such step does to a bit, so the work does not grow with the number of bytes."""
    x, value, rule = "v" if bits == 64 else "(v.setWidth 32)", f"(0 : BitVec {bits})", "false"
    for at in range(0, bits, 8):
        to = bits - 8 - at
        value = f"(put {bits} {x} {at} {to} {value})"
        rule = f"if {to} ≤ i ∧ i < {to + 8} then v.getLsbD ({at} + (i - {to})) else {rule}"
    full = value if bits == 64 else f"{value}.setWidth 64"
    return (f"(have reversed{bits} : ∀ (v : BitVec 64) (i : Nat), "
            f"(CertiFFI.Card.Entry.CallSafety.Scalar.reverseValue {wide} v).getLsbD i = ({rule}) := (by intro v i; "
            f"rw [show CertiFFI.Card.Entry.CallSafety.Scalar.reverseValue {wide} v = {full} from rfl]; "
            f"simp only [BitVec.getLsbD_setWidth, lane, BitVec.getLsbD_zero]; grind)); ")


_PUT = ("(fun (n : Nat) (x : BitVec n) (a b : Nat) (y : BitVec n) => (~~~(((BitVec.allOnes 8).zeroExtend n) <<< b) &&& y) ||| "
        "(((x.extractLsb' a 8).zeroExtend n) <<< b))")
_LOG = "k.toNat = 2 ^ k.toNat.log2"
SAME_BITS = (
    f"((have lane : ∀ (n : Nat) (x : BitVec n) (a b : Nat) (y : BitVec n) (i : Nat), ({_PUT} n x a b y).getLsbD i = "
    "if b ≤ i ∧ i < b + 8 ∧ i < n then x.getLsbD (a + (i - b)) else y.getLsbD i := (by intro n x a b y i; "
    "simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, "
    "BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_allOnes, BitVec.getLsbD_extractLsb']; "
    "have := BitVec.getLsbD_of_ge y i; by_cases h : i < n <;> by_cases k : i < b <;> by_cases l : i - b < 8 <;> simp_all <;> grind)); "
    + (_reversed(32, "false") + _reversed(64, "true")).replace("put", _PUT) +
    f"(have times : ∀ {{w : Nat}} (x k : BitVec w), {_LOG} → x * k = x <<< k.toNat.log2 := (by intro w x k h; "
    "have e : k = BitVec.twoPow w k.toNat.log2 := (by apply BitVec.eq_of_toNat_eq; "
    "exact ((BitVec.toNat_twoPow ..).trans ((congrArg (· % 2 ^ w) h.symm).trans (Nat.mod_eq_of_lt k.isLt))).symm); "
    "exact (congrArg (x * ·) e).trans (BitVec.mul_twoPow_eq_shiftLeft ..))); "
    f"(have times' : ∀ {{w : Nat}} (x k : BitVec w), {_LOG} → k * x = x <<< k.toNat.log2 := "
    "fun x k h => (BitVec.mul_comm k x).trans (times x k h)); "
    "(have choice : ∀ {w : Nat} (c : Prop) [Decidable c] (a b : BitVec w) (i : Nat), (if c then a else b).getLsbD i = "
    "if c then a.getLsbD i else b.getLsbD i := (by intros; split <;> rfl)); "
    "(have joined : ∀ {n m : Nat} (x : BitVec n) (y : BitVec m) (i : Nat), BitVec.getLsbD (no_index (x ++ y)) i = "
    "if i < m then y.getLsbD i else x.getLsbD (i - m) := fun x y i => BitVec.getLsbD_append); "
    "(have decTrue : ∀ h : Decidable True, @decide True h = true := fun h => match h with | .isTrue _ => rfl | .isFalse n => (n trivial).elim); "
    "(have decFalse : ∀ h : Decidable False, @decide False h = false := fun h => match h with | .isFalse _ => rfl | .isTrue f => f.elim); "
    "(try simp (disch := decide +kernel) only [times, times']); "
    # First one equation for each bit. The rules below then only see bits with a fixed number, which they can compute.
    "(try simp only [BitVec.eq_of_getLsbD_eq_iff, Nat.forall_lt_succ_right, Nat.not_lt_zero, _root_.false_implies, "
    "_root_.implies_true, _root_.true_and]); "
    "simp (maxSteps := 200000) (disch := decide) only [reversed32, reversed64, choice, BitVec.eq_of_getLsbD_eq_iff, Nat.forall_lt_succ_right, "
    + ", ".join("BitVec.getLsbD_" + n for n in
                "or and xor not shiftLeft ushiftRight setWidth allOnes extractLsb' signExtend rotateRight rotateLeft sshiftRight "
                "reverse ofNat zero of_ge".split()) +
    ", joined, BitVec.getMsbD_eq_getLsbD, BitVec.zeroExtend_eq_setWidth, BitVec.msb_eq_getLsbD_last, ← BitVec.getLsbD_eq_getElem, "
    "Nat.testBit_eq_decide_div_mod_eq, BitVec.reduceToNat, Nat.reduceLog2, Nat.reducePow, Nat.reduceDiv, Nat.reduceMod, "
    "Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.not_lt_zero, _root_.false_implies, _root_.implies_true, decTrue, decFalse, "
    "decide_false, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_or, Bool.not_true, "
    "Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, _root_.and_true, _root_.true_and] "
    "<;> (repeat' apply And.intro) <;> first | rfl | grind only)")


# Compilers write a rotation to the left by n as one to the right by w - n. An author can also write a full turn or more.
_TURN = "show ∀ (w : Nat) (x : BitVec w) (n : Nat), {} from fun w x n h => by {}"
_SHIFTS = "intro c; rw [BitVec.rotateRight_def, Nat.mod_eq_of_lt (by omega : h < w), (by omega : w - h = n)]"
TURNED = "(try simp (disch := decide) only [" + ", ".join(f"({_TURN.format(rule, proof)})" for rule, proof in (
    ("0 < n % w ∧ 0 < w → x.rotateLeft n = x.rotateRight (w - n % w)",
     "rw [BitVec.rotateLeft_def, BitVec.rotateRight_def, Nat.mod_eq_of_lt (by omega : w - n % w < w), "
     "Nat.sub_sub_self (Nat.le_of_lt (Nat.mod_lt n h.2))]; exact BitVec.or_comm _ _"),
    ("n % w = 0 → x.rotateLeft n = x",
     "rw [BitVec.rotateLeft_def, h]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_of_ge x (w + i) (by omega)]"),
    ("w ≤ n → x.rotateRight n = x.rotateRight (n % w)", "rw [BitVec.rotateRight_def, BitVec.rotateRight_def, Nat.mod_mod]"),
    ("n = 0 → x.rotateRight n = x", "subst h; rw [BitVec.rotateRight_def, Nat.zero_mod]; simp"),
    # The same rotation, written with two shifts. Here h is the second number.
    ("∀ m : Nat, n + m = w ∧ 0 < n → x <<< n ||| x >>> m = x.rotateRight m", _SHIFTS + "; exact BitVec.or_comm _ _"),
    ("∀ m : Nat, n + m = w ∧ 0 < n → x >>> m ||| x <<< n = x.rotateRight m", _SHIFTS))) + ", Nat.reduceSub, Nat.reduceMod])"


def _rotates(text):
    return "rotate" in text or ("<<<" in text and ">>>" in text)


def _names(text, keyword):
    """Definitions in the author's file that are visible by their plain name."""
    masked = typed_spec._headers(text)
    if re.search(r"(?m)^\s*(?:namespace|section)\b", masked):
        return []
    return re.findall(rf"(?m)^\s*(?:noncomputable\s+)?{keyword}\s+([A-Za-z_][A-Za-z_0-9.]*)", masked)


def _helpers(text, model=None):
    """Definitions to unfold, with a model only those that it uses. A recursive one could be unfolded without end, so it
    stays closed."""
    parts = re.split(r"(?m)^(?=\s*(?:noncomputable\s+)?(?:def|abbrev|theorem|certify|layout|open)\b)", typed_spec._headers(text))
    reached = {m[1]: part[m.end():] for part in parts
              if (m := re.match(r"\s*(?:noncomputable\s+)?def\s+([A-Za-z_][A-Za-z_0-9.]*)", part))}
    reached = {n: {k for k in reached if re.search(rf"(?<![\w.]){re.escape(k)}(?!\w)", body)} for n, body in reached.items()}
    for _ in reached:
        reached = {n: used.union(*(reached[k] for k in used)) for n, used in reached.items()}
    return [n for n in _names(text, "def") if n not in reached.get(n, ()) and (model is None or n in reached.get(model, ()))]


def _say(text):
    """How a proof names a definition of the author. An argument of the certify line can have the same name. In the proof
    that name means the argument, so the definition gets its full name."""
    line = re.search(r"(?s)\bcertify\b.*?\bmodels\b", typed_spec._headers(text))
    shared = set(_names(text, "def")) & set(re.findall(r"\(\s*(\w+)\s*:", line[0] if line else ""))
    return lambda name: f"_root_.{name}" if name in shared else name


# Above this number of combinations of decisions a proof by cases takes minutes or does not finish.
SPLIT = 256


def _low(words, keep):
    """Name the low bits of each narrow argument. A pass-2 proof also keeps the equation."""
    return [(x, bits, f"(try generalize {f'low_{x} : ' * keep}BitVec.setWidth {bits} {x} = {x})") for x, bits in words.items()]


def _packs(text):
    """Whether the author's functions shift, and mask or join."""
    code = typed_spec._headers(text)
    return any(op in code for op in ("&&&", "|||")) and any(op in code for op in ("<<<", ">>>"))


def _joins(text):
    """Whether the author's functions put fields side by side with `++`."""
    return "++" in typed_spec._headers(text)


def _packed(names):
    """The steps for packed bit fields. names: the author's functions that are unfolded."""
    return f"{REVERSED}{JOINED}(try simp (disch := omega) only [{', '.join(names)}, joinedBits, {PACKED}]); {BITWISE}"


def _scalar_opened(fn, words):
    plain = PLAIN + (f", {NARROW}" if set(words.values()) & {8, 16} else "")
    return (f"unfold {fn}.scalarValue; (try unfold {fn}.branchTaken); (try unfold {fn}.onTaken); (try unfold {fn}.onFall); "
            f"(try simp only [{plain}])")


def _scalar_bits(fn, words, packed, products=False):
    """Bit by bit, a narrow argument keeps its link to the register. The code may read both."""
    # A product of the machine is read before anything rewrites its factors.
    value = f"unfold {fn}.scalarValue; "
    machine = f"(try simp (disch := decide +kernel) only [{divide_value.MACHINE}]); " if products else ""
    return f"({_scalar_opened(fn, words).replace(value, value + machine, 1)}; {_packed(packed)})"


def _scalar_start(fn, model, words, short=False, packed=(), products=False, rules=""):
    """Compare the values case by case, before broad simp can reorder them.

    A residual goal backtracks to the regular scalar tactic, which also prints it.
    The low bits of a register that holds a narrow argument get the name of that
    argument. The upper bits do not occur in a goal that can be proved.
    packed has the functions of an author who packs bit fields. products: the code may multiply. rules: for broad simp.
    """
    conditions = CONDITIONS + (f", {NARROW}" if set(words.values()) & {8, 16} else "")
    opened = _scalar_opened(fn, words)
    opened += "".join(f"; {name}" for _, _, name in _low(words, short))
    if short:
        return f"({opened}; "
    first = f"{opened}; (try simp [{model}, {conditions}])"
    bits = f"{_scalar_bits(fn, words, packed, products)} | " if packed else ""
    return (f"first | {bits}({first} <;> {CASES}) | ({first} <;> {ONE_BIT} <;> {CASES}) | ({opened}; simp [{rules}] <;> {SHORTENED}) "
            f"| ({first} <;> {FULL}) | ({opened}; ")


def _scalar(fn, model, words, rules, hidden, cases=1, *, helpers=(), types=(), fields="", bits="", short=False, turned=False):
    """Compare the values case by case, before broad simp can reorder them.

    The low bits of a register that holds a narrow argument get the name of that
    argument. The upper bits do not occur in a goal that can be proved. The last
    alternative always succeeds and leaves the goal that the author sees, without
    the names of the library in it. A failed grind reports a contradiction goal, so
    it backtracks to the simplified equality. Lean still checks closure. The short
    form only has the steps that lead to that goal. fields: rules for the fields of structs. bits: one more attempt, directly
    before the last one. It costs time only for goals that none of the attempts before it closes. turned: the author
    rotates, or shifts in both directions.
    """
    plain, conditions = PLAIN + ", " + BITS + fields, CONDITIONS + fields
    if words:
        plain += f", {BRANCH}.lowCount"
    if set(words.values()) & {8, 16}:
        plain += f", {NARROW}"
        conditions += f", {NARROW}"
    model = ", ".join([model, *helpers])
    named = "".join(f"; (try simp only [{BRANCH}.lowTest {bits} {x} _ (by decide), {LITERALS}])"
                    f"; {name}" for x, bits, name in _low(words, short))
    opened = f"unfold {fn}.scalarValue; (try simp only [{plain}]){named}"
    steps = f"unfold {fn}.scalarValue; simp (config := {{zeta := false}}) only [{model}, {CHAIN}, {PLAIN}{fields}]"
    # Equal values only share a name if their types are spelled alike.
    plainly = "".join(f"; (try unfold {ty})" for ty in types)
    chain = (f"{steps} <;> ((try skip){named}{plainly}; (try extract_lets); (try clear_value *); "
             "first | with_reducible rfl | (simp only [BitVec.add_comm, BitVec.mul_comm]; done))")
    if short:
        return f"({steps}{named})" if cases > SPLIT else f"({opened}; (try simp [{rules}]))"
    if cases > SPLIT:
        return f"first | ({chain}) | ({steps}{named})"
    return (f"first | ({chain}) | ({opened}; (try simp [{model}, {conditions}]) <;> "
            f"{BLOCK_CASES}) | ({opened}; simp [{rules}, {hidden}] <;> {SHORTENED}) "
            f"| ({opened}; (try simp [{model}, {conditions}]) <;> {ONE_BIT} <;> {BLOCK_CASES}) "
            # The last attempt, with the rotations turned. Bit by bit the same goal can take minutes.
            + (f"| ({opened}; (try simp [{rules}]) <;> ({TURNED} <;> first | with_reducible rfl | grind only); done) " if turned else "")
            # Without the names: bits of an argument and of its register are only equal if both are bits of the register.
            + (f"| (unfold {fn}.scalarValue; (try simp only [{plain}]); (try simp [{model}, {conditions}]) <;> {bits}) "
               if bits else "") +
            f"| ({opened}; (try simp [{model}, {conditions}]) <;> {FULL}) "
            f"| ({opened}; (try simp [{rules}]) <;> first | with_reducible rfl | grind only | rfl | skip)")


def _structs(text, fn, model, a, cases, short):
    """The comparison for a function that reads structs, once for each combination of pointers that are 0.

    The goal that stays open names the fields as the author does. Both sides hold their places until then.
    """
    scalar = "CertiFFI.Card.Entry.CallSafety.Scalar"
    hidden = ", ".join([*(f"{scalar}.{n}" for n in ("mask_low", "low_sub", "low_or", "low_const")),
                        "CertiFFI.Card.Walk.WordResult.low_widen"])
    # A part of a field is a shifted field, cut to its bits. Loaded parts are masked as bytes and halfwords.
    fields = f", {NARROW}, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero"
    # The machine multiplies 32-bit registers as integers. These rules must come before the integers are simplified,
    # and they give the product the width 32, which the machine writes as 31 - 0 + 1.
    low = "CertiFFI.Card.Entry.CallSafety.StoreLoop.Low"
    product = "ArmFull.Functions.integer_subrange (({}.toNat : Int) + (a.toNat : Int) * (b.toNat : Int)) 31 0"
    fields += (f", ↓(show ∀ a b : BitVec 32, BitVec.setWidth 64 ({product.format('(0#32)')}) = BitVec.setWidth 64 (a * b) "
               f"from fun a b => congrArg (BitVec.setWidth 64) ({low}.mul32 a b))"
               f", ↓(show ∀ a b c : BitVec 32, BitVec.setWidth 64 ({product.format('c')}) = BitVec.setWidth 64 (c + a * b) "
               f"from fun a b c => congrArg (BitVec.setWidth 64) ({low}.madd32 a b c))")
    say = _say(text)
    helpers = [*(say(n) for n in _helpers(text) if n != model), *struct_text.projections(a)]
    model = say(model)
    rules = ", ".join([model, *helpers, "BitVec.xor_comm", "BitVec.add_comm", "BitVec.mul_comm",
                       f"{scalar}.shiftFactor", "BitVec.or_comm", CONDITIONS])
    proof = _scalar(fn, model, {n.name: n.bits for n in a.numbers if n.bits < 64}, rules, hidden, cases,
                    helpers=helpers, types=_names(text, "abbrev"), fields=fields, bits=SAME_BITS, short=short,
                    turned=_rotates(typed_spec._headers(text)))
    split = [f"(rcases {p.name} with _ | {p.name})" for p in a.structs if p.null]
    named = "".join(f"; (try rw [show {place} = {name} from rfl])" for place, name in struct_text.places(a))
    return " <;> ".join([*split, f"(({proof}){named})"])


def _divided(fn, model, text, name, regular, closing, short=False):
    """The steps for a function that may divide by a constant, before the regular ones."""
    words = typed_spec.words(text, name)
    plain = f"{PLAIN}, {NARROW}" if set(words.values()) & {8, 16} else PLAIN
    model = ", ".join(map(_say(text), [model, *(n for n in _helpers(text) if n != model)]))
    hidden = not _names(text, "def")  # In a section or a namespace.
    if short:
        return f"({divide_value.steps(fn, model, plain, words, keep=True)})"
    return divide_value.tactic(fn, model, plain, words, regular, closing, hidden)


def interfaces_for(text, kind):
    if kind == "table":
        return table_spec.interfaces(text)
    if kind == "values":
        return value_loop.interfaces(text)
    if kind == "record":
        return record_spec.interfaces(text)
    if kind == "struct":
        return struct_spec.interfaces(text)
    if kind == "search":
        return exit_spec.interfaces(text)
    if kind:
        return write_spec.interfaces(text, kind)
    return typed_spec.interfaces(text, strict=True)


_DECLARATION = re.compile(r"(?ms)^[ \t]*certify\b.*?\bmodels\s+[A-Za-z_][A-Za-z_0-9.]*")


def declarations(text):
    """Return (view, end) for each certify line, in file order.

    A view is the file with every other certify header blanked out. Its positions
    and line numbers are those of the file, so one declaration can be read by the
    code for a single one. `end` is the position just after `models NAME`.
    """
    spans = [m.span() for m in _DECLARATION.finditer(typed_spec._headers(text))]
    if len(spans) < 2:
        return [(text, spans[0][1] if spans else len(text))]
    views = []
    for i, (_, end) in enumerate(spans):
        view = text
        for j, (a, b) in enumerate(spans):
            if j != i:
                view = view[:a] + re.sub(r"[^\r\n]", " ", view[a:b]) + view[b:]
        views.append((view, end))
    return views


def author(text, ns, attempt, cases=None, *, short=False, divided={}):
    """Render the file. With several declarations each one is read on its own.

    cases maps each function that is proved block by block to its combinations of decisions.
    Returns the source, the layout, the names in file order and whether any is an array.
    """
    views = declarations(text)
    if len(views) == 1:
        source, layout, name, arr = _author(text, ns, attempt, cases, short=short, divided=divided)
        return source, layout, (name,), arr
    visible(text)
    require(all(form(view) != "struct" for view, _ in views), "a file with a struct can have only one certify line")
    require(all(form(view) is None for view, _ in views),
            "several certify lines are supported for scalar functions and read-only reductions")
    masked = typed_spec._headers(text)
    if attempt == 2:
        # Look right after each header: in a view, the `by` of the next function could follow.
        missing = [typed_spec.declarations(view)[1][0] for view, end in views
                   if not re.match(r"\s+by\b", masked[end:])]
        require(not missing, _unproved(missing))
    names, arrays, pieces, at = [], [], [], 0
    budget = attempt == 1 and bool(cases)
    for view, end in views:
        require(attempt == 2 or not re.match(r"\s*by\b", masked[end:]), "pass 1 ends at models NAME without by")
        # In pass 1 a view must end at `models NAME`, as a file with one declaration does.
        shown = view[:end] if attempt == 1 else view
        source, layout, name, arr = _author(shown, ns, attempt, cases, short=short, divided=divided)
        require(name not in names, f"duplicate certification of {name}")
        names.append(name)
        arrays.append(arr)
        if attempt == 1:
            tactic = source[source.index(shown) + len(shown):]
            pieces.append(text[at:end])
            # Keep the line numbers of the text that follows.
            pieces.append(tactic if end == views[-1][1] else " " + " ".join(tactic.split("\n")).strip())
            at = end
    require(attempt == 2 or not masked[views[-1][1]:].strip(), "pass 1 ends at models NAME without by")
    typed_spec.interfaces(text, strict=True)
    return preamble(ns, budget=budget) + "".join(pieces) + text[at:], layout, tuple(names), any(arrays)


_PROVED = re.compile(r"\bmodels\s+[A-Za-z_][A-Za-z_0-9.]*\s+by\b")


def _unproved(names):
    return (f"pass 2 needs a proof for every function, also for one that passed in pass 1. "
            f"Without one: {', '.join(names)}. Write `models NAME by ...` on each certify line")


def _author(text, ns, attempt, cases=None, *, short=False, divided={}):
    """The author's file with its proof. Only a model that says `ult` or `ule` itself needs their rules, so no other proof changes."""
    source, layout, name, arr = _author_proof(text, ns, attempt, cases, short=short, divided=divided)
    if attempt == 1 and re.search(r"\bu(?:lt|le)\b", typed_spec._headers(text)):
        end = source.index(text) + len(text)
        source = source[:end] + source[end:].replace(CONDITIONS, f"{CONDITIONS}, BitVec.ult_eq_decide, BitVec.ule_eq_decide")
    return source, layout, name, arr


def _author_proof(text, ns, attempt, cases=None, *, short=False, divided={}):
    """Keep the author's text intact between imports and the pass-one tactic."""
    visible(text)
    kind = form(text)
    layout, interfaces = interfaces_for(text, kind)
    require(len(interfaces) == 1, "declare exactly one function")
    name, = interfaces
    arr = kind not in (None, "values") or interfaces[name].length is not None
    packs = _packs(text) and (not arr or kind == "table")
    joins = not packs and _joins(text) and (not arr or kind == "table")
    rendered = preamble(ns, budget=(kind in ("fixed", "values", "struct") or name in (cases or ())) and attempt == 1) + text
    masked = typed_spec._headers(text).rstrip()
    require(re.search(rf"(?m)^[ \t]*layout[ \t]+{re.escape(layout)}[ \t]+from[ \t]+"
                      rf"(?:{re.escape(ns)}\.)?image[ \t]+using[ \t]+AAPCS64[ \t]*(?:\r?$|(?=(?:record|struct)\b))", masked),
            f"expected layout {layout} from image using AAPCS64")
    if attempt == 1:
        match = re.search(r"\bmodels\s+([A-Za-z_][A-Za-z_0-9.]*)$", masked)
        require(match, "pass 1 ends at models NAME without by")
        if kind == "search":
            return rendered + exit_spec.tactic(interfaces[name], match[1]), layout, name, arr
        say = _say(text) if kind is None and not arr else str
        rules = say(match[1]) + ", List.foldl_append, BitVec.xor_comm, BitVec.add_comm, BitVec.mul_comm"
        if kind is None and interfaces[name].parameters:
            rules += ", List.count_append, List.count_cons, BitVec.ofNat_add"
        if kind == "values":
            rendered += value_tactic.tactic(text, interfaces[name], match[1], short)
            return rendered, layout, name, arr
        packed = [*map(say, [match[1], *(n for n in _helpers(text) if n != match[1])])] if packs or joins else ()
        if kind == "table":
            table = table_spec.TABLE
            # The two sides may still differ in brackets and order. A failed ac_rfl leaves the goal as it was, and
            # with_reducible keeps it from most computing with the numbers. It can still run into the heartbeat limit, which
            # `first` does not catch and `set_option` cannot change inside a proof. Then `show_goals` asks without it.
            last = "" if short else " <;> first | with_reducible ac_rfl | skip"
            tactic = (f"simp (disch := first | omega | (simp only [*]; first | "
                      f"exact {table}.mask_lt _ _ (by decide) | exact {table}.width_lt _ (by decide) "
                      f"| decide)) only [{layout}.{name}.tableValue, {match[1]}, List.getElem?_eq_getElem, "
                      f"Option.getD_some, dite_eq_left, {table}.low_index, BitVec.xor_comm]")
            # ac_rfl can use up the budget. It only helps if the author's functions have an operation that it can reorder.
            reorders = re.search(r"\|\|\||\^\^\^|&&&|\*|\+", typed_spec._headers(text).replace("++", ""))
            # An index that the load itself extends (UXTW, SXTW) is a number of 32 bits, widened and perhaps cut again.
            cut = any(a.bits < 64 for a in interfaces[name].scalars)
            narrow = "" if not cut else (f"({tactic}; simp (disch := decide) only [← BitVec.setWidth_eq_extractLsb', "
                                         "BitVec.setWidth_setWidth_of_le, BitVec.toNat_setWidth_of_le, BitVec.setWidth_eq]"
                                         f"{' <;> with_reducible ac_rfl' if reorders else ''}; done) | ")
            if joins and reorders and not short:
                rendered += f"\n    by first | (({tactic}{last}); done) | ({tactic}; {_packed(packed)}) | {narrow}({tactic}{last})\n"
            elif packed and not short:
                rendered += f"\n    by first | ({tactic}; done) | ({tactic}; {_packed(packed)}) | {narrow}({tactic}{last})\n"
            elif narrow and not short:
                first = f"({tactic}{last})" if reorders else tactic      # a goal that only ac_rfl closes costs what it did before
                rendered += f"\n    by first | ({first}; done) | {narrow}({tactic}{last})\n"
            else:
                rendered += f"\n    by {tactic}{last}\n"
            return rendered, layout, name, arr
        if kind == "struct":
            proof = _structs(text, f"{layout}.{name}", match[1], interfaces[name], (cases or {}).get(name, 1), short)
            return rendered + f"\n    by all_goals {proof}\n", layout, name, arr
        if kind == "overlap":
            store = "CertiFFI.Card.Entry.CallSafety.StoreLoop"
            rules += f", {store}.forward32, {store}.update32, {store}.load32"
        if kind == "fixed":
            rules += f", {layout}.{name}.FixedLoop.model, {layout}.{name}.FixedLoop.lane"
            rules += ", CertiFFI.Card.Walk.WordResult.low_widen"
            rules += f", {layout}.{name}.FixedLoop.rotateLeft32"
        if arr and kind is None and interfaces[name].calls:
            # No invariant here. The value is an `if` over the ways through the function, and the callees are models.
            fn = f"{layout}.{name}"
            ways = "; ".join(f"(try unfold {fn}.branchTaken{k or ''})" for k in range(4))
            rendered += (f"\n    by all_goals first | (unfold {fn}.scalarValue; {ways}; (try simp [{match[1]}, {PLAIN}, "
                         f"{CONDITIONS}]) <;> {CASES}) | (unfold {fn}.scalarValue; {ways}; (try simp [{match[1]}, {PLAIN}, "
                         f"{CONDITIONS}]) <;> {FULL}) | (unfold {fn}.scalarValue; {ways}; simp [{match[1]}])\n")
            return rendered, layout, name, arr
        start = "first | rfl | " if arr else ""
        if arr and kind is None:
            # Then the same with the author's helpers unfolded. Their full names cannot mean a definition of the library.
            # The last attempt below does without them, so an open goal shows a helper by its name.
            helpers = "".join(f"_root_.{n}, " for n in _helpers(text, match[1]) if n != match[1])
            for close in (CASES,) if short else (CASES, FULL):
                for more in ("", helpers) if helpers and not short else ("",):
                    start += (f"((try simp [{match[1]}, {more}List.foldl_append, List.count_append, "
                              f"List.count_cons, BitVec.ofNat_add, {PLAIN}, {CONDITIONS}]) "
                              f"<;> {close}) | ")
        if not arr and name in (cases or {}):
            scalar = "CertiFFI.Card.Entry.CallSafety.Scalar"
            hidden = ", ".join([*(f"{scalar}.{lemma}" for lemma in ("mask_low", "low_sub", "low_or", "low_const")),
                                "CertiFFI.Card.Walk.WordResult.low_widen"])
            rules += f", {scalar}.shiftFactor, BitVec.or_comm, {CONDITIONS}"
            tactic = _scalar(f"{layout}.{name}", say(match[1]), typed_spec.words(text, name),
                             rules, hidden, cases[name], helpers=[say(n) for n in _helpers(text) if n != match[1]],
                             types=_names(text, "abbrev"), short=short)
            if name in divided and cases[name] <= SPLIT:
                tactic = _divided(f"{layout}.{name}", match[1], text, name, tactic, divided[name], short)
            return rendered + f"\n    by all_goals {tactic}\n", layout, name, arr
        if not arr:
            scalar = "CertiFFI.Card.Entry.CallSafety.Scalar"
            rules += "".join(f", {scalar}.{lemma}" for lemma in
                             ("mask_low", "low_sub", "low_or", "low_const"))
            rules += ", CertiFFI.Card.Walk.WordResult.low_widen"
            rules += f", {scalar}.shiftFactor, BitVec.or_comm, {CONDITIONS}"
        if not arr:
            start = _scalar_start(f"{layout}.{name}", say(match[1]), typed_spec.words(text, name), short, packed if packs else (),
                                  name in divided, rules)
        # Failed grind reports a contradiction goal. Backtrack so the author
        # sees the simplified value equality instead. Lean still checks closure.
        finish = "" if arr else ")" if short else " <;> first | with_reducible rfl | grind only | rfl | skip)"
        if kind is None and interfaces[name].parameters:
            finish = " <;> first | (split <;> simp_all) | skip"
        if kind == "record":
            # Compare steps pointwise. Unfold both sets of projections before
            # orienting commutative products, so field names cannot affect order.
            fn = f"{layout}.{name}"
            a = interfaces[name]
            projections = [f"{fn}.Record.f{off}, {a.row}.{label}"
                           for (off, _), (label, _) in zip(a.fields, a.labels, strict=True)]
            steps = ", ".join([f"{fn}.update", *projections, "BitVec.mul_comm", "BitVec.add_comm"])
            rules = f"{fn}.model, {match[1]}"
            finish = f" <;> congr 1 <;> funext acc d <;> simp only [{steps}]"
        if kind == "overlap":
            # `rfl` alone fails with an error of its own. The steps after it leave the goal, which the message can show.
            finish = (" <;> congr 1 <;> funext acc pair <;> rcases pair with ⟨v | j, i⟩ <;> "
                      f"(first | rfl | simp only [{rules}] | skip)")
        if kind == "map":
            # Prefer a closed proof, also element by element. The last attempt leaves the
            # simplified list equation for the author.
            more = f"{rules}, List.map_zip_eq_zipWith, Function.curry, List.map_const'"
            more += ", CertiFFI.Card.Entry.CallSafety.StoreLoop.Low.rotateLeft32"
            start = (f"first | rfl | (simp [{more}]; done) | (simp only [{match[1]}]; grind) | "
                     f"(apply List.ext_getElem <;> simp [{more}] <;> grind) | ")
        simplify = "simp only" if kind == "record" else "simp"
        tactic = f"{start}{simplify} [{rules}]{finish}"
        if not arr and name in divided:
            tactic = _divided(f"{layout}.{name}", match[1], text, name, tactic, divided[name], short)
        if joins and not arr and not short:
            # Only after all the others: `first` does not catch a timeout, and many models with `++` need no more than them.
            bits = _scalar_bits(f"{layout}.{name}", typed_spec.words(text, name), packed, name in divided)
            tactic = f"first | (({tactic}); done) | {bits} | ({tactic})"
        rendered += f"\n    by all_goals {tactic}\n"
    else:
        require(_PROVED.search(masked), _unproved([name]))
    return rendered, layout, name, arr


def check_reading(text, reading):
    """The declarations found by text search must be the ones Lean's parser found."""
    views = declarations(text)
    require(len(reading["certify"]) == len(reading["models"]) == len(views),
            f"Lean reads {len(reading['certify'])} certify lines instead of {len(views)}")
    for (view, _), line in zip(views, reading["certify"], strict=True):
        _check_reading(view, {"certify": line, "layout": reading["layout"]})


def _check_reading(text, reading):
    masked = struct_spec.header_text(text) if form(text) == "struct" else typed_spec._headers(text)
    header = {"table": table_spec._HEADER, "record": record_spec._HEADER, "map": map_spec.HEADER,
              "overlap": write_spec._OVERLAP, "fixed": write_spec._FIXED, "struct": struct_spec._HEADER,
              "search": exit_spec._HEADER}.get(form(text), typed_spec._ABI)
    layout = {"record": record_spec._LAYOUT, "struct": struct_spec._LAYOUT}.get(form(text), typed_spec._LAYOUT)
    for key, pattern in (("certify", header), ("layout", layout)):
        # A writable header is matched together with its models clause.
        ours = [re.sub(r"\s+", "", re.match(r"(?s).*\bkeeps\s+abi\b|.*", m[0])[0])
                for m in pattern.finditer(masked)]
        require(ours == [reading[key]], f"Lean reads a different {key} line: {reading[key]}")


def decision(log):
    """The last line of the checker is its answer. Anything else is a failure."""
    lines = log.strip().splitlines()
    try:
        answer = json.loads(lines[-1]) if lines else None
    except json.JSONDecodeError:
        answer = None
    if not isinstance(answer, dict):
        raise RuntimeError("the checker gave no answer")
    if "refused" in answer:
        # Some refusals name the line themselves.
        named = re.match(r"(?s)`.*?` in line \d+ of the author file ", answer["refused"])
        place = "" if named else f"author file line {answer['line']}: "
        raise ValueError(f"{place}{answer['refused']}\n"
                         f"    {answer['text'].strip()}")
    require("failed" not in answer, answer.get("failed"))
    return answer


def module_errors(log, file):
    """The diagnostics of one module and their goals. The log also replays old notes of the library."""
    errors = []
    file = re.escape(file)
    active = False
    for line in log.splitlines():
        # Lake prefixes the severity. Direct Lean puts it after the position.
        direct = re.match(r"(?:.*/)?[^/]+\.lean:\d+:\d+: (error|warning|info):", line)
        if direct:
            active = direct[1] == "error" and bool(re.match(rf"(?:.*/)?{file}:", line))
        elif line.startswith("error:"):
            active = bool(re.match(rf"error: (?:.*/)?{file}:\d+:\d+:", line))
        elif line.startswith(("warning:", "info:", "trace:", "Some required targets",
                              "✖ ", "⚠ ", "✔ ")):
            active = False
        if active:
            errors.append(line)
    return "\n".join(errors).strip()


def tool_unknown(out, log, key):
    """Whether Lean's first error is a name that it misses in a file of the tool and that cannot come from the author.
    After another error a definition can be missing for that reason. A generated file can hold parts of the author file,
    so a name that shares a word with that file does not count."""
    file = re.escape(key.replace(".", "/") + ".lean")
    first = re.search(r"(?m)^(?:error\b|[^\n]*?\.lean:\d+:\d+: error\b)[^\n]*", log)
    # Lake puts the severity in front and leaves the code out. Direct Lean puts both after the position.
    unknown = (rf"(?:error: (?:.*/)?{file}:\d+:\d+:|(?:.*/)?{file}:\d+:\d+: error\(lean\.unknownIdentifier\):)"
               r" Unknown identifier `([^`\n]+)`")
    names = re.findall(rf"(?m)^{unknown}", log)
    if not first or not re.match(unknown, first[0]) or not (out / "input.lean").is_file():
        return False
    word = r"[^\W\d][\w'!?]*"
    return not set(re.findall(word, (out / "input.lean").read_text())) & {w for name in names for w in re.findall(word, name)}


CUT = "\n… see Author.log for the full diagnostic …\n"


def author_errors(log):
    """Keep the author's diagnostics and multiline goals, without Lake replay."""
    body = module_errors(log, "Author.lean")
    if len(body) > 12000:
        body = body[:6000] + CUT + body[-6000:]
    return body


def wrong_type(detail, models):
    """If the type of a model does not fit the certify line: (model, its type, the type that is needed). Else None.

    Lean then goes on with a hole in place of the model, so the goals after this error say nothing.
    """
    m = re.search(r"(?:Application type|: Type) mismatch(?:: The argument)?\n  (\S+)\nhas type\n((?:  .*\n)+)"
                  r"but is expected to have type\n((?:  .*(?:\n|$))+)", detail)
    return [" ".join(part.split()) for part in m.groups()] if m and m[1] in models else None


def first_error(detail):
    """Lean's first error, if Lean could not read a part of the file and went on with a hole (`sorry`) in its place. What it says
    about the comparison after that says nothing, and a proof would not help. Else None."""
    if not (re.search(r"(?<![\w.'])sorry(?![\w.'])", value_goals(detail)) or "declaration uses `sorry`" in detail):
        return None
    errors = re.split(r"(?m)^(?=(?:error: )?(?:\S*/)?Author\.lean:\d+:\d+: )", detail)
    texts = [re.sub(r"^(?:error: )?(?:\S*/)?Author\.lean:\d+:\d+: (?:error(?:\([^)]*\))?: )?", "", e).strip() for e in errors]
    # Errors of the comparison itself are no cause.
    after = ("unsolved goals", "declaration uses", "Tactic `", "(deterministic) timeout")
    first = next((t for t in texts if t and not t.startswith(after)), None)
    return first.split("\n\nHint:")[0] if first else None


def other_widths(has, needs, text):
    """The names in the type of a model that the author file defines as a BitVec of another width than the one needed
    there: [(name, width)]. For example `abbrev U8 := BitVec 32`."""
    code = typed_spec._headers(text)
    widths = {m[1]: int(m[2]) for m in re.finditer(r"(?m)^\s*(?:abbrev|def)\s+(\w+)\s*(?::\s*Type\s*)?:=\s*\(?BitVec\s+(\d+)\)?\s*$", code)}
    def parts(kind):
        return [part.strip(" ()") for part in kind.split("→")]
    def width(part):
        m = re.fullmatch(r"BitVec\s+(\d+)", part)
        return int(m[1]) if m else widths.get(part)
    if len(parts(has)) != len(parts(needs)):
        return []
    return list(dict.fromkeys((mine, widths[mine]) for mine, other in zip(parts(has), parts(needs))
                              if mine in widths and width(other) not in (None, widths[mine])))


def value_goals(detail):
    """Only print remaining goals, without elaborator traces or context dumps."""
    goals = []
    active = False
    for line in detail.splitlines():
        if line.startswith("⊢ "):
            active = True
        elif not line.startswith(" "):
            active = False
        if active:
            goals.append(line)
    return "\n".join(goals)


def goals_with_facts(detail):
    """The remaining goals, each with the lines that Lean lists above it: the name of the case, the variables and the
    hypotheses. A goal that is false for some input can be true for every input that fits these lines."""
    lines, shown, start = detail.splitlines(), [], 0
    for i, line in enumerate(lines):
        if line.startswith("⊢ "):
            top = i
            while top > start and (re.match(r"case \S+$|[^\s:][^:]* : ", lines[top-1]) or lines[top-1].startswith(" ")):
                top -= 1
            # Indented lines alone belong to a message and not to a hypothesis.
            while lines[top].startswith(" "):
                top += 1
            end = next((j for j in range(i+1, len(lines)) if not lines[j].startswith(" ")), len(lines))
            shown += lines[top:end]
            start = end
    return "\n".join(shown)


NO_LINK = "The tool can't show here how "


def has_facts(goals):
    """Whether lines above a goal say something about its inputs. The name of a case or of a function does not, and
    neither does the line of `low_links` that something is missing."""
    return any(not line.startswith(("⊢", " ", "case ", "In certify ", NO_LINK)) for line in goals.splitlines())


FALSE = ("A goal is just `False`. Often this means one of two things. Either the code and the model give different results in "
         "this case: compute both for one input and compare. Or this case cannot happen: then prove that")


def false_goals(goals):
    """What to do with a goal that is just `False`, or "" if there is none. It names the facts only if each such goal has some."""
    above, listed = [], set()
    for line in goals.splitlines():
        if line == "⊢ False":
            listed.add(has_facts("\n".join(above)))
        above = [] if line.startswith("⊢ ") else [*above, line]
    return FALSE + (" from the facts listed with the goal." if listed == {True} else ".") if listed else ""


def low_links(goals, detail, narrow):
    """Say above each goal how a full register belongs to the argument that is its low part, if the goal needs it.

    Pass 1 names the low bits of each narrow argument, see `_low`, and does not keep the equation. Then the goal can hold
    `x✝`, the register, and `x`, its low part, as if they were independent, and be false for a right model. The proof stays
    as it is, only the message gets a line. The tool writes it, not Lean, so it must be certain: Lean lists exactly two
    variables of this name above the goal, `x✝` with 64 bits and `x` with those of the argument. `_low` replaced the last
    `x` before it, and Lean calls that one `x✝`. Otherwise the line says that the link is missing.
    narrow: (name, bits) of these arguments.
    """
    contexts, lines = [], []
    for line in detail.splitlines():
        if line.startswith("⊢ "):
            contexts.append([(name, m[2]) for x in lines if (m := re.fullmatch(r"([^:()]+) : (.+)", x)) for name in m[1].split()])
        if not line.startswith(" "):
            lines = [] if line.startswith(("⊢ ", "…")) or "Author.lean:" in line else lines
            lines.append(line)
    blocks = re.split(r"(?m)^(?=⊢ )", goals)
    if blocks[0] or len(blocks) - 1 != len(contexts):
        contexts = [[]] * len(blocks[1:])
    widths = {}
    for x, bits in narrow:
        widths.setdefault(x, []).append(bits)
    def link(x, context, block):
        old = rf"{re.escape(x)}✝[¹²³⁴⁵⁶⁷⁸⁹⁰]*"
        if not (used := set(re.findall(rf"(?<![\w.]){old}", block))):
            return ""
        listed = sorted((name, ty) for name, ty in context if name == x or re.fullmatch(old, name))
        for bits in widths[x]:
            if used == {x + "✝"} and listed == [(x, f"BitVec {bits}"), (x + "✝", "BitVec 64")]:
                return f"low_{x} : BitVec.setWidth {bits} {x}✝ = {x}\n"
        return (f"{NO_LINK}{min(used)} and {x} belong together. So the goal below can be false although your model is right. Test "
                "your model with a few inputs, and look at the goal in Author.log.\n")
    return blocks[0] + "".join("".join(link(x, context, block) for x in widths) + block
                               for context, block in zip(contexts, blocks[1:], strict=True))


def _narrow(text):
    """(name, bits) of every plain argument in the certify lines that leaves upper bits of its register open."""
    kind = form(text) if len(declarations(text)) == 1 else None
    if kind not in (None, "struct"):
        return []
    _, declared = interfaces_for(text, kind)
    return list(dict.fromkeys(pair for name, a in declared.items() for pair in (
        [(n.name, n.bits) for n in a.numbers if n.bits < 64] if kind else typed_spec.words(text, name).items())))


def _over_arrays(text):
    """The functions over an array in a file for scalars and reductions, by the name on the certify line without the layout."""
    if len(declarations(text)) == 1 and form(text) is not None:
        return set()
    return {name for name, a in interfaces_for(text, None)[1].items() if a.length is not None}


def unread_names(log, text, place):
    """Lean's warnings on names in the author's definitions. One that looks like a constructor is refused.
    `place` gives the line in the author's file, and None for a theorem or a certify line, see `user_text.lines`."""
    found, wanted = [], text.split("\n")
    for m in re.finditer(r"(?m)^(?:warning: )?(?:.*/)?Author\.lean:(\d+):(\d+): (?:warning: )?(?:Variable name `(.+?)` is "
                         r"not explicitly referenced|Local variable '(.+?)' resembles constructor '(.+?)')", log):
        line = place(int(m[1]), int(m[2]))
        if line is None:
            continue
        require(m[3], f"author file line {line}: in this pattern, {m[4]} fits every value, because Lean takes it for a new "
                f"variable. It does not mean the constructor {m[5]}. Write .{m[4]}\n    {wanted[line - 1].strip()}")
        found.append(f"author file line {line}: the name {m[3]} is not used here. In a pattern, such a name fits every "
                     "value. Check that you mean this")
    return list(dict.fromkeys(found))


def _declaration_at(text, line):
    """The kind and name of the last declaration that starts at or above a line."""
    above = "\n".join(typed_spec._headers(text).split("\n")[:line])
    names = re.findall(r"(?m)^\s*(?:noncomputable\s+)?(certify|def|abbrev|theorem)\s+([A-Za-z_][\w.]*)", above)
    return names[-1] if names else (None, None)


def only_comparison(out):
    """Whether every error of the author's file is one of its certify line, none of an own lemma."""
    errors = module_errors((out / "Author.log").read_text(errors="replace"), "Author.lean")
    lines = re.findall(r"(?m)^(?:error: )?(?:.*/)?Author\.lean:(\d+):\d+:", errors)
    text = (out / "Author.lean").read_text()
    return bool(lines) and all(_declaration_at(text, int(n))[0] == "certify" for n in lines)


def unproved(out):
    """The functions, without the layout, for whose certify line Lean reported an error. None if an error stands elsewhere."""
    errors = module_errors((out / "Author.log").read_text(errors="replace"), "Author.lean")
    text = (out / "Author.lean").read_text()
    found = [_declaration_at(text, int(n)) for n in re.findall(r"(?m)^(?:error: )?(?:.*/)?Author\.lean:(\d+):\d+:", errors)]
    if not found or any(kind != "certify" for kind, _ in found):
        return None
    return {name.split(".", 1)[-1] for _, name in found}


def full_goals(out, narrow=()):
    """The goals of the comparison. The message shortens long ones, the file for pass 2 must not."""
    for log in (out / "Author.log", out / "Goals.log"):  # The second one only exists if the first proof ran out of its budget.
        detail = module_errors(log.read_text(errors="replace"), "Author.lean") if log.is_file() else ""
        if goals := value_goals(detail):
            return low_links(goals, detail, narrow)
    return ""


def program_value(out, errors):
    """The function whose comparison was not decided, with its computed value as a definition.

    The place of the error names the certify line. None if that is not clear.
    """
    at = re.search(r"(?m)^(?:error: )?(?:.*/)?Author\.lean:(\d+):\d+:.*maximum number of heartbeats", errors)
    author, image = out / "Author.lean", out / "Gen.Image.lean"
    if not at or not author.is_file() or not image.is_file():
        return None
    kind, name = _declaration_at(author.read_text(), int(at[1]))
    if kind != "certify":
        return None
    own = re.search(rf"(?ms)^namespace \S+\.{re.escape(name)}$(.*?)(?=^namespace |\Z)", image.read_text())
    value = own and next((x for x in own[1].split("\n\n") if x.lstrip().startswith("def scalarValue ")), None)
    return f"{name}:\n{value.strip()}" if value else None


def defined(text):
    """The line, the last name as written and the full name of every definition in a text without comments."""
    scopes = []
    for number, line in enumerate(text.split("\n"), 1):
        m = re.match(r"\s*(namespace|section|end|def|abbrev|theorem)\b[ \t]*([\w.'!?]*)", line)
        if not m:
            continue
        if m[1] == "end":
            del scopes[-1:]
        elif m[1] in ("namespace", "section"):
            scopes.append(m[2] if m[1] == "namespace" else "")
        else:
            yield number, m[2].split(".")[-1], ".".join(filter(None, [*scopes, m[2]]))


def opened(text):
    """The namespaces that are open at the end of a text without comments."""
    scopes = [[]]
    for m in re.finditer(r"(?m)^\s*(namespace|section|end|open)\b([^\n(]*)", text):
        if m[1] == "open":
            scopes[-1] += re.split(r"\s(?:in|hiding|renaming)\b", m[2])[0].split()
        elif m[1] == "end":
            del scopes[max(1, len(scopes) - 1):]
        else:
            scopes.append([])
    return [name for scope in scopes for name in scope]


def other_reading(text):
    """A name in a certify line that Lean reads as another one than a reader does. Else None.

    The certificate of Demo.f is the theorem Demo.f.certified, so Lean first looks for `g` as Demo.f.g and Demo.g.
    """
    text = typed_spec._headers(text)
    word = r"(?<![\w.'!?])[^\W\d][\w.'!?]*"
    for line in re.finditer(rf"\bcertify\s+({word})(.*?)\bmodels\s+({word})", text, re.DOTALL):
        before = text[:line.start()]
        lines = {full: number for number, _, full in defined(before)}
        parts = line[1].split(".")
        scopes = [".".join(parts[:n]) for n in range(len(parts), 0, -1)]
        # The name of an argument is new. A type only counts if the author wrote it without a namespace too.
        names = [(m.start() + line.start(2), m[0]) for m in re.finditer(rf"(?<!\()(?<!\(\s){word}", line[2]) if m[0] in lines]
        for at, name in [*names, (line.start(3), line[3])]:
            full = next((f"{s}.{name}" for s in scopes if f"{s}.{name}" in lines), None)
            # Without a second definition that a reader could mean, the checker itself decides.
            if full and {name, *(f"{o}.{name}" for o in opened(before))} & {*lines} - {full}:
                return (f"author file line {text.count(chr(10), 0, at) + 1}: Lean reads the name {name} in this certify line as "
                        f"your {full} from line {lines[full]}, and a reader could take it for another "
                        f"definition. Decide which one you mean. Then rename your {full}, and in this line write the name of "
                        "the one you mean")
    return None


def taken_name(out, key):
    """The first definition of the author's whose name the failed witnesses use too. If the author file itself failed:
    whose name the generator gave to a part of a certified function."""
    author, generated = out / "input.lean", [out / f"{k}.lean" for k in
                                             (("Gen.Paths", "Gen.Image") if key == "Author" else (key,))]
    if not author.is_file() or not all(f.is_file() for f in generated):
        return None
    text, used = typed_spec._headers(author.read_text()), [f.read_text() for f in generated]
    models = {m.split(".")[-1] for m in re.findall(r"\bmodels\s+([\w.]+)", text)}
    symbols = tuple(s + "." for s in re.findall(r"\bcertify\s+([\w.]+)", text))
    parts = [full for body in used for _, _, full in defined(body)] if key == "Author" else []
    for number, last, name in defined(text):
        if (name.startswith(symbols) and any(p.endswith("." + name) for p in parts) if key == "Author" else
                "." in name and last not in models and re.search(rf"(?<![\w.]){re.escape(name)}(?!\w)", used[0])):
            return (f"author file line {number}: your definition has the name {name}, and the checker uses the same "
                    "name itself. This is probably why the check failed. Choose another name. If that does not help, "
                    "report this to the tool owner")
    return None


def loop_goals(detail):
    """Keep the named pure fields of the generator's value obligation structure."""
    fields = []
    for block in re.split(r"(?m)(?=^case )", detail):
        if not re.match(r"case (?:init|preserve|decrease|finish|bypass|return)(?:P[0-9]+)?\b", block):
            continue
        goal = value_goals(block)
        if goal:
            fields.append(block.split("⊢", 1)[0].rstrip() + "\n" + goal)
    return "\n".join(fields) or value_goals(detail)


# After a refusal before the proof. Many agents stopped there, and no message named the way by hand.
NOT_THE_END = ("This need not be the end. If the certify line is right, go through \"Before you stop\" in docs/by-hand/README.md "
               "before you report that the function can't be proved. Some functions that the tool refuses can be proved in Lean "
               "by hand. The result is then usually a Lean theorem, not a pass.")


# Only what is true in every such case: parts of the proof, such as the use of memory, may already be through.
OPEN_COMPARISON = ("Value goal for pass 2.", "The default proof ran out of its budget.", "The comparison with the model did not finish.")
NOT_PASSED = "NOT PASSED. This alone doesn't mean that the function has a fault.\n"


def summary(report):
    result = _summary(report)
    if (report["status"] == "command_failed" and report["stage"] == "Author" and report.get("attempt") == 1 and
            result.startswith(OPEN_COMPARISON)):
        result = NOT_PASSED + result
    if said := differ.message(report.get("differ", {}), report.get("value_goals", "")):
        result += "\n" + said
    if report.get("alone"):
        result += "\n" + alone.WORDS.format(report["alone"])
    # The way by hand has no step for some instructions of branch protection either, see encodings.protection.
    if report["status"] == "gap" and "adds for branch protection. The tool has no step for it." not in report.get("reason", ""):
        result += "\n" + NOT_THE_END
    if report["status"] not in ("pass", write_run.PROVISIONAL) and "request" in report:
        result += "\n" + request_text.block(report["request"], False).rstrip("\n")
    if report.get("preview"):
        label = "Value loop" if report["status"] == "pass" else "Candidate value loop (unproved)"
        result += f"\n\n{label}\n{report['preview']}"
    # The result comes first: whoever reads only the first line reads PASS or the refusal.
    if report.get("witness_bytes") and report["status"] == "pass":
        result += "\n" + report["witness_bytes"]
    return result


# The guide holds the full list. `At` in the theorem is the exact condition.
INTERRUPTED = (
    "for more than the certificate: a GB10 core under Linux at EL2, declared memory in "
    "ordinary RAM, with no second address for any of its bytes if either address is writable, no instruction "
    "of the code mapped by an address translation that the architecture leaves open, and a kernel that gives back "
    "the same registers, declared memory and processor settings after every interruption. When the function is entered, "
    "no interrupt is waiting. One may arrive right after that moment. During the call nobody else "
    "changes the declared memory, and nobody except Linux itself changes its pages or their permissions. Other threads may use, map and unmap other ordinary "
    "memory. No thread maps device memory, such as GPU memory, or a new executable page with BTI, as dlopen of some "
    "libraries does. Of a program or library that was built with BTI, no page that was not in memory when the call "
    "began comes into memory during the call. The declared memory is the code and every byte of the arrays, structs, tables and "
    "stack frame of the certify line, also bytes that the function never touches. The processor and "
    "Linux must behave as our models describe. These and the further conditions in the guide are assumed, not "
    "proved. One of them: on Linux 7.0.0-1019 the program and its libraries must not call madvise(MADV_DONTNEED). The full conditions are Entry and Physical in CertiFFI/Card/Entry/Interrupted.lean, "
    "Others in CertiFFI/Card/Interrupt/Entry/Shared.lean "
    "and Fetches in CertiFFI/Card/Interrupt/Entry/Actual.lean. Under them, every execution, however often it is "
    "interrupted and also if it has not returned yet, completes at most as many of its instructions as the limit "
    "above, if one is shown, and none of its instructions "
    "changes any byte that the program can read and that lies outside the area the certificate allows. At its first "
    "return it has the same user registers (of the vector registers only "
    "the low 128 bits) and declared memory as the certified run. A "
    "signal handler on this thread, a debugger that changes registers and a system call are not covered. Nothing here "
    "promises that the execution returns.")
READ_INTERRUPTED = "Read \"Interrupted runs\" in docs/MATRIX.md before you rely on it."
# Hint E: only if the model has one of the signs on words.
# Hint E (D3914, R3's words; D3922): each sign on words, and where the other reading stands. No form of our own: a
# text search does not know the operands, and a copied `a.slt b` for `b < a` turns a maximum into a minimum (HB-5).
# `/` and `%` (D4035): a text search cannot tell words from natural numbers, so the sentence says "on words". It also
# comes for `a.toNat / 10`, because `toNat` reads the word as unsigned. A part of a line with `toInt` has the signed
# hint; a division in another part of the same line is still named (R1 9472).
_UNSIGNED = ("<", "<=", "≤", ">", ">=", "≥", "/", "%", ">>>", "ult", "ule", "udiv", "umod")
_SIGNED = ("slt", "sle", "toInt", "sshiftRight", "sdiv", "srem", "smod")
_TABLE = 'docs/MATRIX.md, section "Comparisons"'
# message-4 (R3 d3959/message-4-*.txt, D3979, D3990), line 3 and the fixed bullets of CONDITIONS. The section named
# in CONDITIONS holds the certificate's other conditions (test_premises.GUIDE_ONLY).
# D4041 (R3 de23, tasks-745b REPORT6): near the top in every form; the block by the claim stays as it is.
def not_asked(report):
    """The line names the models: a first-time reader asked which model it means (R3 batch2-first-reader.md)."""
    models = [f"`{m}`" for m in dict.fromkeys(c["model"] for c in report["accepted"]["certificates"])]
    if len(models) == 1:
        return f"The tool does not check that your model, {models[0]}, is what was asked for."
    return f"The tool does not check that your models, {', '.join(models[:-1])} and {models[-1]}, are what was asked for."


PLACES = ("This pass does not cover a program in a virtual machine, as on many rented servers, or a processor without "
          "FEAT_LSE2 or with FEAT_MTE2. We have not checked every hidden setting that a virtual machine can leave "
          "behind. One that ran earlier on the same computer may break a condition. More conditions are below.")
DEPENDS = ("Only the arguments in the certify line affect the part of the result that this pass checks. Another argument "
           "of your function, or another part of one, has no effect on that part. Check that this is what was asked for.")
TIME = "This pass says nothing about time. It does not show that the function is constant-time."
SECTION = '"What a pass means and assumes"'
UNCHECKED = f"CONDITIONS, not checked by the tool. Only a selection: read {SECTION} in docs/MATRIX.md."
HANDED = (" If another thread or process writes this memory before or after the call, it must be handed over properly, "
          "for example with a lock.")
_NOBODY = "No other thread, other process, signal handler or device changes memory that the function reads or writes"
OTHERS = _NOBODY + "." + HANDED
OTHERS_WIDE = _NOBODY + ", or any other byte of its arrays, structs and tables." + HANDED
BULLETS = (
    "The code of the function, and of every function that it calls, is in memory at the address in the file, with "
    "exactly the bytes in the file, so without patches or software breakpoints. It ends at or below 2^55 and does not "
    "contain the return address. What the function may write, such as an array or its stack frame, does not overlap "
    "the code, also not through a tagged address.",
    "All pages of the code, and of the arrays, tables and stack frame that the certify line declares, must already be "
    "in memory when the function is entered, and those that it may write must already be writable.",
    OTHERS,
    "The function is called directly. A call through a function pointer or a PLT stub is covered only if the first "
    "page of the function is not BTI-guarded.",
    "No device memory, such as GPU memory, is mapped anywhere in the process, even if the function doesn't use it.",
    "The program runs directly under a kernel at EL2. The guide lists more conditions on processor and kernel.")

# Claim.Always, which acceptance proves from every claim.
NO_OTHER = ("It cannot return with another result, get stuck or run forever. Without interruption means: no interrupt, no page fault and no "
            "signal during the call. Others, such as another core or a device, may write to memory at the same time, but not to "
            "the bytes that this call uses: its code, its arrays, structs, tables and stack, and the page table entries for all of "
            "these. For what this means on a real computer, see \"The result\" in docs/MATRIX.md.")
NO_OTHER_CALLS = NO_OTHER.replace("its code,", "its code and that of the functions that it calls,")


def preserved(report):
    """What a call keeps, in one place (sve-b 64e8: the vector land gives its own ending here)."""
    return "SP, X18 to X30 and the low 128 bits of V0 to V31"


def asked_line(report):
    """What follows the model about the request (R3 notes.md, 21:10Z). A recorded request stands above the claim and
    says by itself that it was not compared, so then nothing follows."""
    status = report.get("request", {}).get("status")
    if status == "missing":
        return ("The tool does not check that this model is what was asked for. REQUEST: NONE RECORDED. If somebody "
                f"asked for this function, put their words, unchanged, at the top of the author file, each line after "
                f"{request_text.MARK}.\n")
    if status in (None, "withheld", "unreadable"):
        return UNJUDGED
    return ""


def asked_block(report):
    """A recorded, withheld or unreadable request, directly above the claim."""
    found = report.get("request")
    return request_text.block(found, True) if found and found["status"] != "missing" else ""




def uninterrupted(report):
    """The line right under PASS (D3958, R3 6278): a pass covers only calls without an interrupt."""
    without = ("calls that run from the first instruction to the return without an interrupt, a page fault or a "
               "signal.")
    nothing = ("On Linux an interrupt can come at any time. For a call that is interrupted this pass proves nothing. "
               "That is a limit of the proof, not a fault found in your function.")
    if "interrupted" not in report:
        return f"This pass covers only {without} {nothing}\n"
    asked = report["interrupted"]
    if not asked.get("symbols"):
        return (f"This pass covers only {without} {nothing} The tool could "
                "prove nothing for such calls, see NO RESULT FOR INTERRUPTED RUNS below.\n")
    line = (f"The certificate covers only {without} For interrupts and page faults there is a second "
            "theorem with more conditions, see INTERRUPTED RUNS below.")
    if asked.get("missing"):
        line += " Not every function has one: see NO RESULT FOR INTERRUPTED RUNS."
    return line + "\n"


def files(report):
    """Text 33 point 2 in message-4's words (R3 067f): which functions, at which addresses, in which files. The
    addresses are those that the certificates use: run_case gave them to accept.lean, and Lean compared them."""
    if "files" not in report:
        return ""
    f = report["files"]
    at = report.get("addresses", {})
    functions = [c["theorem"].split(".")[-2] for c in report["accepted"]["certificates"]]
    named = [f"`{fn}`" + (f" at {at[fn]:#x}" if fn in at else "") for fn in functions]
    if len(functions) == 1:
        about = f"the function {named[0]}"
        copies = f"copies of `{functions[0]}` that the compiler put into other functions or made into a separate function"
    else:
        about = "the functions " + ", ".join(named[:-1]) + " and " + named[-1]
        copies = "copies of these functions that the compiler put into other functions or made into separate functions"
    local = ", with local changes" if f["local"] else ""
    # Words: attack-a548 D4155 K7, placed after the file (11:24Z).
    others = (" It does not cover functions at other addresses in this file, even if they call one of these."
              if report.get("reaches") else "")
    return (f"This pass is about {about} in {f['elf']} (sha256 {f['elf_sha256']}).{others} It does not cover another build, "
            f"or {copies}, such as `{functions[0]}.constprop.0`. If the file that you use has another hash, run "
            "the tool again. Do the same if you now have a newer commit of CertiFFI, because a newer commit can refuse a "
            "program that an older one passed, or name other conditions.\n"
            f"Author file: {f['author']}, sha256 {f['author_sha256']}.\n"
            f"CertiFFI commit {f['head']}{local}.\n")


_NARROW = re.compile(r"^certify(?:\w+\.)*(\w+)\(.*\)returns(?:\w+:)?([UI])(8|16|32)@x(\d+)")


def narrow(report):
    """Hint D: one line for each result narrower than 64 bits, with its register and bits, and what a caller sees."""
    found = [m.groups() for line in report["accepted"].get("interface", ()) if (m := _NARROW.match(line))]
    several, scalars = len(report["accepted"]["certificates"]) > 1, result_regs.scalars(report)
    return "".join(f"{'For ' + fn + ', t' if several else 'T'}his pass checks only {f'W{reg}, ' * (bits == '32')}the low {bits} bits of X{reg}. "
                   f"Bits {bits} to 63 of X{reg} are not checked. {result_regs.wider(bits, reg)} "
                   "If your function returns a small struct, another field can be there."
                   + result_regs.seen(bits, fn in scalars) + result_regs.BOOL * (kind + bits == "U8") + "\n"
                   for fn, kind, bits, reg in found)


# M1 (D3968, R3 last-words.md): a plain 64-bit argument may be a pointer in the source. U, W and BitVec 64 are the
# 64-bit scalar types of the certify line (typed_spec._bits), with structs also U64; arrays, `ptr` results and narrow types are not meant.
_PLAIN = re.compile(r"\((\w+):(?:U|U64|W|\(?BitVec64\)?)@x\d+\)")


def _certified(line):
    """The last part of the function's name in a certify line without blanks."""
    return re.match(r"certify(?:\w+\.)*(\w+)", line)[1]


def pointers(report):
    """M1: one line for each function with plain 64-bit arguments, or ""."""
    lines = report["accepted"].get("interface", ())
    several = len(report["accepted"]["certificates"]) > 1
    out = ""
    for line in lines:
        names = [f"`{name}`" for name in _PLAIN.findall(line)]
        if not names:
            continue
        who = names[0] if len(names) == 1 else "one of " + ", ".join(names[:-1]) + " and " + names[-1]
        head = f"For `{_certified(line)}`: " if several else ""
        out += (f"{head}If {who} is a pointer in your function, this pass is about the address, not about what is "
                "stored there.\n")
    return out


# M8 (H3.3, R3 last-words.md): LSLV, LSRV and ASRV, the shifts by a register (data processing, two sources). RORV is
# left out: the last two sentences speak of shifts, not rotations.
SHIFTS = ("The code shifts by a number that it gets at run time. The processor uses only the remainder of this number "
          "after division by the width, 32 or 64. So a shift by the full width changes nothing. In C such a shift is "
          "undefined.")
# D4298: what UDIV and SDIV do where C says nothing.
DIVISION = ("The code divides by a value in a register. On this processor, dividing by 0 gives 0 and does not stop the "
            "program. In C it is undefined.")
SMALLEST = (" For a signed division, the smallest number divided by -1 gives the smallest number again, because the "
            "positive one does not fit. In C this is undefined, too.")


# Row 25 (R3 de35): vm.mmap_min_addr is 32768 on the GB10 (measured 19:52Z).
LOWEST = 0x8000


def low_address(fn, address):
    return (f"`{fn}` lies at address {address:#x} in the program file. Linux on our GB10 doesn't let an ordinary "
            "program use addresses below 0x8000, so the function can't run there. Link the program at the normal "
            "address of your linker")


# Row 68 (R3 7a54): an argument, an array pointer or a length that the certify line reads from X8 to X17.
_REGISTERS = re.compile(r"\((\w+):(?:\([^()]*\)|[^()@])*@x(\d+)(?:(length|endAt)x(\d+))?")


def high_registers(report):
    """Row 68: a warning for each certify line that reads something from X8 to X17, where C passes nothing."""
    lines = report["accepted"].get("interface", ())
    several = len(report["accepted"]["certificates"]) > 1
    out = ""
    for line in lines:
        read = []
        for name, reg, kind, bound in _REGISTERS.findall(line):
            if 8 <= int(reg) <= 17:
                read.append(f"`{name}` from X{reg}")
            if kind and 8 <= int(bound) <= 17:
                read.append(f"the {'length' if kind == 'length' else 'end'} of `{name}` from X{bound}")
        if not read:
            continue
        head = f"For `{_certified(line)}`: t" if several else "T"
        both = read[0] if len(read) == 1 else ", ".join(read[:-1]) + " and " + read[-1]
        out += (f"WARNING: {head}he certify line reads {both}. A call from C passes no "
                f"argument{'s' if len(read) > 1 else ''} there: it uses X0 to X7. So if C calls this function, this "
                "pass does not say which result it gets for its arguments.\n")
    return out


def shifts_at_run_time(words):
    """Whether one of the words is LSLV, LSRV or ASRV, in 32 or 64 bits."""
    return any((w & 0x7FE0F000) == 0x1AC02000 and (w >> 10) & 3 != 3 for w in words)


def division(words):
    """The line on UDIV and SDIV, or "" if the code has neither."""
    signed = {bool(w & 0x400) for w in words if w & 0x7FE0F800 == 0x1AC00800}
    return (DIVISION + SMALLEST * (True in signed)) if signed else ""


SAME = " If two arrays are declared, they must have equal length."
_ARRAYS = re.compile(r"\((\w+):\w*Array\w*@x\d+(?:(length|endAt)x(\d+)|sameLength(\w+))\)")
_ANY_ARRAY = re.compile(r"\(\w+:\w*Array")


def same_length(report):
    """M3 (D3968, R3 last-words.md): two arrays of a search with one length register, named. Without the certify lines,
    or with endAt, the general sentence stays. Every line with two or more arrays gets one of the two (R1 0c8c)."""
    lines = report["accepted"].get("interface", ())
    if not lines:
        return SAME
    several = len(report["accepted"]["certificates"]) > 1
    out = ""
    for line in lines:
        arrays = _ARRAYS.findall(line)
        if len(_ANY_ARRAY.findall(line)) < 2:
            continue
        # The first array names the length; each other one has the same register or `sameLength` of an earlier one.
        first = arrays[0] if arrays else ("", "", "", "")
        same = (len(arrays) == len(_ANY_ARRAY.findall(line)) and first[1] == "length"
                and all((kind == "length" and reg == first[2]) or (not kind and other in [a[0] for a in arrays[:i]])
                        for i, (_, kind, reg, other) in enumerate(arrays[1:], 1)))
        if not same:
            out += SAME if SAME not in out else ""
            continue
        names = [f"`{name}`" for name, *_ in arrays]
        both = ", ".join(names[:-1]) + " and " + names[-1]
        head = f"For {_certified(line)}, " if several else ""
        out += (f" {head}{both} must {'both' if len(names) == 2 else 'all'} have the number of elements in "
                f"X{first[2]}. If your function gets a length of its own for each, this pass does not compare them.")
    return out


# D4010/D4016 (R3 bb4e): an order sign counts in its own piece of a line, cut at the connectives, `if`, `then`, `else`,
# `:=`, `;` and commas. A piece is left out if it shows natural numbers: .toNat, .toInt, .length, .size, fuel, or, directly
# beside the order sign, a name that the same definition declares as Nat.
_PIECES = re.compile(r"∧|∨|&&|\|\||\bif\b|\bthen\b|\belse\b|:=|;|,")
_NATURAL = re.compile(r"\.(toNat|toInt|length|size)\b|\bfuel\b")
_NAT_NAMES = re.compile(r"\(((?:[^\W\d][\w']*\s+)*[^\W\d][\w']*)\s*:\s*(?:Nat|ℕ)\s*\)")


MARK_WRAPS = wraps.MARK
_WIDTHS = sign_tests.WIDTHS


# Row 65 (R3 row65.txt, D4044): the author's own line for a number that is cut, and for an argument minus a written
# number. A text search, like row 52; the wrapping check's own notes and row 52's come first.
_WRITTEN = r"0[xX][0-9a-fA-F]+(?:#\d+)?|\d+(?:#\d+)?"
_CUTS = ("setWidth", "zeroExtend", "truncate")
_BEFORE = ("(", "[", ",", "=", "<", ">", "≤", "≥", ":=", "∧", "∨", "&&", "||", "=>", "then", "else", "if")


def _value(written):
    number = written.split("#")[0]
    return int(number, 16) if number[:2] in ("0x", "0X") else int(number, 10)  # 010 is ten, as in Lean.


def _group_back(line, end):
    """The start of the operand that ends at `end`: a bracketed group or a dotted name."""
    if end > 0 and line[end - 1] in ")]":
        depth, i = 0, end - 1
        while i >= 0:
            depth += {")": 1, "]": 1, "(": -1, "[": -1}.get(line[i], 0)
            if depth == 0:
                break
            i -= 1
        if i < 0:
            return None
        m = re.search(r"[\w'.?!]*$", line[:i])
        return i - len(m[0]) if m[0] and not m[0].endswith(".") else i
    m = re.search(r"[\w'.?!]+$", line[:end])
    start = end - len(m[0]) if m else None
    # `xs[0]!.amount`: the name goes on behind a bracket.
    return _group_back(line, start) if m and start and line[start] in ".?!" and line[start - 1] in ")]" else start


def _group_forward(line, start):
    """The end of the operand that starts at `start`: a bracketed group or a dotted name."""
    if start < len(line) and line[start] in "([":
        depth = 0
        for i in range(start, len(line)):
            depth += {"(": 1, "[": 1, ")": -1, "]": -1}.get(line[i], 0)
            if depth == 0:
                return i + 1
        return None
    m = re.match(r"[\w'.?!]+", line[start:])
    return start + len(m[0]) if m else None


def _arithmetic_width(operand, width):
    """The width of arithmetic on arguments that all have one width, such as `(a + b)`, or None."""
    if "++" in operand or not re.fullmatch(r"(?:[\w'\s()+*/%#-]|&&&|\|\|\||\^\^\^|~~~|<<<|>>>)+", operand):
        return None
    widths = {width(v) for v in re.findall(r"(?<![\w'#])[^\W\d][\w']*", operand)}
    widths |= {int(n) for n in re.findall(r"#(\d+)", operand)}
    return widths.pop() if len(widths) == 1 else None


def _wider(code, bits):
    """Whether the author file may use a word of more than `bits` bits. In doubt it says yes: a width that is no written
    number, words put together, or a type of the tool with more bits."""
    if re.search(r"\+\+|#\s*(?![\d\[\s])|#0[xXbBoO]|\b(?:append|concat|cons|replicate|shiftLeftZeroExtend)\b|<<<\s*\(?\s*BitVec\b", code):
        return True
    named = rf"\b(?:BitVec|signExtend|ofNat|ofInt|allOnes|twoPow|{'|'.join(_CUTS)})\b(?!\.)\s*(\d+(?!\w))?"
    return (any(not m[1] or int(m[1]) > bits for m in re.finditer(named, code))
            or any(int(n) > bits for n in re.findall(r"#(\d+)|\b[A-Z](\d+)\b", code) for n in n if n)
            or any(w > bits and re.search(rf"\b{re.escape(name)}\b", code) for name, w in sign_tests.widths(code).items()))


def _signed(code, name, kind):
    """Whether a name of the author file stands for a signed number: by its type, or by a signed operation on it."""
    ops = "toInt|slt|sle|sdiv|srem|sshiftRight|signExtend"
    return bool(re.fullmatch(r"I(?:8|16|32|64)", kind) or re.search(
        rf"(?<![\w']){re.escape(name)}\.(?:{ops})\b|\b(?:slt|sle|sdiv|srem)\s+\(?(?:\w+\.)*{re.escape(name)}(?![\w'.])", code))


def own_lines(text):
    """Row 65: the places for the notes on a cut number and on an argument minus a written number, in the order of
    the author file. Each place: kind ("cut" or "minus"), model, line, text as written, and its numbers."""
    raw = text.split("\n")
    blank = typed_spec._headers(text)
    code = blank.split("\n")
    # Row 71: the places that a note on the sign names, as offsets in the file.
    signs, offset = [p["span"] for p in sign_tests.tests(blank)], 0
    widths = sign_tests.widths(blank)
    # The fields of the records with their types; a name with two types is not known.
    fields = {}
    for name, kind in re.findall(r"([^\W\d][\w']*)\s*:\s*([UI](?:8|16|32|64))\s*@\s*\d", blank):
        fields[name] = kind if fields.get(name, kind) == kind else ""
    again, every, model = {}, {}, None
    for line in code:
        if m := re.match(r"\s*(?:def|abbrev)\s+([\w'.]+)", line):
            model = m[1]
        elif re.match(r"\s*(certify|layout|theorem|namespace|end|open|section)\b", line):
            model = None
        if model is not None:
            # R1 5537 no. 3: a name bound again by `let` or `fun` may be a natural number there.
            for m in re.finditer(r"\blet\s+(?:mut\s+|rec\s+)?([^:=←]*?)(?::|=|←|$)|(?:\bfun\b|λ)([^=↦]*?)(?:=>|↦|$)", line):
                again.setdefault(model, set()).update(re.findall(r"[\w']+", m[1] or m[2] or ""))
            # Every name that a `let`, a `have`, a function or a pattern binds, once for each time.
            for m in re.finditer(r"\b(?:let|have)\b([^:=←]*)|(?:\bfun\b|λ)([^=↦]*)|(?<!\|)\|(?!\|)([^=|]*)=>", line):
                every.setdefault(model, []).extend(re.findall(r"[^\W\d][\w']*", next(filter(None, m.groups()), "")))
    out, model, head, binders, last = [], None, 0, {}, ""
    for number, line in enumerate(code, 1):
        previous, first = last, offset
        offset += len(line) + 1
        if line.strip():
            last = line.rstrip()
        if m := re.match(r"\s*(?:def|abbrev)\s+([\w'.]+)", line):
            model, head, binders = m[1], number, {}
        elif re.match(r"\s*(certify|layout|theorem|namespace|end|open|section)\b", line):
            model = None
        if model is None or MARK_WRAPS.search(raw[number - 1]) or MARK_WRAPS.search(raw[head - 1]):
            continue
        for names, kind in re.findall(r"\(([\w'\s]+):\s*([^()@:]+?)\s*\)", line):
            binders |= dict.fromkeys(names.split(), " ".join(kind.split()))
        width = lambda v: widths.get(binders.get(v, "")) or widths.get(re.sub(r"^I(?=\d+$)", "BitVec ", binders.get(v, "")))
        for m in re.finditer(rf"\.({'|'.join(_CUTS)})\s+(\d+)\b|\b(?:BitVec\.)?({'|'.join(_CUTS)})\s+(\d+)\s+", line):
            if m[1]:
                start, end, n = _group_back(line, m.start()), m.end(), int(m[2])
                operand = line[start:m.start()] if start is not None else None
            else:
                if m.start() > 0 and line[m.start() - 1] == ".":
                    continue
                start, end, n = m.start(), _group_forward(line, m.end()), int(m[4])
                operand = line[m.end():end] if end is not None else None
            if operand is None:
                continue
            field = re.fullmatch(r"[\w'.\[\]!]+\.([^\W\d][\w']*)", operand)
            kind = fields.get(field[1], "") if field else ""
            known = (int(kind[1:]) if kind else
                     _arithmetic_width(operand, lambda v: None if v in again.get(model, ()) else width(v)))
            name = field[1] if kind else operand
            if known and n > known and re.fullmatch(r"[\w']+", name) and _signed(blank, name, kind or binders.get(name, "")):
                out.append(dict(kind="longer", model=model, line=number, text=" ".join(line[start:end].split()),
                                bits=n, known=known))
            if known and n >= known or not known and not _wider(blank, n):
                continue  # Nothing is lost.
            out.append(dict(kind="cut", model=model, line=number, text=" ".join(line[start:end].split()), bits=n,
                            known=known))
        for m in re.finditer(rf"([^\W\d][\w']*)\s*-\s*({_WRITTEN})(?![\w#.])", line):
            x, c = m[1], m[2]
            before, after = line[:m.start()].rstrip(), line[m.end():].lstrip()
            known = width(x)
            if (x not in binders or binders[x] in ("Nat", "ℕ", "Int", "ℤ") or _value(c) == 0
                    or x in again.get(model, ())
                    # R1 5537 no. 1: in w bits a number of 2^w or more is not what it says; no note.
                    or (known and _value(c) >= 1 << known)
                    # R1 5537 no. 2: a line that starts with the difference may continue a sum.
                    or (not before and previous.endswith(("+", "-", "*", "/", "%", "^", "&", "|", "<<<", ">>>")))
                    or (before and not before.endswith(_BEFORE))
                    or before.endswith(("<<<", ">>>"))  # `1 <<< n - 1` is `(1 <<< n) - 1`.
                    or after.startswith(("*", "/", "%", "^", ">>>", "<<<", "."))
                    or any(a <= first + m.start() and first + m.end() <= b for a, b in signs)):
                continue
            given = re.search(r"\blet\s+([^\W\d][\w']*)\s*(?::[^=;]*)?:=$", before) if re.match(r";|$", after) else None
            out.append(dict(kind="minus", model=model, line=number, text=f"{x} - {c}", name=x, number=c,
                            width=width(x), given=given and given[1],
                            bound=list(every.get(model, ()))))
    return out


def own_notes(own, wraps_places=()):
    """Row 65's NOTE lines, at most SHOWN for each definition. A cut always (the wrapping check does not look at
    setWidth); a difference not if the wrapping check names a text on its line that contains it (R3 ff7f)."""
    def bare(text):
        return re.sub(r"\s+", "", text)
    def reported(p, q):
        """Whether the wrapping check's place `q` says that the difference `p` wraps. It contains the difference. Or it is a
        test below, without arithmetic of its own, on the name that `let` gave the difference, and nothing else in it can
        be the cause. In doubt the note stays."""
        text = q.get("text", "")
        if q["model"] != p["model"] or q.get("kind", "decide") in wraps.HINTS and q["kind"] != "skip":
            return False
        if q["line"] <= p["line"] <= q.get("last", q["line"]) and re.search(
                rf"(?<![\w'.]){re.escape(bare(p['text']))}(?![\w#.])", bare(text)):
            return True
        names = re.findall(r"(?<![\w'.])[^\W\d][\w']*", text)
        return bool(p.get("given") and q.get("kind", "decide") in ("decide", "skip") and q["line"] >= p["line"]
                    and not re.search(r"[-+*^]", text) and p["given"] in names
                    and [n for n in names if n in p["bound"]] == [p["given"]] and p["bound"].count(p["given"]) == 1)
    lines, count = [], {}
    for p in own:
        if p["kind"] == "minus" and any(reported(p, q) for q in wraps_places):
            continue
        # Each kind on its own, so that three notes of one kind do not hide a place of another.
        key = p["model"], p["kind"]
        count[key] = count.get(key, 0) + 1
        if count[key] > wraps.SHOWN:
            continue
        shown = p["text"] if len(p["text"]) <= 60 else p["text"][:57] + "..."
        if p["kind"] == "longer":
            lines.append(f"NOTE  `{shown}` in {_where(p)} makes a longer word and fills it with 0 bits. "
                         f"If the number is signed and negative, its value changes: -1 becomes {(1 << p['known']) - 1}. "
                         "`signExtend` keeps the value. Check which one you mean.")
        elif p["kind"] == "cut" and not p["known"]:
            # The width before is not known, so the word may also become longer (Doug D4075).
            lines.append(f"NOTE  `{shown}` in {p['model']}, line {p['line']} of the author file, gives a word of {p['bits']} bits. If the "
                         f"word before it has more bits, the upper ones are cut: {1 << p['bits']} becomes 0. If it has "
                         "fewer, the new bits are 0, so a negative signed number does not keep its value; `signExtend` "
                         "keeps it. The check on wrapping does not look at this. Check that it is what you mean.")
        elif p["kind"] == "cut":
            lines.append(f"NOTE  `{shown}` in {p['model']}, line {p['line']} of the author file, keeps only the low {p['bits']} bits. A "
                         f"larger number is cut: {1 << p['bits']} becomes 0. The check on wrapping does not look at "
                         "this. Check that it can't happen, or that it is meant.")
        else:
            c = _value(p["number"])
            example = (f": for {p['name']} = {c - 1} the result is {(1 << p['width']) - 1}"
                       if p["width"] and c < 1 << p["width"] else "")
            lines.append(f"NOTE  `{shown}` in {p['model']}, line {p['line']} of the author file, wraps for every `{p['name']}` below "
                         f"{p['number']} if the numbers are unsigned{example}. The check on wrapping does not report "
                         "this. Check that it can't happen, or that it is meant.")
    lines += [_more(kind, model, n - wraps.SHOWN) for (model, kind), n in count.items() if n > wraps.SHOWN]
    return lines


def _more(kind, model, n):
    """The places of one kind that are not shown."""
    if kind == "minus":
        return (f"There are {n} more differences of this kind in {model}." if n > 1 else
                f"There is 1 more difference of this kind in {model}.")
    many, one = {"longer": ("make a longer word", "makes a longer word"),
                 "cut": ("cut a number, or may cut it", "cuts a number, or may cut it")}[kind]
    return f"There are {n} more places in {model} that {many}." if n > 1 else f"There is 1 more place in {model} that {one}."


def found_nothing(report):
    """A search that returns a pointer: what it gives without `or null` if there is no such element."""
    lines = report["accepted"].get("interface", ())
    names = [re.match(r"certify(?:\w+\.)*(\w+)", line)[1] for line in lines
             if re.search(r"returnsptr\w+@x\d+(?!\d|ornull)", line)]
    if not names:
        return ""
    head = f"For {', '.join(f'`{n}`' for n in names)}: if" if len(lines) > 1 else "If"
    return f"{head} nothing is found, the result is the address directly behind the array, not 0.\n"


FIELDS = ("The tool does not see your source code. Check that the names, types and places of the fields in the layout line "
          "are those of the struct there.")


# R3 last-package.txt no. 4.
ROUNDS = ("In your model, `/` or `%` works on `toInt`. For a negative number the result can differ from C: `-3 / 2` is -2 and "
          "`-3 % 2` is 1, in C both are -1. If you meant the results of C, "
          "write `a.sdiv b` and `a.srem b` on the words. But on words, a sum or a product can wrap before it is divided.")


def sign_notes(text):
    """Rows 52 and 71: one NOTE for each test of the sign of a difference, in the definitions of the author file."""
    return [line for p in sign_tests.tests(typed_spec._headers(text)) if (line := _sign_note(p))]


def _sign_note(p):
    x, y, less, types = p["a"], p["b"], p["less"], p["types"]
    shown = p["text"] if len(p["text"]) <= 60 else p["text"][:57] + "..."
    plain = all(re.fullmatch(r"[\w']+", v) for v in (x, y))
    meant = f'"{x} is {"" if less else "not "}less than {y}"'
    # R3 1bf7: a written number stays as it is, without .toInt, if it fits the signed range of the type.
    numbers = {v: _value(v) for v in (x, y) if re.fullmatch(r"\d+|0[xX][0-9a-fA-F]+", v)}
    width = next((types[v] for v in (x, y) if v not in numbers and v in types), None)
    if numbers and not (width and all(-(1 << (width - 1)) <= n < 1 << (width - 1) for n in numbers.values())):
        plain = False
    if any(v not in numbers and types.get(v) != width for v in (x, y)):
        width = None
    side = {v: v if v in numbers else f"{v}.toInt" for v in (x, y)}
    example = (f": for {x} = {-(1 << (width - 1))} and {y} = 1 it is {'false' if less else 'true'}"
               if width and plain and not numbers and p["compares"] else "")
    proposal = ((f"write `{side[x]} < {side[y]}`" if less else f"write `{side[y]} ≤ {side[x]}`") if plain
                else "compare them directly with `toInt` on both sides")
    return (f"NOTE  `{shown}` in {_where(p)} looks at the sign of the wrapped difference. If "
            f"the difference does not fit, this is not the same as {meant}{example}. This pass is about "
            f"the model with that meaning. If you meant the comparison of two signed numbers, {proposal} "
            "and run the tool again.")


def _where(p):
    """The place of a note. What only the compiled definition shows has no line."""
    return f"{p['model']}, line {p['line']} of the author file," if p.get("line") else f"{p['model']}, as Lean reads it,"


def _same(text):
    """The names and numbers of a piece of a model, sorted, to compare two spellings: `x.signExtend 64` in the text is
    `BitVec.signExtend 64 x` in the compiled form."""
    text = re.sub(r"\b(0[xX][0-9a-fA-F]+|\d+)(?:#\d+)?", lambda m: str(_value(m[1])), text)
    return tuple(sorted(w for w in re.findall(r"[^\W\d][\w']*|\d+", text) if w not in ("BitVec", "U", "U8", "U16", "U32")))


def from_compiled(text, meaning, report):
    """What the message says about signs, division and width, read in the compiled definitions (accept.lean, `Meaning`).

    The search in the text gives the line and the author's spelling of a place. The compiled definitions decide what
    the signs mean, add the places that the text search did not find, and take away a sign note on a difference that
    always fits. `meaning` has one entry for each certify line; without all of them nothing changes."""
    if not meaning or any(m is None for m in meaning):
        return {}
    code = typed_spec._headers(text)
    words = {w for m in meaning for w in m["words"]}
    for ascii_, sign in (("<=", "≤"), (">=", "≥")):
        if sign in words and sign not in code and ascii_ in code:
            words = words - {sign} | {ascii_}
    out = dict(unsigned=_readings(words), divides=any(m["divides"] for m in meaning),
               rounds=any(m["rounds"] for m in meaning))
    last = lambda name: name.split(".")[-1]
    unique = lambda key: list({json.dumps(t, sort_keys=True): t for m in meaning for t in m[key]}.values())
    compiled = unique("tests")
    written = [dict(p, key=(last(p["model"]), p["less"], _same(p["a"]), _same(p["b"]))) for p in sign_tests.tests(code)]
    key = lambda t: (last(t["model"]), t["less"], _same(t["a"]), _same(t["b"]))
    # Only the same test with the same operands takes a note away, and only if no other test looks like it.
    fits = {key(t) for t in compiled if t["exact"]} - {key(t) for t in compiled if not t["exact"]}
    places = [p for p in written if p["key"] not in fits]
    for model in dict.fromkeys(t["model"] for t in compiled):
        here = [t for t in compiled if t["model"] == model and not t["exact"]]
        seen = [p["key"] for p in places if p["key"][0] == last(model)]
        new = [t for t in here if key(t) not in seen]
        # The two searches can write one place in two ways. So add no more than the compiled one has in addition.
        for t in new[:max(0, len(here) - len(set(seen)))]:
            places.append(dict(t, types=dict.fromkeys((t["a"], t["b"]), t["width"]) if t["width"] else {}))
    out["signs"] = [_sign_note(p) for p in places]
    own = list(report.get("own", ()))
    for t in unique("longer"):
        if not any(p["kind"] == "longer" and last(p["model"]) == last(t["model"]) and p["bits"] == t["bits"]
                   and set(_same(t["text"])) <= set(_same(p["text"])) for p in own):
            operand = t["text"] if re.fullmatch(r"[\w'.]+", t["text"]) else f"({t['text']})"
            own.append(dict(kind="longer", model=t["model"], line=None, text=f"{operand}.setWidth {t['bits']}",
                            bits=t["bits"], known=t["known"]))
    out["own"] = own
    return out


# A name that `let` or `have` binds to an integer: `let s := (a + 4).toInt`.
_INTEGER = re.compile(r"\b(?:let|have)\s+([^\W\d][\w']*)\s*(?::[^=;\n]*)?:=\s*([^;\n]*)")


def _integers(line, known):
    """`known` with the names that this line binds: a name is an integer if its value ends with `.toInt`."""
    for m in _INTEGER.finditer(line):
        known = (known | {m[1]}) if re.search(r"\.toInt\)*\s*$", m[2]) else known - {m[1]}
    return known


def _divisions(piece, integers=frozenset()):
    """(sign, left operand, whether the operand is a natural number or an integer) for each `/` and `%`."""
    for m in re.finditer(r"(?<![/\\])/(?![/\\])|%", piece):  # not `/\` and `\/`
        left = piece[:m.start()].rstrip()
        i, depth = len(left), 0
        while i:
            c = left[i-1]
            if c in ")]":
                depth += 1
            elif c in "([":
                if not depth:
                    break
                depth -= 1
            elif not depth and not re.match(r"[\w.'#]", c):
                break
            i -= 1
        operand = left[i:]
        applied = re.search(r"[\w'\])]$", left[:i].rstrip())  # `BitVec.ofInt 64 a.toInt / 10` divides a word
        number = re.search(r"\.(toInt|length|size)\)*$", operand) or (
            operand.endswith(")") and re.search(r"\.(toInt|length|size)\b", operand)
            and not re.search(r"\bof(Int|Nat)\b", operand)) or operand.strip("()") in integers
        yield m[0], operand, bool(number and not applied)


def _divides_words(piece, integers=frozenset()):
    """The signs `/` and `%` in a piece, without those whose left operand shows an integer or a list's length:
    `a.toInt / 10`, `(a.toInt + 5) / 10`, `xs.length / 2`. In `(a / 10).toInt` the division is one of words."""
    return {sign for sign, _, number in _divisions(piece, integers) if not number}


def _natural(operand):
    """Whether an operand is a natural number, also where `toInt` stands inside it: one term such as
    `(xs.filter (fun x => x.toInt < 0)).length`, one call of `natAbs`, `toNat` or `countP`, or a sum or product of these and
    of written numbers. Nothing else is, so that no note is lost: `(a.toInt + xs.length) / 2` divides an integer."""
    operand = operand.strip()
    while operand.startswith("(") and _group_forward(operand, 0) == len(operand):
        operand = operand[1:-1].strip()

    def one(text, start=0):
        """Whether one bracketed group or dotted name, with what hangs on it, goes from `start` to the end."""
        while start < len(text):
            end = _group_forward(text, start)
            if end is None or end <= start:
                return False
            start = end
            if start < len(text) and text[start] not in ".[":
                return False
        return True

    flat = sign_tests._flat(operand)
    signs = [m.start() for m in re.finditer(r"[+*]", flat)]
    if signs:
        return all(re.fullmatch(r"\s*\d+\s*", part) or _natural(part) for part in
                   (operand[a + 1:b] for a, b in zip([-1, *signs], [*signs, len(operand)])))
    if call := re.match(r"(?:(?:Int\.)?(?:natAbs|toNat)|[^\W\d][\w'.]*\.countP)\s+(?=\S)", operand):
        return one(operand, call.end())
    return bool(re.search(r"\.(?:length|size|toNat|natAbs)$", operand)) and one(operand)


def divides_integers(text):
    """Whether a definition divides an integer that `toInt` gives with `/` or `%`, which round otherwise than C."""
    keep, integers = False, frozenset()
    for line in typed_spec._headers(text).split("\n"):
        if re.match(r"\s*(def|abbrev)\b", line):
            keep, integers = True, frozenset()
        elif re.match(r"\s*(certify|layout|theorem|namespace|end|open|section)\b", line):
            keep = False
        if not keep or re.search(r"\b(decreasing_by|termination_by)\b", line):
            continue
        integers = _integers(line, integers)
        for piece in _PIECES.split(line.replace("|||", " ")):
            for _, operand, number in _divisions(piece, integers):
                if number and not _natural(operand) and (operand.strip("()") in integers or re.search(
                        r"\.toInt\b(?!\.(?:toNat|natAbs)\b)", operand)):
                    return True
    return False


def _bodies(line):
    """`line` without its functions in brackets, `(fun x => ...)` and `(· ...)`, and then these functions. So a word
    beside a function, as in `(xs.filter (· < k)).length`, says nothing about the comparison inside it."""
    out, rest, at = [], line, 0
    while (start := rest.find("(", at)) >= 0:
        end, at = _group_forward(rest, start), start + 1
        inside = rest[start + 1:end - 1] if end else ""
        flat = inside
        while (flat := re.sub(r"\([^()]*\)", "", before := flat)) != before:
            pass
        if re.match(r"\s*(?:fun\b|λ)", inside) or "·" in flat:
            out += _bodies(inside)
            rest = rest[:start] + " _ " + rest[end:]
    return [rest, *out]


def unsigned(text):
    """Hint E, or "": the signs on words in the definitions. Unsigned: an order sign in a piece of a comparison without
    natural numbers, `/` and `%` on a word, a shift right, `ult`, `ule`, `udiv` and `umod`. Signed:
    `slt`, `sle`, `toInt`, `sshiftRight`, `sdiv`, `srem`, `smod`."""
    code = typed_spec._headers(text)
    keep, lines, nat, integers = False, [], set(), frozenset()
    for line in code.split("\n"):
        if re.match(r"\s*(def|abbrev)\b", line):
            keep, nat, integers = True, set(), frozenset()
        elif re.match(r"\s*(certify|layout|theorem|namespace|end|open|section)\b", line):
            keep = False
        if keep and line.strip():
            for m in _NAT_NAMES.finditer(line):
                nat |= set(m[1].split())
            integers = _integers(line, integers)
            lines.append((line.strip(), frozenset(nat), integers))
    found = set()
    for line, natural, integers in lines:
        if not re.search(r"\b(decreasing_by|termination_by|theorem)\b", line):
            for piece in _PIECES.split(line.replace("|||", " ")):
                # D4035, R1 0014: `/` and `%` before the natural numbers' `continue`, so `a.toNat / 10` keeps its hint.
                found |= _divides_words(piece, integers)
            for piece in [p for part in _bodies(line.replace("|||", " ")) for p in _PIECES.split(part)]:
                if _NATURAL.search(piece) or any(re.search(
                        rf"(?<![\w.']){re.escape(n)}\s*(?:<=|>=|≤|≥|<|>)|(?:<=|>=|≤|≥|<|>)\s*{re.escape(n)}(?![\w'])",
                        piece) for n in natural):
                    continue
                found.update(re.findall(r"<=|>=|≤|≥|<|>", re.sub(r"<\||\|>|>>>|<<<|=>|->|<-", "", piece)))
        found.update(">>>" for _ in re.findall(">>>", line))
        found.update(re.findall(r"\b(ult|ule|udiv|umod|slt|sle|toInt|sshiftRight|sdiv|srem|smod)\b", line))
    return _readings(found)


def _readings(found):
    """Hint E for these signs, in their fixed order."""
    u = [x for x in _UNSIGNED if x in found]
    s = [x for x in _SIGNED if x in found]

    def signs(xs):
        xs = [f"`{x}`" for x in xs]
        return xs[0] if len(xs) == 1 else ", ".join(xs[:-1]) + " and " + xs[-1]

    if u and s:
        return (f"On words, {signs(u)} {'means' if len(u) == 1 else 'mean'} unsigned numbers and "
                f"{signs(s)} signed ones. The word with all bits set is the largest number for the first and -1 for "
                f"the second. The tool can't know which was asked for at each place. Both forms are in {_TABLE}.")
    if u:
        return (f"{signs(u)} on words {'means' if len(u) == 1 else 'mean'} unsigned numbers: "
                "the word with all bits set is the largest number, not -1. The tool can't know whether signed numbers "
                f"were asked for. For the signed forms, see {_TABLE}.")
    if s:
        return (f"{signs(s)} {'means' if len(s) == 1 else 'mean'} signed numbers: the word "
                "with all bits set is -1, not the largest number. The tool can't know whether unsigned numbers were "
                f"asked for. For the unsigned forms, see {_TABLE}.")
    return ""


# D3946 (R3 0acc): the words are true for words and for natural numbers, with and without a sign.
BY_ZERO = ("In your model, `x / 0` is 0 and `x % 0` is x. In C, dividing by 0 is undefined. If 0 can occur, check that this "
           "is what was asked for.")
_DIVIDES = re.compile(r"(?<![/\\])/(?![/\\])|%|(?:\b(BitVec|Nat|Int)\.)?\b(sdiv|srem|smod|udiv|umod|div|mod)\b")
_NUMBER = re.compile(rf"(?:BitVec\.ofNat\s+\d+\s+)?({_WRITTEN})(?![\w#.'])")


def _written_divisor(code, start):
    """Whether the operand at `start` is a written number other than 0, also in brackets and with its type."""
    start += len(code[start:]) - len(code[start:].lstrip())
    if code.startswith("(", start):
        end = _group_forward(code, start)
        inside = code[start + 1:end - 1].split(":")[0].strip() if end else ""
        m = _NUMBER.fullmatch(inside)
        while not m and inside.startswith("(") and inside.endswith(")"):
            inside = inside[1:-1].split(":")[0].strip()
            m = _NUMBER.fullmatch(inside)
    else:
        m = _NUMBER.match(code, start)
        end = m.end() if m else None
    # `10 ^ n` is a computed divisor, and so is `(10#64).toNat`. Shifts bind more tightly than `/`: in `x / 10 >>> 4` the
    # divisor is `10 >>> 4`, which is 0 (R1 0135).
    return bool(m and _value(m[1]) and not re.match(r"\.|\s*(?:\^(?!\^)|<<<|>>>)", code[end:]))


def divides(text):
    """Whether a definition of the author file divides by something that is not a written number other than 0."""
    code = typed_spec._headers(text)  # without comments, also where a `--` line has `/-` in it
    keep, lines = False, []
    for line in code.split("\n"):
        if re.match(r"\s*(def|abbrev)\b", line):
            keep = True
        elif re.match(r"\s*(certify|layout|theorem|namespace|end|open|section)\b", line):
            keep = False
        if keep and not re.search(r"\b(decreasing_by|termination_by)\b", line):
            lines.append(line)
    code = "\n".join(lines)
    for m in _DIVIDES.finditer(code):
        start = m.end()
        if m[2] in ("div", "mod") and not m[1] and code[m.start() - 1:m.start()] != ".":
            continue  # A name of the author's own.
        if m[1]:  # `BitVec.sdiv x y`: the divisor is the second operand.
            start += len(code[start:]) - len(code[start:].lstrip())
            start = _group_forward(code, start)
        if start is None or not _written_divisor(code, start):
            return True
    return False


def uncompared(accepted):
    """The functions whose claim acceptance did not name as compared with the library in this run."""
    done = {line.split(":")[0] for line in accepted.get("claims", ())}
    return [fn for c in accepted["certificates"] if (fn := c["theorem"].split(".")[-2]) not in done]


def comparison(report):
    """No pass is reported if a claim was not compared with the library's. Since message-4 the message no longer
    says so in a sentence of its own."""
    require(not uncompared(report["accepted"]), "a pass needs every claim compared with the library")


def conditions(report):
    """The bullets of CONDITIONS: the form's own conditions in today's words (R3 067f), one for each stack frame, and
    the fixed ones."""
    certificates = report["accepted"]["certificates"]
    array = report["abi"] == "array" or report.get("value_array", False)
    bound = (" The bound register must hold the element count in all 64 bits, or the end address if the header "
             "says endAt.")
    grant = ("The array must be readable, aligned to its element size and bounded "
             "as declared, with exclusive end at most 2^55." + bound) if array else ""
    if report["abi"] == "table":
        grant = ("Each fixed table must be readable at its declared extent and end at or "
                 "below 2^55. A 64-bit table read at least once and only by unsigned immediate-offset "
                 "LDR X may start at any address. Every other table must be aligned to its "
                 "element size. The tables' contents are inputs of the model. The claim holds for "
                 "any contents and does not say that a table holds particular values. Overlapping tables must agree "
                 "on shared bytes.")
    if report["abi"] == "record":
        grant = ("Every declared field must be readable. The base must be aligned to the "
                 "largest field size and the full span including padding must end at or below 2^55. "
                 "The count register must hold the number of records in all 64 bits.")
    if report["abi"] == "search":
        grant = ("Every declared array must be readable over its full length, even past the element "
                 "where the loop stops. Each must be aligned to its element size, with exclusive end "
                 "at most 2^55." + bound + same_length(report))
    if report["abi"] in ("map", "overlap", "fixed"):
        what, inputs = {
            "map": ("a writable destination, its old contents if the header "
                    "says rwArray, and readable sources of equal length placed as the relations say",
                    bound + " All arrays have that many elements. Each pointer must be aligned to its "
                    "own element size. The destination, and every source element, must end at or below 2^55."),
            "overlap": ("a read/write destination "
                        "and readable source with equal word counts and live reads on overlap",
                        " The count register must hold the common word count in all 64 bits. Both arrays must be "
                        "initialized, four-byte aligned and end at or below 2^55."),
            "fixed": ("four initialized read/write words",
                      " The four words must be four-byte aligned and end at or below 2^55."),
        }[report["abi"]]
        grant = (f"The entry requires {what}.{inputs} Every destination byte must be writable, "
                 "ordinary (non-device) memory, separate from the code. Every written byte must be "
                 "readable by the program at one address only, apart from tagged forms, and hold no "
                 "page-table entries.")
    bullets, fixed = [grant] if grant else [], BULLETS
    if report["abi"] == "struct":
        bullets = struct_text.conditions(report)
        fixed = struct_text.fixed(BULLETS)
    if array or report["abi"] in ("table", "record", "search", "map", "overlap", "fixed", "struct"):
        # The same rule as in NO_OTHER. A user cannot see which bytes the code loads.
        fixed = tuple(OTHERS_WIDE if b == OTHERS else b for b in fixed)
    for fn, size in report.get("frames", {}).items():
        # The frame field of the accepted declaration fixes every number here.
        head = "The" if len(certificates) == 1 else f"For {fn}, the"
        bullets.append(
            f"{head} {size} bytes below SP must be readable and writable, ordinary (non-device) memory, "
            "separate from the code. Each of them must be readable by the program at one address only, "
            "apart from tagged forms, and hold no page-table entries. SP must be a multiple of 16, at least "
            f"{size} and at most 2^55. Nothing is assumed about the contents of those bytes. "
            "The function restores SP and X18 through X30. "
            # Words: R3, batch2-words.md part 2, sentence 3; main's sentence on the bytes the program can read.
            + (f"{fn} and the functions it calls use these {size} bytes together. " if fn in report.get("reaches", {})
               else "")
            # Words: R3, calls-words-attack.md (K5).
            + (f"The call of {fn} itself leaves every byte that the program can read, apart from those {size} stack bytes, "
               f"as it was before. The contents of those {size} bytes on return are not specified. "
               if fn in report.get("reaches", {})
               else "It changes no byte that the program can read, "
               f"apart from those {size} stack bytes. Their contents on return are not specified. ")
            + "It need not clear them, so spilled values, including secrets, can remain there"
            + (", also those of the called functions." if fn in report.get("reaches", {}) else "."))
        if fn in report.get("apart", ()):
            bullets[-1] += (f" No byte of the array of {fn} may lie in those {size} bytes: the array and the lent stack "
                            "bytes must not overlap. An array that is a local variable of the caller lies above SP, so "
                            "it is fine.")
    if report.get("reaches"):
        # Words: attack-a548 D4155, K6.
        bullets.append("When the function is called, the return address in X30 lies outside the code of this "
                       "function and of every function that it calls, and below 2^55.")
        return UNCHECKED + "\n" + "".join(f"- {b}\n" for b in [
            *bullets, BULLETS[0].replace(" and does not contain the return address", ""), *BULLETS[1:]])
    return UNCHECKED + "\n" + "".join(f"- {b}\n" for b in [*bullets, *fixed])


def interrupted_runs(report):
    """INTERRUPTED RUNS and NO RESULT FOR INTERRUPTED RUNS, as before message-4."""
    asked = report.get("interrupted", {"symbols": (), "missing": {}})
    proved = asked["symbols"]
    ask = "This theorem asks" if len(proved) == 1 else "These theorems ask"
    head = ("a second theorem compares interrupted executions with the certified run. It is proved only under the "
            "assumptions below. Acceptance builds it from the claim of the library that the certificate was "
            "compared with, and Lean checks it." if len(proved) == 1 else
            f"for each of {', '.join(proved)}, a second theorem compares interrupted executions with the certified run. "
            "They are proved only under the assumptions below. Acceptance builds them from the claims of the library "
            "that the certificates were compared with, and Lean checks them.")
    # Row 69 (R3 row69.txt, D4044): directly before the pointer to the guide.
    together = ("The tool does not check that all these conditions can hold at the same time for your function. If "
                "they can't, the second theorem says nothing." if len(proved) == 1 else
                "The tool does not check that all these conditions can hold at the same time for your functions. If "
                "they can't, the second theorems say nothing.")
    # Words: R3, modref-calls.txt.
    inside = "".join(
        f'For {fn}, this also covers interruptions while a function that it calls is running. "First return" then means the '
        f"return of {fn} to its own caller. What this theorem asks of the declared memory also holds for the code of every "
        f"function that {fn} calls, directly or through others"
        + (f", and for the {report['frames'][fn]} bytes below SP that they use together" if fn in report.get("frames", {}) else "")
        + f". It covers these functions only while they run for {fn}. "
        for fn in asked["symbols"] if fn in report.get("reaches", {}))
    text = f"INTERRUPTED RUNS: {head} {ask} {INTERRUPTED} {inside}{together} {READ_INTERRUPTED}\n" if proved else ""
    return text + "".join(
        f"NO RESULT FOR INTERRUPTED RUNS of {fn}: "
        + (f"word {gap['word']} ({gap['instruction']})"
           f"{'' if gap['function'] == fn else ' in ' + gap['function'] + ', which it reaches'}: " if "word" in gap else "")
        + f"{gap['reason']}. "
        "The certificate above covers runs without interruption only.\n"
        for fn, gap in asked["missing"].items())


def notes(report):
    """NOTES: the wrapping note, under one heading (message-4)."""
    places = report.get("wraps", {}).get("places", ()) if isinstance(report.get("wraps"), dict) else ()
    try:
        own = own_notes(report.get("own", ()), places)
    except Exception:  # D4045: a note never changes a verdict.
        own = []
    signs = "".join(line + "\n" for line in own + list(report.get("signs", ())) + struct_text.notes(report))
    if "wraps" not in report:
        return ("NOTES. " + signs[len("NOTE  "):]) if signs else ""
    text = wraps.message(report["wraps"])
    return "NOTES. " + (text[len("NOTE  "):] if text.startswith("NOTE  ") else text) + "\n" + signs


def passed(report):
    """The pass message in message-4's order (R3 d3959/message-4-*.txt, notes.md; D3979, D3990)."""
    certificates = report["accepted"]["certificates"]
    theorem = "\nPASS  ".join(c["theorem"] for c in certificates)
    comparison(report)  # No pass without every claim compared with the library's.
    warning = "".join(
        f"WARNING: the header passes {', '.join(ours)} in this order, but {model} names its parameters in the "
        f"order {', '.join(theirs)}. Arguments go by position, not by name. Check that this is what you mean.\n"
        for model, ours, theirs in report.get("reordered", ()))
    warning += "".join(f"WARNING: {why}.\n" for why in report.get("unsure", ()))
    warning += "".join(f"WARNING: {line}" for line in report.get("renamed", ()))
    warning += "".join(report.get("exchanged", ())) + "".join(report.get("rebound", ()))
    if report.get("names_failed"):
        warning += NAMES_FAILED
    if "shown" in report:
        warning += shown_warnings(report["shown"])
    warning += "".join(report.get("unnamed", ()))
    asked = asked_line(report)
    claim = shown(report["shown"], asked) if "shown" in report else asked
    return (f"PASS  {theorem}\n"
            f"{BY_HAND if report.get('by_hand') else ''}"
            f"{NO_WRAPS if report.get('by_hand') and report.get('wraps', {}).get('ran') is False else ''}"
            f"{uninterrupted(report)}"
            f"{not_asked(report)}\n"
            f"{REPEATS if report.get('by_hand') else ''}"
            f"{PLACES}\n"
            f"{narrow(report)}"
            f"{result_regs.lines(report)}"
            f"{result_regs.narrower(report)}"
            f"{files(report)}"
            f"{high_registers(report)}"
            f"{warning}"
            f"{asked_block(report)}"
            f"{claim}"
            f"{rests(report)}"
            f"{DEPENDS}\n"
            f"{struct_text.hints(report)}"
            f"{pointers(report)}"
            f"{found_nothing(report)}"
            + (FIELDS + "\n" if report["abi"] == "record" else "")
            + (report["unsigned"] + "\n" if report.get("unsigned") else "")
            + (ROUNDS + "\n" if report.get("rounds") else "")
            + (BY_ZERO + "\n" if report.get("divides") else "")
            + (report["division"] + "\n" if report.get("division") else "")
            + (SHIFTS + "\n" if report.get("shifts") else "")
            + f"{notes(report)}"
            f"{step_limit.lines(report)}"
            f"{TIME}\n"
            f"WHAT IS PROVED, in our model of the processor: every call that meets the conditions and runs without "
            f"interruption returns to the address in X30 with the model result, and with {preserved(report)} preserved. "
            f"{struct_text.UNCHANGED if report['abi'] == 'struct' else ''}{NO_OTHER_CALLS if report.get('calls') else NO_OTHER}\n"
            # Words: R3, calls-words-attack.md (K8).
            + ('"Every call" means every call that meets the conditions, from anywhere in the program, not only from '
               "the functions named here.\n"
               if report.get("reaches") else "")
            + (reached(report) if report.get("calls") else "")
            + f"{interrupted_runs(report)}"
            f"{conditions(report)}"
            f"{struct_text.assertions(report)}").rstrip("\n")


def about_totals(report):
    """Whether the goal compares one step of a loop over records from any total. No line above it says which totals occur."""
    return report.get("abi") == "record" and re.search(r"\bacc\b", report["value_goals"]) is not None


def open_goal(report):
    """What to do with a goal that pass 1 leaves. Measured: its sides are not always the program and the model, because Lean
    simplifies it. No proof says that each step keeps a true goal true, so it says "most likely"."""
    above = has_facts(report["value_goals"])
    of = "an input that fits the lines above it" if above else "some input"
    every = "every such input" if above else "every input"
    # These files have a `loop` line, which can be wrong too.
    line = {"array": "the loop line, ", "values": "the loop line, "}.get(report.get("abi"), "")
    struct = ", the `struct` line" if report.get("abi") == "struct" else ""
    start = f", for example acc = {report['seed']}" if "seed" in report else ""
    totals = ("The goal is about one step from any total `acc`, also from one that your loop never reaches. So first try the start "
              f"value of the loop{start}. If the goal is false there, most likely the model is wrong. If you find it false only "
              "for totals that the loop cannot reach, the model can still be right. Then prove the whole loop in pass 2, by "
              "induction. " if about_totals(report) else "")
    return (f"Look first whether each goal can be false for {of}. If it can, most likely the model, {line}the certify line"
            f"{struct} or the program is wrong. {totals}If it is true for {every}, the tool could not show it: supply a proof in pass 2. "
            "Lean has simplified the goal, so a side of it need not be the whole result of the program or of the model.")


def _summary(report):
    if report.get("abi") == "structwrite":
        return write_run.summary(sys.modules[__name__], report)
    status, stage = report["status"], report["stage"]
    if status == "pass":
        return passed(report)
    if status == "unproved":
        return report["questions"]
    if status == "command_failed":
        if "stopped_after" in report and (stage in ("Author", CHECKER) or stage.startswith("Gen.")):
            if stage == "Author" and any(report.get(x) for x in ("wrong_type", "first_error", "value_goals")):
                # Lean had reported something before it was stopped. That comes first.
                after = report["stopped_after"]
                return (_summary({k: v for k, v in report.items() if k != "stopped_after"}) +
                        f"\nLean was then stopped from outside after {after} seconds, so other errors may be missing.")
            return STOPPED.format(report["stopped_after"])
        if stage == "Author":
            if report.get("said"):
                return hand.UNFINISHED + "\n\n" + report["said"]
            taken = report.get("taken_name")
            # In pass 2 the proof is the author's own, so the place of its first error helps. An open goal is shown anyway.
            own = report.get("own_error")
            own = "\nLean's first error:\n" + own if own and not re.match(r"\S.*: unsolved goals", own) else ""
            # Beside an open goal the name is only a second possible cause, so the goal stays in front.
            also = "\nAlso: " + taken.replace("This is probably why", "This may be why") if taken else ""
            if report.get("wrong_type"):
                model, has, needs = report["wrong_type"]
                return (f"The type of the model {model} does not fit the certify line. It is {has}, and the certify line needs "
                        f"{needs}. " + "".join(f"In your file, `{name}` stands for `BitVec {bits}`. "
                                               for name, bits in report.get("other_widths", ())) +
                        "Look first which width your function really returns, then change the certify line or the "
                        "model. If you cut the result in the model, for example with setWidth 8, the certificate is about the "
                        "cut value: 300 becomes 44. Check that this is what was asked for." + also)
            if report.get("first_error"):
                return f"Author check failed. See {report.get('author_errors', 'Author.log')}\n{report['first_error']}{also}"
            if report.get("value_goals"):
                label = ("Value goal for pass 2. " + open_goal(report)
                         if report["attempt"] == 1 else
                         "Unsolved author goal. Check the model and any value lemmas.")
                if report.get("exhausted"):
                    label = ("The default proof ran out of its budget. A shorter one leaves these goals.\n"
                             + label)
                also = struct_text.goal_bytes(report) + also
                bad = (" for a total that the loop reaches" if about_totals(report) else
                       " for such an input" if has_facts(report["value_goals"]) else "")
                more = (f"\n{report['pass2']} in the output folder is your file for pass 2. It starts where pass 1 stopped. "
                        f"If a goal can be false{bad}, find the "
                        "cause, correct it and run pass 1 again. Otherwise write the proof "
                        "in that file, directly after the steps that lead to the goal, and run it with --pass 2 and a new output folder."
                        + (" With several certify lines, each needs a proof: the file has a place for each and shows there what is open."
                           if len(report.get("symbols", ())) > 1 else "")
                        if report.get("pass2") else "")
                cut = (f"\nThe goals above are cut in the middle: one can end too early or be missing. {report['goals_cut']} in the "
                       "output folder has all of it." if report.get("goals_cut") else "")
                null = report.get("structs", {}).get("null_goals")
                return label + "\n" + report["value_goals"] + "".join(f"\n{x}" for x in (null, false_goals(report["value_goals"])) if x) + own + cut + more + also
            if report.get("program_value"):
                return ("The comparison with the model did not finish. This decides nothing: the model can be right or wrong. "
                        "Check the model against the value that the program computes, or supply a proof in pass 2.\n" + report["program_value"] + also)
            if report.get("undecided"):
                return ("The comparison with the model did not finish. This decides nothing: the model can be right or wrong. "
                        "Check the model, or supply a proof in pass 2. See " + report["author_errors"] + own + also)
            if taken:
                return f"Check failed at {stage}. {taken}"
            if hint := report.get("structs", {}).get("hint"):
                return f"Author check failed.\n{hint}\nLean's own text is in {report['author_errors']}."
            return "Author check failed. See " + report.get("author_errors", "Author.log") + own
        if stage in ("Gen.Paths", "Gen.Image", "Gen.Cases", "Gen.Witnesses"):
            if report.get("taken_name"):
                return f"Check failed at {stage}. {report['taken_name']}"
            if report.get("tool_unknown"):
                return ("Lean does not know a name in a file that the tool wrote. This is not a fault of your function or "
                        f"model, and a pass-2 proof cannot fix it. Please report it with {stage}.log.")
            if report.get("generated_timeout"):
                return (f"Tool limit or tool fault in {stage}. The checker's generated proof ran out of its budget. A long "
                        "function can cause this. So can certain instructions, even in a short function. So can a fault of "
                        "the tool in the proof it wrote. A pass-2 proof cannot fix this. If the function is long, try a "
                        "smaller one or another compiler setting: in one test gcc -O2 passed where clang did not. If it is "
                        f"short, or if that does not help, report {stage}.log to the tool owner.")
            if ranges := report.get("open_ranges"):
                tested = ["   (if " in goal for goal in ranges]
                where = " in which the test behind it is true" if any(tested) else ""
                bare = "A line without a test must hold in every round. " if any(tested) and not all(tested) else ""
                return (f"Check failed at Gen.Image. Each line below must hold in every round of the loop{where}. {bare}"
                        "The tool could not show them:\n" + "".join(f"  {goal}\n" for goal in ranges) +
                        "The tool does not use your `invariant` or `decreases` line here. So a change there does not help, and a "
                        "proof in pass 2 does not help either. Can one of these lines be false in such a round? Then a number in the "
                        "loop can wrap around, or the loop can read outside an array. Look at the program and at the certify line. "
                        "If all of them hold in every such round, this is a limit of the tool, not a fault in your file.")
            if report.get("generated_error"):
                return (f"Tool limit or tool fault in {stage}. Lean rejected the checker's generated proof. A pass-2 "
                        "proof cannot fix this. The tool may have written a wrong proof: then it is a fault of the tool, not "
                        "of your file. Or the types in the certify line may not fit the code. Check them, but change them "
                        "only if they do not say what you mean. If they are right, the program may be wrong, or it is a "
                        f"limit or a fault of the tool. Then report {stage}.log to the tool owner.")
            return (f"Build failed in {stage}. Check for a toolchain or resource failure. Report {stage}.log to the tool "
                    "owner. A pass-2 proof cannot fix this.")
    if stage == "author syntax" and status == "invalid" and report.get("by_hand"):
        return ("With --by-hand the author file may contain only def, abbrev, theorem, namespace, section, comments, one layout "
                "line and one certify line. Instead of `open`, write the full names.\n" + report["reason"])
    if stage == "author syntax" and status == "invalid":
        return ("The author file may contain only def, abbrev, theorem, namespace, section, open, "
                "comments, one layout line and the certify lines.\n" + report["reason"])
    if refused := report.get("structs", {}).get("refused"):
        return refused
    prefix = "Tool limit or unsupported input" if status == "gap" else "Check failed"
    return f"{prefix} at {stage}. {report.get('reason', '')}"


STOPPED = ("Lean was stopped from outside after {} seconds, for example by a time or memory limit on this machine. "
           "This does not say that your model or your file is wrong.")


def stopped_outside(rc, log):
    """Lean was killed (signal 9). Lean itself cannot write anything then. Lake ends with 1 and names the code of Lean in its log."""
    return rc in (137, -9) or re.search(r"(?m)^error: Lean exited with code 137$", log) is not None


def record_command(out, key, args, report):
    if key == "acceptance" and "Claim" not in report["commands"] and args[0] == "lake" and "env" in args:
        # Acceptance loads modules by name, and `lake env` builds nothing. A form that has not asked for the claims would
        # get outdated modules, or none. All that acceptance loads belongs to this target or to the generated files.
        record_command(out, "Claim", [*args[:args.index("env")], "build", "CertiFFI.Card"], report)
    path = out / (key + ".log")
    start = time.monotonic()
    with path.open("xb") as log:
        rc = subprocess.run(args, stdout=log, stderr=subprocess.STDOUT).returncode
    report["commands"][key] = dict(argv=args, rc=rc, sha256=digest(path),
                                    seconds=round(time.monotonic()-start, 2))
    text = path.read_text(errors="replace")
    if rc:
        if (key == "Author" or key.startswith("Gen.")) and stopped_outside(rc, text):
            report["stopped_after"] = round(report["commands"][key]["seconds"])
        if key.startswith("Gen."):
            errors = module_errors(text, key.replace(".", "/") + ".lean")
            report["generated_error"] = bool(errors)
            report["tool_unknown"] = tool_unknown(out, text, key)
            # Only if the first error is the timeout. A later one can follow from an earlier error, such as a
            # metavariable that a mismatch left open.
            report["generated_timeout"] = exhausted(leading_error(errors))
            if key == "Gen.Image" and "value_names" in report and (source := out / "Gen.Image.lean").is_file():
                report["open_ranges"] = open_ranges(source.read_text(), errors, report["value_names"])
        if (key == "Gen.Witnesses" and report["generated_error"] or key == "Author") and (taken := taken_name(out, key)):
            report["taken_name"] = taken
        if key in ("Author", "Goals") and (detail := author_errors(text)):
            note = out / f"{key}-errors.txt"
            note.write_text(detail + "\n", encoding="utf-8")
            report["author_errors"] = note.name
            extract, first_pass = goals_with_facts, report.get("attempt", 1) == 1
            if first_pass:
                # For scalars and structs Lean lists nothing but the variables. For records see `about_totals`.
                extract = {"values": loop_goals, **dict.fromkeys((None, "scalar", "struct", "record"), value_goals)}.get(
                    report.get("abi"), goals_with_facts)
            text = (out / "input.lean").read_text() if (out / "input.lean").is_file() else ""
            models = re.findall(r"\bmodels\s+(\S+)", text)
            if key == "Author" and not first_pass and text:
                report["own_error"] = own_error(out, detail, text, note.name)
            if key == "Author" and (wrong := wrong_type(detail, models)):
                report["wrong_type"], report["other_widths"] = wrong, other_widths(*wrong[1:], text)
            elif key == "Author" and (first := first_error(detail)):
                report["first_error"] = first
            elif "unsolved goals" in detail and (goals := extract(detail)):
                if CUT in detail:
                    report["goals_cut"] = path.name
                if first_pass and report.get("abi") in ("scalar", "array", "struct") and only_comparison(out):
                    if len(report.get("symbols", ())) > 1 and CUT not in detail:
                        goals = "\n".join(f"In certify {report['layout']}.{name}:\n{shown}" for name, shown in
                                          goals_by_function(out, _narrow(text), _over_arrays(text)).items())
                    elif report["abi"] != "array":
                        goals = low_links(goals, detail, _narrow(text))
                if report.get("abi") == "record" and (image := out / "Gen.Image.lean").is_file() and (
                        seed := re.search(r"xs\.foldl \(update key\) (\d+)$", image.read_text(), re.M)):
                    report["seed"] = int(seed[1])
                report["value_goals"] = goals
            elif "maximum number of heartbeats" in detail and report.get("abi") in ("scalar", "struct"):
                report["undecided"] = True
                if value := program_value(out, detail):
                    report["program_value"] = value
        reason = next((line for line in text.splitlines() if line.startswith("error:")
                       or ": error" in line), key)
        raise RuntimeError(f"{key} exited {rc}: {reason}")
    return text


def local_mirrors(out, report, root=Path(".")):
    """Avoid rewriting an already pinned Git remote expanded by url.*.insteadOf.

    Lake compares the manifest URL to 'git remote get-url' before checking HEAD.
    Override only that spelling, keeping Git materialization and the exact pin.
    """
    manifest = json.loads((root / "lake-manifest.json").read_text())
    packages = root / manifest.get("packagesDir", ".lake/packages")
    entries = []
    for entry in manifest["packages"]:
        if entry["type"] != "git":
            continue
        repo = packages / entry["name"]
        if not (repo / ".git").exists():
            continue

        def git(*args):
            return subprocess.check_output(["git", "-C", str(repo), *args],
                                           stderr=subprocess.DEVNULL, text=True).strip()
        try:
            if git("config", "--get", "remote.origin.url") != entry["url"]:
                continue
            url = git("remote", "get-url", "origin")
            path = Path(url)
            if (url == entry["url"] or not path.is_absolute() or not path.is_dir()
                    or str(path.resolve()) != url or git("rev-parse", "HEAD") != entry["rev"]):
                continue
        except subprocess.CalledProcessError:
            continue
        entries.append(dict(entry, url=url))
    if not entries:
        return ["lake"]
    target = out / "mirrors.json"
    write_json(target, {"schemaVersion": manifest["version"], "packages": entries})
    report["mirrors"] = digest(target)
    return ["lake", "--packages=" + str(target)]


def reached(report):
    """For each caller: the functions whose code it runs, and that the certificate assumes all of it in memory."""
    where = report.get("addresses", {})
    lines = []
    theorems = report.get("accepted", {}).get("theorems", ())
    for fn, others in report.get("reaches", {}).items():
        # Words: R3, review-citable/dr/batch2-words.md part 2 (D4130), sentences 1, 2, 4, 5 and 7.
        listed = ", ".join(f"{g} at {where[g]:#x}" if g in where else g for g in others)
        lines.append(f"{fn} calls these functions, directly or through others: {listed}. Each of them has its own "
                     f"certificate in this run. The certificate of {fn} assumes that the code of all of them is in "
                     "memory exactly as in this program file, at the same addresses. "
                     "Their results are not assumed: this run proves each of them "
                     "against its own model.\n")
        if fn not in report.get("interrupted", {}).get("symbols", ()):
            lines.append("This pass is about runs without interruption. An interruption while a called function runs "
                         "is not covered either.\n")
        # Words: attack-a548 D4155, K9 and K3.
        if fn in report.get("frames", {}):
            lines.append(f"The conditions on the stack must hold every time {fn} is called, even if it then uses no "
                         "stack and calls no other function.\n")
        # Only a theorem that accept.lean compared in this run, for this function (attack-a548 12:34Z, 1 and 3).
        met = [t for t in report.get("accepted", {}).get("satisfiable", ()) if f".Concrete.{fn}." in t]
        if met:
            # Words: review-citable-ccbd 13:08Z (final). They hold only with the check of d7853c5a in accept.lean.
            one = ", with at least one element in the array," if fn in report.get("apart", ()) else ""
            second = ", not those of the second theorem" if fn in report.get("interrupted", {}).get("symbols", ()) else ""
            lines.append(f"Lean checked that at least one start state{one} meets all conditions that the certificate of "
                         f"{fn} itself contains{second} (`{met[0]}`). The tool built that state. It is not a run of your program, "
                         "and it does not show that your callers meet the conditions. Conditions below that are not "
                         "part of the certificate, for example that no other thread changes the memory, are not "
                         "covered by this check.\n")
        elif fn in report.get("apart", ()):
            # The example with an array of one element; the empty one makes no call and has no array bytes.
            shown = [t for t in theorems if t.endswith(f".Concrete.{fn}.oneCase.witnessed")]
            if shown:
                # Words: attack-a548 11:24Z (a); boss D4164 (a): until accept.lean checks it itself.
                lines.append(f"The tool built one example state, with an array of one element, in which these "
                             f"conditions hold together ({shown[0]}). It is not a run of your program, and it does "
                             "not show that your callers meet the conditions.\n")
    return "".join(lines) or ("The certificate assumes that the code of every function that is called is in memory "
                              "exactly as in this program file, at the same addresses.\n")


def open_ranges(source, errors, names):
    """What `value_bounds.safety` could not show for a loop with values, in the names of the author. Nothing if another
    proof failed first: then the cause is a different one."""
    lines = source.splitlines()
    goals = []
    for at in re.findall(r"(?m)^(?:error: )?(?:.*/)?Image\.lean:(\d+):\d+:", errors):
        start = next((i for i in range(min(int(at), len(lines)) - 1, -1, -1) if lines[i].startswith("theorem ")), None)
        if start is None or not re.match(r"theorem range\d+_\d+ ", lines[start]):
            if not goals:
                return []
            continue
        end = next(i for i in range(start, len(lines)) if lines[i].endswith(" := by"))
        goal = lines[end].removesuffix(" := by").strip()
        # The tests of the program before this step. Without them the line can be false, also in a right loop.
        if tests := re.findall(r"\(g\d+ : (.*?)\)(?= \(g\d+ :| :$)", " ".join(line.strip() for line in lines[start:end])):
            tests = [re.sub(r"^¬\(([^=≠<≤¬∧∨]*) = ([^=≠<≤¬∧∨]*)\)$", r"\1 ≠ \2", test) for test in tests]
            goal += "   (if " + " and ".join(re.sub(r"^¬\((.*)\)$", r"not \1", test) for test in tests) + ")"
        goal = re.sub(r"\b([av]\d+)(\.toNat)?\b", lambda m: names.get(m[1], m[1]), goal)
        if goal not in goals:
            goals.append(goal)
    return goals


def leading_error(errors):
    """The first diagnostic of `module_errors`, up to the next one."""
    lines = errors.splitlines()
    starts = [i for i, line in enumerate(lines)
              if line.startswith("error:") or re.match(r"(?:.*/)?[^/]+\.lean:\d+:\d+: error", line)]
    if not starts:
        return errors
    return "\n".join(lines[starts[0]:(starts[1] if len(starts) > 1 else len(lines))])


def own_error(out, detail, text, name, limit=25):
    """Lean's first error in the author's own proof, with the line of the author's file, cut to `limit` lines."""
    whole = (out / "Author.lean").read_text() if (out / "Author.lean").is_file() else ""
    lines = hand.said(leading_error(detail), whole, text, name).split("\n")
    if len(lines) > limit:
        lines[limit:] = [f"This is only the start of it. All of it is in {name} in the output folder."]
    return "\n".join(lines)


def goal_left(report):
    """Whether pass 1 ended with an open comparison, in a form whose goal is one equation of program and model."""
    return (report["status"] == "command_failed" and report["stage"] == "Author" and report["attempt"] == 1 and
            not report.get("by_hand") and report.get("abi") in differ.FORMS and "stopped_after" not in report and
            not any(report.get(x) for x in ("wrong_type", "first_error")) and
            any(report.get(x) for x in ("value_goals", "undecided")))


def exhausted(log):
    """Tactic alternatives do not catch these two errors, so no goal is printed."""
    return "(deterministic) timeout" in log or "maximum recursion depth" in log


def show_goals(out, text, ns, lake, report, cases=None, divided={}):
    """When a default proof runs out of its budget Lean prints no goals. Ask again with the short one.

    The run has failed already. This elaborates a copy and only adds what is left to prove.
    """
    copy = out / "goals" / "Author.lean"
    copy.parent.mkdir()
    copy.write_text(author(text, ns, 1, cases, short=True, divided=divided)[0], encoding="utf-8")
    try:
        record_command(out, "Goals", [*lake, "env", "lean", "-j1", str(copy.resolve())], report)
    except RuntimeError:
        pass


def pass_two(text, ns, cases, goals, divided={}):
    """The author's file for pass 2: the steps that lead to the shown goal, then a gap for its proof."""
    source, *_ = author(text, ns, 1, cases, short=True, divided=divided)
    end = len(typed_spec._headers(text).rstrip())
    steps = source[source.index(text) + len(text):].strip().removeprefix("by ")
    shown = "\n".join("  --   " + line for line in goals.splitlines())
    return (f"{text[:end]} by{text[end:].rstrip()}\n"
            f"  -- These steps lead to what pass 1 showed. Keep them.\n  {steps}\n"
            "  -- Prove what is shown below. If it is false for some input, look at the facts that Lean lists above the\n"
            "  -- goal when you run this file: they may exclude this input. If they do not, most likely the\n"
            f"  -- program does something else than your file says. Find out why before you change anything.\n{shown}\n")


PROVE = ("  -- Prove what is shown below. If it is false for some input, look at the facts that Lean lists above the\n"
         "  -- goal when you run this file: they may exclude this input. If they do not, most likely the program\n"
         "  -- does something else than your file says. Find out why before you change anything.\n")


def goals_by_function(out, narrow=(), arrays=()):
    """The open goals of the comparison, for each certify line that has them, by the function name on that line
    without the layout, as `typed_spec.declarations` gives it."""
    errors = module_errors((out / "Author.log").read_text(errors="replace"), "Author.lean")
    text = (out / "Author.lean").read_text()
    found = {}
    for chunk in re.split(r"(?m)^(?=(?:error: )?(?:.*/)?Author\.lean:\d+:\d+:)", errors):
        at = re.match(r"(?:error: )?(?:.*/)?Author\.lean:(\d+):\d+:", chunk)
        kind, name = _declaration_at(text, int(at[1])) if at else (None, None)
        if kind != "certify":
            continue
        name = name.split(".", 1)[-1]
        if goals := goals_with_facts(chunk) if name in arrays else low_links(value_goals(chunk), chunk, narrow):
            found[name] = "\n".join(filter(None, (found.get(name), goals)))
    return found


def pass_two_many(text, ns, cases, goals, divided={}):
    """The file for pass 2 with several certify lines: ` by` after each, the steps of pass 1, and for each function
    with an open goal that goal. The user's text stays as it is around them. `goals` maps a certify name to its goals.
    """
    masked = typed_spec._headers(text)
    pieces, at = [], 0
    for view, end in declarations(text):
        open_goal = goals.get(typed_spec.declarations(view)[1][0])
        # The short form shows what is left; a function that passed needs the tactic that passed (branchy, 12:00Z).
        source, _, name, _ = _author(view[:end], ns, 1, cases, short=bool(open_goal), divided=divided)
        shown_text = view[:end]
        tactic = source[source.index(shown_text) + len(shown_text):].strip().removeprefix("by ").strip()
        steps = " ".join(line.strip() for line in tactic.split("\n"))
        require(not re.match(r"\s*by\b", masked[end:]), "pass 1 ends at models NAME without by")
        pieces.append(text[at:end] + " by\n")
        if open_goal:
            pieces.append(PROVE + "".join(f"  --   {line}\n" for line in open_goal.splitlines())
                          + "  -- These steps lead to that goal. Keep them, and write your proof after them.\n")
        else:
            pieces.append("  -- This function passed in pass 1 with these steps. Pass 2 needs them again.\n")
        pieces.append(f"  {steps}")
        at = end
    return "".join(pieces) + text[at:]


def misfit(out, text, source, start, ns, lake, report):
    """A number too large for its type can be why a proof failed. If so, name it.

    The run has failed already. This elaborates the definitions above the first certify line.
    """
    first = _DECLARATION.search(typed_spec._headers(text)).start()
    if not re.search(r"\d{3}|0[xX]|\^", text[:first]):
        return  # No number above 99, so do not spend the time.
    copy = out / "numbers" / "Author.lean"
    copy.parent.mkdir()
    copy.write_text(source[:source.index(text[:first]) + first], encoding="utf-8")
    olean = copy.with_suffix(".olean").resolve()
    command = [*lake, "env", "lean", "-j1"]
    try:
        record_command(out, "Definitions", [*command, f"--root={olean.parent}", "-o", str(olean),
                                            str(copy.resolve())], report)
        record_command(out, "numbers", [*command, "--run", str(ACCEPT), "numbers",
                                        str((out / "Author.lean").resolve()), start, ns, str(olean)], report)
    except RuntimeError:
        log = out / "numbers.log"
        answer = log.read_text(errors="replace").strip().splitlines()[-1:] if log.is_file() else []
        if answer and answer[0].startswith('{"') and '"refused"' in answer[0]:
            report["stage"] = "model"
            decision(answer[0])


def witnessed(kind, abi, rows=()):
    """The concrete uses that the generated witness module proves for one function."""
    if kind == "values":
        return abi.cases
    if kind == "hand":
        return ("scalar",)
    if kind == "map":
        return map_witnesses.kinds(abi)
    if kind == "struct":
        return struct_witnesses.cases(abi)
    fixed = {"table": ("table",), "record": ("empty", "match", "miss"), "fixed": ("fixed",),
             "overlap": ("empty", "one", "overlap"), "search": ("empty", "early", "full")}
    return fixed.get(kind) or (witness_kinds(rows, abi) if abi.length is None else ("empty", "one"))


def claim_request(kind, interfaces, names, by_hand=False):
    """What acceptance needs to compare the claims: the scalar functions, and form and widths of all others."""
    # The claim of a scalar function must be the definition that the library has for it.
    scalars = {fn for fn in names if kind is None and interfaces[fn].length is None}
    # Any other function must give the claim of the library for its form. Not every shape contains the bytes of
    # an element, the bits of the result and the bits of the numbers, so they go with it.
    widths = {}
    for fn in names:
        a = interfaces[fn]
        if kind is None and fn not in scalars:
            # A caller also needs the functions that it reaches. `run_case` adds them.
            widths[fn] = ("calls" if a.calls else "array", [a.width], 64, [])
        elif by_hand:
            widths[fn] = ("hand", [], a.result_bits, list(a.input_bits))
        elif kind == "search":
            widths[fn] = (kind, [x.width for x in a.arrays], a.result_bits, [x.bits for x in a.scalars])
        elif kind in ("table", "struct"):
            widths[fn] = (kind, [], a.result_bits, [])
        elif kind in ("values", "fixed", "map", "overlap", "record"):
            widths[fn] = ("loop" if kind == "values" else kind, [], 64, [])
    return scalars, widths


KEPT = 18    # x18 to x30 belong to the caller or the platform. `Claim.Kept` itself has no bound.


def checked_calls(request, called, code):
    """What acceptance needs before it states a claim with calls: the same for scalar and array callers.

    The functions that a caller reaches come from the call graph of the program file, and the code of each was read
    from that file (`call_graph.loaded`). An array caller also needs an example state with an array and a stack in
    Gen.Witnesses, so that its premises can be met. accept.lean checks all of this again.
    """
    for item in request:
        listed = item["scalar"]["reaches"] if "scalar" in item else item.get("reaches")
        calls = item.get("widths", ("",))[0] == "calls"
        require(calls or "reaches" not in item, f"{item['symbol']}: only a caller with an array lists the functions "
                                                "that it reaches there. Report this to the tool owner")
        if calls:
            require(listed is not None, f"{item['symbol']}: the request does not say which functions it reaches. "
                                        "Report this to the tool owner")
            require(item["cases"], f"{item['symbol']}: Gen.Witnesses has no example state with an array and a stack "
                                   "for it, so nothing shows that its premises can be met. Report this to the tool owner")
        if listed is not None:
            call_graph.loaded(item["symbol"], listed, called, code)


def kept_at_most(claims):
    """Every claim keeps x18 to x30. accept.lean tries no kept above 18; this is a second look at its answer."""
    for claim in claims:
        for kept in re.findall(r"keeps x(\d+) to x30", claim):
            require(int(kept) <= KEPT, f"{claim.split(':')[0]}: the claim keeps x{kept} to x30 only. Every claim must "
                                       f"keep x{KEPT} to x30. Report this to the tool owner")


def run_case(elf, source_file, attempt, out, ns, gen, result, by_hand=False):
    checker = None
    try:
        text = source_file.read_bytes().decode("utf-8")
        result["author_lines"] = text.count("\n") + (not text.endswith("\n"))
        result["stage"] = "declaration"
        line = request_text.misplaced(text)
        require(not line, f"author file line {line}: a line with {request_text.MARK} belongs to the request, and the "
                "request stands at the top of the file, from line 1 on and without a gap")
        if by_hand and (write_run.declared(text) or struct_spec.declared(text)):
            # Before the other ways: they do not know this option.
            result["structs"] = dict(function=struct_text.function(text))
            raise ValueError(hand.NUMBERS)
        if write_run.declared(text):
            return write_run.run(sys.modules[__name__], elf, source_file, text, attempt, out, ns, gen, result)
        if struct_spec.declared(text):
            # Decided before the header is read, so that a refused header names its function too.
            result["structs"] = dict(function=struct_text.function(text))
        if by_hand:
            text = hand.without_by(text, typed_spec._headers(text))
        unproved = by_hand and not _PROVED.search(typed_spec._headers(text))
        source, layout, names, arr = author(text, ns, 1 if unproved else attempt)
        require(not (why := other_reading(text)), why)
        name = names[-1]
        kind = form(text) if len(names) == 1 else None
        if by_hand:
            require(len(names) == 1, "with --by-hand the file can have only one certify line")
            require(kind is None, "with --by-hand leave the loop line out; the tool finds the loops itself")
            require(not (why := hand.refuse(interfaces_for(text, kind)[1][name])), why)
            kind, result["by_hand"] = "hand", True
            if unproved:
                result["stage"] = "generate"
                model = re.search(r"\bmodels\s+([A-Za-z_][A-Za-z_0-9.]*)", typed_spec._headers(text))[1]
                result.update(status="unproved", symbols=list(names), questions=hand.questions(elf, text, model))
                return None
        # `abi` selects the conditions in the summary. With several functions these are
        # the conditions of all of them, so one array argument is enough for "array".
        result.update(symbols=list(names), layout=layout, abi=kind or ("array" if arr else "scalar"))
        if len(names) == 1:
            result["symbol"] = name
        elif arr:
            result["scalar_functions"] = [fn for fn, a in interfaces_for(text, kind)[1].items() if a.length is None]

        if kind == "table":
            _, roles = table_spec.interfaces(text)
            _, count, pages = table_spec.footprint(roles[name].tables)
            result["table_bytes"], result["table_pages"] = count, pages
            unit = "byte" if count == 1 else "bytes"
            page = "page" if pages == 1 else "pages"
            result["witness_bytes"] = f"The concrete table witness checks {count} {unit} on {pages} {page}."

        def put(module, data):
            file = gen.joinpath(*module.split(".")).with_suffix(".lean")
            file.parent.mkdir(parents=True, exist_ok=True)
            with file.open("xb") as stream:
                stream.write(data)
            (out / (module+".lean")).write_bytes(data)
            result["sources"][module] = digest(file)

        def build(module):
            result["stage"] = module
            record_command(out, module, [*lake, "build", ns+"."+module], result)

        def ask(key, *args):
            """Run the checker as a program. It never elaborates the author's file."""
            # The first question still runs from the text, while the same text is compiled for the others.
            try:
                command = [*lake, "env", "lean", "-j1", "--run", str(ACCEPT), *args] if key == "syntax" else (
                    checker.question(*args))
            except CheckerError:
                result["stage"] = CHECKER
                raise
            try:
                log = record_command(out, key, command, result)
            except RuntimeError:
                decision((out / (key+".log")).read_text(errors="replace"))
                raise
            return decision(log)

        if kind is None:
            _, interfaces = interfaces_for(text, kind)
            result["frames"] = {fn: a.frame for fn, a in interfaces.items() if getattr(a, "frame", 0)}
            result["apart"] = [fn for fn, a in interfaces.items() if getattr(a, "calls", False)]

        if kind == "struct":
            _, interfaces = interfaces_for(text, kind)
            result["structs"].update(struct_text.record(name, interfaces[name]), rustc=struct_text.names_rustc(elf))
            require(not (why := struct_spec.exchanged(text)), why)
        if kind in (None, "struct") and attempt == 1:
            result["stage"] = "generate"
            source, *_ = author(text, ns, attempt, certification.cases(elf, text),
                                 divided=certification.divided(elf, text))
        # Both the conditional proof and its concrete uses must be generatable
        # before we ask Lake for the first dependency, even on a cold checkout.
        result["stage"] = "generate"
        if kind == "values":
            _, interfaces = value_loop.interfaces(text)
            abi = interfaces[name]
            fn = linked.load_image(elf, [name])[name]
            program = certification.plan(fn, abi)
            segments = value_trace.visits(program, abi)
            preview = value_trace.preview(program, abi, segments)
            result["preview"] = preview.render(abi, "")
            result["value_array"] = arr
            result["value_names"] = {f"{kind}{i}": label for kind, labels in (
                ("a", [label for label, *_ in abi.arguments]), ("v", abi.values)) for i, label in enumerate(labels)}
            modules = certification.value_modules(ns, layout, fn, abi, program)
        else:
            modules = certification.generate(elf, source, ns, by_hand=by_hand)
        result["stage"] = "witness generation"
        full = certification.generate(elf, source, ns, author_module=ns+".Author", by_hand=by_hand)
        require(all(full[k] == v for k, v in modules.items()), "nondeterministic generation")
        if kind == "struct":
            result["structs"]["unread"] = struct_text.unread(interfaces[name], full["Image"])
        if kind is None and known_call.LIBRARY in full["Image"]:
            result["calls"] = True
        put("Author", source.encode())
        for key, body in full.items():
            put("Gen."+key, body.encode())
        result["stage"] = "toolchain"
        for tool in ("lake", "lean"):
            record_command(out, tool, [tool, "--version"], result)
        lake = local_mirrors(out, result)
        # The parser needs only the small module that declares layout and certify.
        result["stage"] = "author syntax"
        start = str(user_text.begin(text.encode(), source.encode(), ns, attempt))
        rendered = str((out / "Author.lean").resolve())
        record_command(out, "Certify", [*lake, "build", READERS.get(kind, CERTIFY)], result)
        checker = Compiled(ACCEPT, out / "acceptance", lake)
        reading = ask("syntax", "syntax", rendered, start, READERS.get(kind, CERTIFY), *(["hand"] if by_hand else []))
        syntax, result["stage"] = result["stage"], CHECKER
        checker.finish(result)  # Before any code of the author runs.
        result["stage"] = syntax
        check_reading(text, reading)
        result["stage"] = "copy of the author file"
        result["proofs"] = reading.get("proofs")
        result["author"] = user_text.files(source_file, out, ns, attempt, result["proofs"])
        if attempt == 2:
            result["proof_size"] = proof_size(source, result["proofs"], reading["theorems"])
        result["stage"] = "declaration"
        elsewhere = [why for line in reading["certify"] if (why := other_result(text, line))]
        require(not elsewhere, ". ".join(elsewhere) + ".")  # Without this line it is a warning on the pass.
        for module in ("Gen.Paths", "Gen.Image"):
            build(module)
        try:
            build("Author")
        except RuntimeError:
            # The last attempts for tables and structs are only for goals that stay open otherwise. They must not hide one.
            # Only with one certify line: `goals_by_function` does not read the log of the second run.
            scalar = kind is None and not arr and len(names) == 1
            if ((scalar or kind in ("values", "table", "struct")) and attempt == 1 and "value_goals" not in result and
                    exhausted(module_errors((out / "Author.log").read_text(errors="replace"), "Author.lean"))):
                result["exhausted"] = True
                show_goals(out, text, ns, lake, result, certification.cases(elf, text) if scalar or kind == "struct" else None,
                           certification.divided(elf, text) if scalar else {})
            misfit(out, text, source, start, ns, lake, result)
            if by_hand and "author_errors" in result:
                result["said"] = hand.said((out / result["author_errors"]).read_text(errors="replace"),
                                           (out / "Author.lean").read_text(), text, result["author_errors"])
            if kind == "struct" and result.get("value_goals"):
                result["structs"]["bytes"] = struct_text.shown_bytes(interfaces[name], result["value_goals"])
                if "author_errors" in result and attempt == 1 and not by_hand:  # Else the proof is the author's own.
                    result["structs"]["null_goals"] = struct_text.null_goals(
                        interfaces[name], (out / result["author_errors"]).read_text(errors="replace"), result["value_goals"])
            elif kind == "struct" and "author_errors" in result:
                result["structs"]["hint"] = struct_spec.field_hint(text, (out / result["author_errors"]).read_text())
            # Not if a number does not fit its type, or if a lemma of the author is open: the file says that the
            # program differs from the model.
            # With several certify lines, also for a caller and an array (D4122): each line gets its own proof.
            several = len(names) > 1
            if ((kind == "struct" and not several or kind is None and (several or not arr))
                    and attempt == 1 and result.get("value_goals")
                    and only_comparison(out)):
                cases, divided = certification.cases(elf, text), certification.divided(elf, text)
                second = (pass_two_many(text, ns, cases, goals_by_function(out, _narrow(text), _over_arrays(text)), divided) if several else
                          pass_two(text, ns, cases, full_goals(out, _narrow(text)), divided)).encode()
                whole = user_text.HEAD.format(ns).encode() + second
                (out / "pass2.lean").write_bytes(whole)
                try:
                    spans = ask("pass2", "syntax", str((out / "pass2.lean").resolve()),
                                str(user_text.begin(text.encode(), whole, ns, 2)), READERS.get(kind, CERTIFY))["proofs"]
                except CheckerError:
                    raise
                except (RuntimeError, ValueError):
                    spans = []  # Lean cannot read the file. The next line says whose fault this is.
                try:
                    (user_text.offered_many if several else user_text.offered)(source_file.read_bytes(), whole, ns,
                                                                                spans)
                except ValueError:
                    result["stage"] = "file for pass 2"
                    raise
                result["pass2"] = "Author-pass2.lean"
                (out / result["pass2"]).write_bytes(second)
            raise
        # Read the words again with the library's notation, and inspect the elaborated model.
        result["stage"] = "model"
        again = ask("model", "model", rendered, start, ns, *(["hand"] if by_hand else []))
        result["shown"] = again.pop("shown")
        parameters, result["unsure"] = again.pop("parameters"), elsewhere + again.pop("unsure")
        calls, second = again.pop("calls", None), again.pop("rebound", None)
        meaning = again.pop("meaning", None)
        try:
            result.update(from_compiled(text, meaning, result))
        except Exception:  # D4045: a note never changes a verdict. The search in the text stays.
            pass
        result["unsure"] += unread_names((out / "Author.log").read_text(errors="replace"), text, user_text.lines(
            text.encode(), source.encode(), ns, attempt, result["proofs"], reading["theorems"]))
        require(again == reading, "the library changes how the author file is read")
        result["reordered"] = [(model, *order) for model, certify, names in
                               zip(reading["models"], reading["certify"], parameters, strict=True)
                               if (order := reordered(certify, names))]
        result.update(name_hints(reading["models"], reading["certify"], parameters, calls, second))
        build("Gen.Cases")
        build("Gen.Witnesses")
        result["stage"] = "acceptance"
        _, interfaces = interfaces_for(text, None if by_hand else kind)
        rows = {}
        if kind is None:
            rows = {fn: f.rows for fn, f in linked.load_image(elf, interfaces).items()}
            result["lookups"] = [fn for fn in names if len(witnessed(kind, interfaces[fn], rows[fn])) == 2
                                 and interfaces[fn].length is None]
        request = [dict(symbol=fn, model=model, shape=declared_shape(interfaces[fn]),
                        cases=[k if kind == "struct" else k+"Case"
                               for k in witnessed(kind, interfaces[fn], rows.get(fn, ()))])
                   for fn, model in zip(names, reading["models"], strict=True)]
        scalars, widths = claim_request(kind, interfaces, names, by_hand)
        if scalars or widths:
            record_command(out, "Claim", [*lake, "build", CLAIM, INTERRUPTED_CLAIM, *([ARRAY_CALLS] if any(
                form == "calls" for form, *_ in widths.values()) else [])], result)
        called = {}
        if scalars or any(form == "calls" for form, *_ in widths.values()):
            called = {fn: f.calls for fn, f in linked.load_image(elf, interfaces).items()}
            result["bl_targets"] = sorted({call.callee for calls in called.values() for call in calls if not call.tail})
            result["reaches"] = {fn: call_graph.reaches(called, fn) for fn in names if call_graph.reaches(called, fn)}
        for item in request:
            if item["symbol"] in scalars:
                a = interfaces[item["symbol"]]
                item["scalar"] = dict(bits=a.input_bits, result=a.result_bits,
                                      reaches=call_graph.reaches(called, item["symbol"]))
            elif item["symbol"] in widths:
                item["widths"] = widths[item["symbol"]]
                if item["widths"][0] == "calls":
                    item["reaches"] = call_graph.reaches(called, item["symbol"])
        # Read the program file again with a reader of its own, and let the kernel compare.
        seen, code = elfwords.read(elf, names)
        require(seen == json.loads((out / "before.json").read_text())["elf"], "the program file changed")
        for item in request:
            item["code"] = code[item["symbol"]]
        checked_calls(request, called, code)
        accepted = ask("acceptance", "accept", ns, layout, json.dumps(request))
        require(accepted["code"] == list(names), "not every function was compared with the program file")
        # message-4: the pass names each function with the address that Lean compared (R3 067f).
        result["addresses"] = {fn: code[fn][0] for fn in names}
        for fn in names:
            require(code[fn][0] >= LOWEST, low_address(fn, code[fn][0]))
        if any(shifts_at_run_time(code[fn][1]) for fn in names):
            result["shifts"] = True
        result["division"] = division([w for fn in names for w in code[fn][1]])
        compared, left = ([c.split(":")[0] for c in accepted[k]] for k in ("claims", "unclaimed"))
        require(sorted(compared + left) == sorted(names) and [fn for fn in names if fn in compared] == compared,
                "the tool did not compare every generated claim with the library. This is a fault of the tool, not of "
                "your file. Report this to the tool owner")
        # Every form has a claim in the library. If the request forgets one, the run must not pass.
        require(not left, "the tool found a function whose claim was not compared with the library, and "
                "did not expect that. Report this to the tool owner")
        kept_at_most(accepted["claims"])
        require([x["symbol"] for x in accepted["limits"]] == list(names),
                "the tool did not look for a limit on instructions for every function. Report this to the tool owner")
        require([x["symbol"] for x in accepted["interrupted"]] == list(names),
                "the tool did not look for a result about interrupted calls for every function. Report this to the tool owner")
        result["interrupted"] = interrupts.report(accepted["interrupted"], certification.listings(elf, text, names))
        if "mirrors" in result:
            require(digest(out / "mirrors.json") == result["mirrors"], "local mirror options changed")
        require(accepted["certificates"] == [
            dict(theorem=f"{layout}.{r['symbol']}.certified", model=r["model"]) for r in request],
            "unexpected certificate or model")
        theorems = {t for r in request for t in (f"{layout}.{r['symbol']}.certified", *(
            f"{ns}.Concrete.{r['symbol']}.{case}.witnessed" for case in r["cases"]))}
        require(set(accepted["theorems"]) == theorems, "unexpected theorem inventory")
        accepted["interface"] = reading["certify"]
        result.update(stage="complete", status="pass", accepted=accepted)
        # `main` calls this after its last check. It only tells the author where numbers wrap.
        return lambda: wraps.look(out, text, reading["models"], lake)
    except RuntimeError as exc:
        result.update(status="command_failed", reason=str(exc))
    except (ValueError, NotImplementedError) as exc:
        status = "gap" if result["stage"] in ("generate", "witness generation") else "invalid"
        if isinstance(exc, Gap):
            result["gap"] = dict(word=exc.word, instruction=exc.tag, phase=exc.phase,
                                 paths=[dict(kind=p.kind, words=list(p.words)) for p in exc.paths])
        reason = f"{type(exc).__name__}: {exc}{vector(str(exc))}"
        if status == "gap":
            reason = f"Generation stopped before checking the value proof. {reason}"
            if isinstance(exc, Gap) and len(result.get("symbols", ())) == 1:
                try:
                    fn, = result["symbols"]
                    reason = and_then(reason, narrow_count(text, elfwords.read(elf, [fn])[1][fn][1]))
                except (OSError, ValueError):
                    pass  # Only an explanation is missing.
        result.update(status=status, reason=reason)
        if "structs" in result:
            result["structs"]["refused"] = struct_text.refusal(exc, result["stage"], elf,
                                                              result["structs"]["function"])
    finally:
        if checker:
            checker.end()


def inventory(elf, author_file, out, label):
    def git(*args):
        return subprocess.check_output(["git", *args])
    tracked = git("ls-files", "-s", "-z")
    (out/(label+".index")).write_bytes(tracked)
    tools = {str(p): digest(p) for p in sorted(Path("tools/walk_gen").rglob("*"))
             if p.is_file() and "__pycache__" not in p.parts}
    for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        tools[name] = digest(Path(name))
    result = dict(head=git("rev-parse", "HEAD").decode().strip(),
                  index=sha256(tracked).hexdigest(), tools=tools,
                  tracked_status=git("status", "--porcelain", "--untracked-files=no").decode(),
                  elf=digest(elf), author=digest(author_file))
    write_json(out/(label+".json"), result)
    return result


def prepare_folder(folder, out):
    """Preserve a previous interrupted run while holding the checkout lock."""
    require(not folder.is_symlink() and folder.resolve() == folder.absolute(),
            "refusing a linked source directory")
    if folder.exists():
        require(folder.is_dir(), "expected a generated source directory")
        require(not subprocess.check_output(["git", "ls-files", "-z", "--", str(folder)]),
                "refusing to move tracked sources")
        allowed = {"Author.lean", "Gen/Paths.lean", "Gen/Image.lean", "Gen/Cases.lean", "Gen/Witnesses.lean", "Gen/Types.lean", "Gen/Proof.lean"}
        for path in folder.rglob("*"):
            name = path.relative_to(folder).as_posix()
            require(not path.is_symlink() and ((name == "Gen" and path.is_dir()) or
                    (name in allowed and path.is_file())), f"unexpected source entry {name}")
        shutil.move(str(folder), str(out / "interrupted"))
    folder.mkdir()


def compiled_folders(top):
    """Where Lake puts what it compiles from the generated module folder `top`."""
    return [Path(".lake/build", kind, "CertiFFI/Programs", top) for kind in ("lib/lean", "ir")]


def through_link(path):
    return any(place.is_symlink() for place in (path, *path.parents))


def clear_compiled(places, stood, modules):
    """Remove what this run compiled from its own `modules`. Return each folder that stays, with the reason.

    `stood` holds the folders that were there before the run. A folder goes as a whole or not at all: one entry
    that does not belong to a module of this run, and all of it stays."""
    files = {module.replace(".", "/") for module in modules}
    folders = {parent.as_posix() for file in files for parent in Path(file).parents}
    left = []
    for place in places:
        try:
            if not place.exists() and not place.is_symlink():
                continue
            if through_link(place):
                left.append((place, "a link leads there"))
            elif place in stood:
                left.append((place, "it was there before this run"))
            else:
                entries = sorted(place.rglob("*"), reverse=True)  # What is in a folder comes before the folder.
                names = {entry: entry.relative_to(place) for entry in entries}
                strange = [name for entry, name in names.items() if entry.is_symlink() or not (
                    name.as_posix() in folders if entry.is_dir() else
                    entry.is_file() and name.suffix and name.as_posix().split(".")[0] in files)]
                if strange:
                    left.append((place, f"this run did not make {strange[-1]}"))
                    continue
                for entry in entries:
                    entry.rmdir() if entry.is_dir() else entry.unlink()
                place.rmdir()
        except OSError as exc:  # Clearing up never changes a verdict.
            left.append((place, f"it could not be cleared, {type(exc).__name__}"))
    return left


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--author", type=Path, required=True)
    parser.add_argument("--elf", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--head", required=True)
    # Old commands and scripts still have it.
    parser.add_argument("--interrupted", action="store_true", help=argparse.SUPPRESS)
    parser.add_argument("--pass", dest="attempt", type=int, choices=(1, 2), default=1)
    parser.add_argument("--by-hand", action="store_true",
                        help="you prove the questions about values yourself. Without a proof in the file the tool writes the questions. "
                        "With a proof it checks the proof.")
    opts = parser.parse_args()
    if opts.by_hand:
        opts.attempt = 2
    elf, user, out = opts.elf.resolve(), opts.author.resolve(), opts.out.resolve()
    require(Path("lakefile.toml").is_file(), "run at checkout root")
    require(not out.is_relative_to(Path.cwd()), "keep evidence outside the checkout")
    out.mkdir(parents=True, exist_ok=False)
    result = dict(argv=sys.argv, python=sys.version, attempt=opts.attempt, commands={},
                  sources={}, stage="inventory", status="error")
    owned, left = False, []
    lock = Path("lakefile.toml").open("rb")
    try:
        # First of all, so that every refusal shows the request. `user_text.files` compares this copy after the run.
        words = user.read_bytes() if user.is_file() else None
        result["request"] = request_text.read(words)
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise RuntimeError("another matrix run is active in this checkout") from None
        before = inventory(elf, user, out, "before")
        require(before["head"] == opts.head and not before["tracked_status"], "wrong or dirty checkout")
        (out/"input.lean").write_bytes(words)
        result["files"] = dict(elf=elf.name, elf_sha256=before["elf"], author=user.name,
                               author_sha256=before["author"], head=before["head"],
                               local=bool(before["tracked_status"]))
        try:
            result["unsigned"] = unsigned(user.read_text())
        except Exception:  # D4045: a note never changes a verdict.
            result["unsigned"] = ""
        try:
            result["divides"] = divides(user.read_text())
        except Exception:  # D4045: a note never changes a verdict.
            result["divides"] = False
        try:
            result["signs"] = sign_notes(user.read_text())
        except Exception:  # D4045: a note never changes a verdict.
            result["signs"] = []
        try:
            result["rounds"] = divides_integers(user.read_text())
        except Exception:  # D4045: a note never changes a verdict.
            result["rounds"] = False
        try:
            result["own"] = own_lines(user.read_text())
        except Exception:  # D4045: a note never changes a verdict.
            result["own"] = []
        key = before["author"]
        top = "Matrix"+sha256(key.encode()).hexdigest()[:20]
        folder = Path("CertiFFI/Programs")/top
        prepare_folder(folder, out)
        places = compiled_folders(top)
        stood = {place for place in places if place.exists() or place.is_symlink()}
        owned = True
        ns = "CertiFFI.Programs."+top
        result["namespace"] = ns
        note = run_case(elf, user, opts.attempt, out, ns, folder, result, opts.by_hand)
        for module, expected in result["sources"].items():
            path = folder.joinpath(*module.split(".")).with_suffix(".lean")
            require(digest(path) == digest(out/(module+".lean")) == expected, "generated file changed")
        if result["status"] == "pass":
            # Once more with the path of the command line, whatever run_case did with its own.
            again = (digest(opts.author) if result.get("abi") == "structwrite" else
                     user_text.files(opts.author, out, ns, opts.attempt, result["proofs"]))
            require(again == result["author"], "the author file changed")
        require(inventory(elf, user, out, "after") == before, "source or inputs changed")
        if note and result["status"] == "pass":
            result["wraps"] = note()
        if result["status"] == "command_failed" and result["stage"] == "Author":
            # The next steps take up to a minute. Whoever stops the tool then still has the result.
            write_json(out / "result.json", result)
        if goal_left(result):
            # After the verdict and the last check. It only tells the author more about the goal.
            result["differ"] = differ.look(out, result["commands"]["Author"]["argv"], unproved(out))
        if (result["status"] == "command_failed" and result["stage"] == "Author" and result.get("value_goals") and not
                any(result.get(x) for x in ("by_hand", "wrong_type", "first_error", "stopped_after", "goals_cut"))):
            result["alone"] = alone.write(out, result["author_errors"], result["commands"]["Author"]["argv"])
        if result["status"] == "pass" and result.get("abi") == "structwrite":
            # Only here, after every check: a form that is not fully reviewed ends with a status of its own.
            result["status"] = write_run.PROVISIONAL
    except Exception as exc:
        result.update(status="error", reason=f"{type(exc).__name__}: {exc}")
    finally:
        if owned:
            for file in folder.rglob("*.lean"):
                if file.is_file() and file.resolve().is_relative_to(folder.resolve()):
                    file.unlink()
            for child in (folder / "Gen", folder):
                if child.is_dir() and not any(child.iterdir()):
                    child.rmdir()
            # Before the lock is given back: no other run of this checkout can be compiling now.
            left = clear_compiled(places, stood, result["sources"])
        lock.close()
        if result["status"] not in ("pass", write_run.PROVISIONAL):
            # A late failure must not leave an entry that reads like a certificate.
            result.pop("accepted", None)
            (out/"acceptance.log").unlink(missing_ok=True)
        # `accepted` stays a sign of a pass, also for a script that does not look at the status.
        provisional = result["status"] == write_run.PROVISIONAL
        write_json(out/"result.json", {"checked" if provisional and k == "accepted" else k: v for k, v in result.items()})
    print(summary(result))
    for place, why in left:
        print(f"The folder {place} with compiled files stays: {why}.")
    if opts.interrupted:
        print("--interrupted is no longer needed: every run looks for this theorem.")
    # 2 is a wrong option. A script that waits for 0 does not take a provisional result for a pass.
    return {"pass": 0, write_run.PROVISIONAL: 3}.get(result["status"], 1)


if __name__ == "__main__":
    raise SystemExit(main())
