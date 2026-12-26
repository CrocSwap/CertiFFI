# SPDX-License-Identifier: Apache-2.0
"""Interrupted calls: which instructions may be cut off and started again, and the two worked examples.

A run of the tool proves nothing here. Acceptance builds the theorem from the claim of the library (`Limits.interrupted`
in accept.lean). `report` only names the instruction, if there is no theorem. `emit` writes `f.interrupted` beside
`f.certified` for the examples PageOne and CallerDemo.

The statement is read from the generated `Spec`, so it has the same entry conditions
and the same result for every form. It adds the conditions for interrupted runs.
`Gen.Interrupted` imports the author's file, `Gen.Retry` does not. The author's file does not change.
"""
from dataclasses import dataclass
import re

from ..encodings import require
from ..render import operand
from .certification import section
from .linked import _ident
from .transfer import memory

LIBRARY = "CertiFFI.Card.Entry.CallSafety.RetryPlan"
# Imported only for a function that calls another one.
CALLS = "CertiFFI.Card.Entry.CallSafety.RetryCalls"
# The forms with a retry proof in `replay_row`. A form that is not listed is refused by name.
PLAIN = frozenset("""
    addImm subImm subsImm addsImm addShift subShift subsShift addsShift addExtend subExtend subsExtend addsExtend
    adc adcs sbc sbcs madd msub umulh smulh umaddl smaddl udiv sdiv orn bic andShift orr eorShift eonShift andsShift bicsShift
    andImm andsImm eorImm orrImm ubfm sbfm bfm extr rev rbit rev16 lslv lsrv asrv rorv movz movk movn
    csel csinc csinv csneg ccmpReg ccmpImm ccmnImm adr adrp nop
    ret condBranch cbz cbnz tbz tbnz jump bl""".split())
MEMORY = frozenset("""
    ldp ldpPost ldpPre stp stpPre stpPost ldrU strU ldrPost strPost strPre ldrPre ldur stur
    ldrbU strbU ldrbPost strbPost sturb sturh ldurb ldurh ldrhU strhU ldrhPost strhPost
    ldrbPre ldrhPre strbPre strhPre
    ldrsbU ldrshU ldrswU ldursb ldursh ldursw
    ldrReg strReg ldrbReg strbReg ldrhReg strhReg ldrsbReg ldrshReg ldrswReg""".split())
# Recorded forms without a retry proof yet, refused by name on purpose: the signed loads that advance the pointer.
NO_RETRY = frozenset(("ldrsbPost", "ldrshPost", "ldrswPost"))
# One load of 4 or 8 bytes is replayed at any alignment. All others need their element size.
UNALIGNED = frozenset(("ldrU", "ldur"))


@dataclass(frozen=True)
class Missing:
    """Why there is no interrupted result: one instruction, in this function or one it reaches."""
    function: str
    word: int
    instruction: str
    reason: str


def _reached(fn, functions):
    """All functions below this one. Only a function with calls needs the call modules."""
    if not getattr(fn, "calls", ()):
        return ()
    from .witnesses import _reached as below
    return below(fn, functions)


def row_gap(row, width):
    """None if the row has a retry proof at this alignment, else the reason."""
    if row.tag in PLAIN:
        return None
    if row.tag not in MEMORY:
        return "no retry proof for this instruction"
    size = memory(row)[1]
    if width % size == 0 or row.tag in UNALIGNED:
        return None
    return f"no retry proof for {size}-byte elements at alignment {width}"


# The table `retryOk` in CertiFFI/Card/Entry/CallSafety/RetryLookup.lean. A load of 4 or 8 bytes may lie at any address.
LOOKUP = PLAIN | MEMORY | NO_RETRY


def no_entry(row, width):
    """None if `retryOk` accepts the row at this alignment, else the reason."""
    if row.tag in PLAIN:
        return None
    if row.tag not in LOOKUP:
        return "the tool can't show yet that this instruction may be cut off and started again"
    size = memory(row)[1]
    if row.tag.startswith("ldr") or row.tag.startswith("ldur"):
        size = size if size == 2 else 1
    elif row.tag.startswith("ldp"):
        size = size if size == 4 else 1
    if width % size:
        return (f"the tool can't show yet that this instruction may be cut off and started again: it accesses {size}-byte "
                f"elements, and the certificate gives an alignment of {width}")
    return None


def report(answers, functions):
    """What acceptance found: the functions with a theorem, and for each other one the instruction or the reason."""
    out = dict(symbols=[x["symbol"] for x in answers if "why" not in x], missing={})
    for x in answers:
        if "why" in x:
            gap = missing(functions[x["symbol"]], functions, no_entry)
            out["missing"][x["symbol"]] = vars(gap) if gap else dict(
                function=x["symbol"], reason="the tool did not find this theorem. This is a gap in the tool, not a fault "
                "found in your function", lean=x["why"])
    return out


def missing(fn, functions, row_gap=row_gap):
    """The first instruction without a retry proof, in the function and all it reaches."""
    for f in (fn, *(functions[n] for n in _reached(fn, functions))):
        for i, (row, width) in enumerate(zip(f.rows, f.widths, strict=True)):
            if (reason := row_gap(row, width)) is not None:
                return Missing(f.name, i, f"{f.words[i]:#010x}, {row.tag}", reason)
    return None


SPEC = re.compile(
    r"^def Spec \(img : (?P<image>[^()]+)\) \(shape : (?P<shape>[^()]+)\) \(f : (?P<domain>[^\n]+)\) : Prop :=\n"
    r"  shape = abi ∧ ∀ \(plan : AccessPlan\) \(E : Env\) \(s : State\)(?P<binders>[^,\n]*),\n"
    r"(?P<entry>.*?)\n"
    r"    ∃ (?P<count>n )?dst, Run E (?P<cost>[^\n]+?) s dst ∧\s+"
    r"Recorded plan E (?P<scope>[^\n]+) (?P=cost) s dst ∧\n"
    r"\s+dst\.regs\._PC = E\.ret ∧\s+(?P<result>.*?)\n(?=\n|end )", re.M | re.S)
# These names are bound around the form's own inputs.
OWN = ("launch", "declared", "kernel")
# The interrupted statement needs these four, in this order, as the proof uses them by position.
FIRST = re.compile(r"(?:Loaded|Linked) img plan E\0E\.Safe\0CodeDet E\.code\0At E \(site img 0\) s\Z")


def premises(text):
    """Split `A → B → … →` at the outer arrows."""
    parts, depth, start = [], 0, 0
    for i, c in enumerate(text):
        depth += (c in "([{⟨") - (c in ")]}⟩")
        require(depth >= 0, "unbalanced entry conditions")
        if c == "→" and not depth:
            parts.append(text[start:i].strip())
            start = i + 1
    require(depth == 0 and not text[start:].strip() and all(parts), "unexpected entry conditions")
    return parts


@dataclass(frozen=True)
class Statement:
    shape: str
    domain: str
    names: tuple
    binders: str
    entry: tuple
    counted: bool
    scope: str
    result: str


def statement(body, name):
    """Read the one public `Spec` of a function. Any other layout is an error of the tool."""
    found = [m for m in SPEC.finditer(body + "\nend ")]
    require(len(found) == 1 and len(re.findall(r"^def Spec\b", body, re.M)) >= 1,
            f"{name}: expected one public Spec")
    m = found[0]
    names = tuple(n for group in re.findall(r"\(([^:()]+) :", m["binders"]) for n in group.split())
    require(not set(OWN) & set(names), f"{name}: an input has a reserved name")
    entry = tuple(premises(m["entry"]))
    require(FIRST.match("\0".join(entry[:4])), f"{name}: unexpected first entry conditions")
    require(m["result"].count("dst"), f"{name}: unexpected result")
    return Statement(m["shape"], m["domain"], names, m["binders"].strip(), entry,
                     m["count"] is not None, m["scope"], m["result"])


def _rows(fn):
    """One proof for each distinct row, and the table that uses them."""
    seen, proofs, table = {}, [], []
    for i, (row, width) in enumerate(zip(fn.rows, fn.widths, strict=True)):
        key = operand(row), width
        if key not in seen:
            seen[key] = len(seen)
            # The save of a pair is listed at 16 bytes for SP. `replay_row` proves it at 8.
            proof = "RetryPlan.ofHalf (by replay_row)" if row.tag == "stpPre" and width == 16 else "by replay_row"
            proofs.append(f"theorem retry{seen[key]} : CT0ReplayPlan.Replayable ({key[0]}) {width} := {proof}")
        table.append(f"  | {i}, _ => fun h => retry{seen[key]} h")
    n = len(fn.rows)
    return "\n".join(proofs) + f"""

theorem rows : ∀ i < listing.count, Interrupted.Retry (listing.op i) (width i)
{chr(10).join(table)}
  | _ + {n}, h => absurd h (by simp [listing])

theorem retries : RetryPlan.Retries accessPlan := RetryPlan.ofRows rows
"""


def _function(fn, functions, body, namespace, layout):
    s = statement(body, fn.name)
    reached = _reached(fn, functions)
    plan, retries = "accessPlan", "retries"
    if reached:
        # The joint plan lists the caller first, then the functions it reaches.
        order = re.search(r"^def jointPlan : AccessPlan := (.+)$", body, re.M)
        require(order, f"{fn.name}: missing joint plan")
        parts = re.findall(r"[\w.]*accessPlan", order[1])
        require(parts[0] == "accessPlan" and
                {p.rsplit(".", 2)[-2] for p in parts[1:]} == set(reached) and len(parts) == len(reached) + 1,
                f"{fn.name}: unexpected joint plan")
        plan = "jointPlan"
        retries = parts[-1].removesuffix("accessPlan") + "retries"
        for p in reversed(parts[:-1]):
            retries = f"(RetryPlan.both {p.removesuffix('accessPlan')}retries {retries})"
    entry = [s.entry[0].replace(" img plan E", f" img {plan} E"), *s.entry[1:]]
    # A frameless scalar records no data access, so its declared memory is the code alone.
    data = s.scope != "(fun _ => False)"
    extra = ["(∀ p w, E.code p w → ∀ i < 4, declared (p + BitVec.ofNat 64 i))",
             *([f"(∀ v, {s.scope} v → declared v)"] if data else []),
             "Interrupted.Entry declared kernel s"]
    arrows = " →\n    ".join([*entry, *extra])
    binders = f" {s.binders}" if s.binders else ""
    hyps = [f"h{i}" for i in range(len(entry))]
    take = " ".join(["_", "_", "_", "E", "s", *s.names, *hyps, "code", *(["data"] if data else []), "entry"])
    # The certificate is used where every step ends with BTYPE = 0. No condition reads that field.
    given = " ".join([plan, "(Interrupted.cleared E)", "s", *s.names,
                      *(f"(by clear_entry {h})" for h in hyps)])
    lift = (f"Interrupted.lift h1 h3 code {'data' if data else '(fun _ h => h.elim)'} {retries} entry")
    proof = (f"(spec.2 {given}).elim fun _ h =>\n      {lift} h" if s.counted else
             f"{lift}\n      (spec.2 {given})")
    proof = f"⟨spec.1, fun {take} =>\n    {proof}⟩"
    return section(f"{namespace}.{layout}.{fn.name}", f"""{_rows(fn)}
/-- `Spec` for executions that the kernel interrupts. -/
def InterruptedSpec (img : Image) (shape : {s.shape}) (f : {s.domain}) : Prop :=
  shape = abi ∧ ∀ (launch : CertiFFI.Card.Interrupt.Entry.Launch) (declared : BitVec 64 → Prop)
    (kernel : OSWitness.Linux.LinuxK) (E : Env) (s : State){binders},
    {arrows} →
    Interrupted.Outcome launch declared kernel E s (fun dst => {s.result})

theorem interruptedOf {{shape : {s.shape}}} {{f : {s.domain}}}
    (spec : Spec image shape f) : InterruptedSpec image shape f :=
  {proof}

/-- The model is the one of the author's certificate. -/
def Stated {{model : {s.domain}}} (_ : Spec image abi model) : Prop :=
  InterruptedSpec image abi model
""").replace("set_option maxRecDepth 16000", "set_option maxRecDepth 40000").replace(
        "set_option maxHeartbeats 2000000", "set_option maxHeartbeats 4000000").replace(
        "open CertiFFI.Card.Interrupt\n",
        "open CertiFFI.Card.Interrupt\nopen CertiFFI.Card.Interrupt.Entry\n")


def _body(image, name):
    """The part of Gen.Image that belongs to one function."""
    start, end = f"\nnamespace {name}\n", f"\nend {name}\n"
    require(image.count(start) == 1 and image.count(end) == 1, f"{name}: missing section in Gen.Image")
    return image[image.index(start) + len(start):image.index(end)] + "\n"


def statements(text, layout):
    """The generated definition of each interrupted statement, for the report."""
    return {name: body[body.index("def InterruptedSpec "):].split("\n\n", 1)[0]
            for name, body in re.findall(rf"^namespace {re.escape(layout)}\.(\S+)\n(.*?)^end ", text, re.M | re.S)}


def emit(image, functions, namespace, layout, author_module, *, author_namespace=""):
    """Return ({module: Lean text}, {function: Missing}).

    `Retry` states and proves everything without the author's file, so no name of the author can
    change what it says. `Interrupted` applies it to each certificate, with full names only.
    """
    for part in (*namespace.split("."), layout, *author_module.split("."),
                 *filter(None, author_namespace.split("."))):
        _ident(part)
    gaps = {name: gap for name, fn in functions.items() if (gap := missing(fn, functions)) is not None}
    owner = author_namespace + "." if author_namespace else ""
    blocks = [_function(fn, functions, _body(image, f"{namespace}.{layout}.{name}"), namespace, layout)
              for name, fn in functions.items() if name not in gaps]
    if not blocks:
        return {}, gaps
    library = CALLS if any(_reached(fn, functions) for name, fn in functions.items() if name not in gaps) else LIBRARY
    retry = f"""/- SPDX-License-Identifier: Apache-2.0 -/
import {library}
import {namespace}.Gen.Image

noncomputable section
{chr(10).join(blocks).rstrip()}
end
"""
    results = "\n".join(f"""theorem _root_.{owner}{layout}.{name}.interrupted :
    _root_.{namespace}.{layout}.{name}.Stated _root_.{owner}{layout}.{name}.certified :=
  _root_.{namespace}.{layout}.{name}.interruptedOf _root_.{owner}{layout}.{name}.certified
""" for name in functions if name not in gaps)
    return {"Retry": retry, "Interrupted": f"""/- SPDX-License-Identifier: Apache-2.0 -/
import {namespace}.Gen.Retry
import {author_module}

{results}"""}, gaps
