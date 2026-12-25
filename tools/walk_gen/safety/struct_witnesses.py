# SPDX-License-Identifier: Apache-2.0
"""Concrete runs of a function that reads structs, with all contents derived from the linked page bytes."""
from itertools import product

from ..encodings import require
from .linked import _ident
from .witnesses import VA_LIMIT, _free_word, _image, _loaded, _payload

# The kernel walks the page tables once for each page of the structs. Measured: 65536 bytes in one struct pass.
LIMIT = 65536


def footprint(structs):
    """Offsets of the structs behind the first page's start, the bytes up to the last end, and the pages."""
    offsets, end = [], 0
    for p in structs:
        step = max(p.struct.align, 16)
        start = (end + step - 1) // step * step
        offsets.append(start)
        end = start + p.struct.size
    return offsets, end, (end + 4095) // 4096


def _choices(abi):
    """For each state the pointers that are 0. The first state has every struct."""
    nullable = [i for i, p in enumerate(abi.structs) if p.null]
    # The first `or null` argument changes fastest.
    return [frozenset(i for i, zero in zip(reversed(nullable), picks) if zero)
            for picks in product((False, True), repeat=len(nullable))]


def cases(abi):
    """Names of the namespaces, each with a theorem `witnessed`."""
    return ("structCase", *(f"nullCase{k}" for k in range(1, len(_choices(abi)))))


def _locations(sites, structs, name):
    """One run of pages for all structs, outside text and the return address."""
    offsets, total, pages = footprint(structs)
    require(total <= LIMIT,
            f"{name}: the example with all structs of the certify line needs {total} bytes. "
            f"This version checks at most {LIMIT} bytes in one example. Use smaller or fewer structs")
    stop = _free_word(sites, 0x3000)
    first = 1
    for used in sorted({pc // 4096 for pc in [*sites, stop]}):
        if first + pages <= used:
            break
        if used >= first:
            first = used + 1
    require((first + pages) * 4096 <= VA_LIMIT, "no contiguous struct witness space below 2^48")
    return [first * 4096 + off for off in offsets], pages, stop


def byte_at(i):
    """The byte that `page` holds at address `i` of a struct page.

    The top bit is always set, so a load that extends the sign by mistake gives another number, and fields of
    different widths differ. The bytes of an aligned block of 128 all differ. Within an aligned range of 8192 bytes,
    all aligned elements of the same width of 2, 4 or 8 bytes differ too.
    """
    return 128 + (i + i // 128 * (2 * (i % 8) + 3)) % 128


_BYTE = "BitVec.ofNat 8 (128 + (i + i / 128 * (2 * (i % 8) + 3)) % 128)"      # `byte_at` in Lean


def _block(p):
    parts = ", ".join(f"⟨{f.offset}, {f.size}, {f.count}⟩" for f in p.struct.fields)
    return f"⟨{p.reg}, {p.struct.size}, {p.struct.align}, [{parts}], {str(p.null).lower()}⟩"


def _case(fn, abi, bases, cert, name, zero, counted=True):
    """One start state. `zero`: the places of the pointers that are 0 in it. counted: `Spec` names the number of steps."""
    some, steps = ("", "(steps start xs)") if counted else ("n ", "n")
    regs = "(Vector.replicate 31 0)"
    grants, inputs, given = [], [], []
    for i, (p, base) in enumerate(zip(abi.structs, bases, strict=True)):
        regs = f"({regs}.setIfInBounds {p.reg} {0 if i in zero else base})"
        given.append(f"given{i}")
        if i in zero:
            inputs.append("none")
            grants.append(f"""theorem given{i} : Claim.arg 64 start {p.reg} = 0 := by decide +kernel
""")
            continue
        inputs.append(f"some contents{i}" if p.null else f"contents{i}")
        grants.append(f"""theorem pointer{i} : Claim.arg 64 start struct{i}.reg = BitVec.ofNat 64 {base} := by decide +kernel

theorem given{i} : Claim.BlockGiven struct{i} start contents{i} :=
  Platform.Linked.structGiven (d := args) mapping {fn.pc}#64 struct{i} {base} rfl range{i} fits{i} pointer{i}
""")
    # The model takes the structs as `Spec` writes them: xs.1, xs.2.1, xs.2.2.1, ...
    values = ["xs." + "2." * i + "1" for i in range(len(abi.structs))]
    for i, number in enumerate(abi.numbers):
        value = 128 + i
        raw = value + (1 << 64) - (1 << number.bits)    # Every bit above a narrow number is set.
        regs = f"({regs}.setIfInBounds {number.reg} {raw})"
        values.append(str(value))
    grants = "\n".join(grants)
    satisfiable = "" if zero else """
theorem present : ∀ a ∈ Claim.areas start blocks xs, 0 < a.size := by decide +kernel

theorem satisfiable : Claim.ReadsBlocks.Satisfiable code blocks :=
  ⟨accessPlan, machine, start, xs, loadedHere, Platform.Linked.safe checked,
    Platform.Linked.det checked, entered, stopLow, rfl, given, present⟩
"""
    return f"""namespace {name}

abbrev args : SynCore.Input :=
  ⟨page, {regs}.setIfInBounds 30 stopPC, 0x2000, false, 2#2⟩

abbrev start := @Platform.Linked.state args mapping {fn.pc}#64

theorem entered : At machine (site image 0) start :=
  Platform.Linked.initialAt (d := args) (i := {fn.pc}) rfl checked (by decide +kernel)

{grants}
abbrev xs : Claim.Ins blocks := ({', '.join([*inputs, '()'])})

theorem given : Claim.All start blocks xs := ⟨{', '.join([*given, 'trivial'])}⟩
{satisfiable}
def Result {{model : {abi.model_type}}} (_ : Spec image abi model) : Prop :=
  ∃ {some}dst, Run machine {steps} start dst ∧
    Recorded accessPlan machine (Claim.InAreas (Claim.areas start blocks xs)) {steps} start dst ∧
    dst.regs._PC = machine.ret ∧ Done start (model {' '.join(values)}) dst

theorem concrete_run {{model : {abi.model_type}}} (h : Spec image abi model) : Result h :=
  h.2 accessPlan machine start xs loadedHere (Platform.Linked.safe checked)
    (Platform.Linked.det checked) entered given stopLow rfl

theorem witnessed : Result {cert} := concrete_run {cert}

end {name}
"""


def emit(fn, abi, namespace, layout, *, author_namespace="", counted=True):
    """One state with every struct, and one for each non-empty choice of `or null` pointers that are 0."""
    for component in (*namespace.split("."), layout, fn.name):
        _ident(component)
    if author_namespace:
        for component in author_namespace.split("."):
            _ident(component)
    require(abi.structs, f"{fn.name}: expected at least one struct")
    owner = f"{author_namespace}.{layout}" if author_namespace else layout
    cert = f"_root_.{owner}.{fn.name}.certified"
    sites, chunks = _image({fn.name: fn})
    bases, pages, stop = _locations(sites, abi.structs, fn.name)
    origin = bases[0]
    chunks += f"\n  if {origin} ≤ i ∧ i < {origin + pages * 4096} then {_BYTE} else"
    structs = "\n".join(f"""abbrev struct{i} : Claim.Block := {_block(p)}
abbrev contents{i} := Platform.Linked.structContents page {base} struct{i}.parts
theorem range{i} : mapping.rangeOK {base} struct{i}.size = true :=
  Platform.Linked.Mapping.rangeOfPages pagesHere {base - origin} struct{i}.size (by decide)
theorem fits{i} : Platform.Linked.structFits struct{i} {base} = true := by decide +kernel
""" for i, (p, base) in enumerate(zip(abi.structs, bases, strict=True)))
    states = "\n".join(_case(fn, abi, bases, cert, name, zero, counted)
                       for name, zero in zip(cases(abi), _choices(abi), strict=True))
    return f"""namespace {namespace}.Concrete.{fn.name}
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
open _root_.{namespace}.{layout}.{fn.name}
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

{_payload(sites, chunks, 0)}def mapping := Platform.Linked.mapping
  (sites ++ (List.range {pages}).map (fun j => {origin} + 4096 * j)) {origin}
abbrev stopPC := {stop:#x}#64
abbrev machine := Platform.Linked.imageEnv page sites stopPC

theorem checked : Platform.Linked.valid mapping page sites stopPC = true := by decide +kernel

theorem stopLow : machine.ret.toNat < 2^55 := by decide +kernel

{_loaded(())}

abbrev code : Claim.Code := ⟨{fn.pc}#64, listing, width⟩

theorem pagesHere : mapping.pagesOK {origin} {pages} = true := by decide +kernel

{structs}
{states}
end {namespace}.Concrete.{fn.name}
"""
