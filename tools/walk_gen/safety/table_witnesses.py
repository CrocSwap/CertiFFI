# SPDX-License-Identifier: Apache-2.0
"""One concrete run with all table contents derived from the linked page bytes."""
from ..encodings import require
from .linked import _ident
from .table_spec import footprint, grant_type
from .witnesses import VA_LIMIT, _entry, _free_word, _image, _payload


def _locations(sites, tables):
    """Pack the tables into one read-only run of pages, outside text and RET."""
    stop = _free_word(sites, 0x3000)
    offsets, _, pages = footprint(tables)
    first = 1
    for used in sorted({pc // 4096 for pc in [*sites, stop]}):
        if first + pages <= used:
            break
        if used >= first:
            first = used + 1
    require((first + pages) * 4096 <= VA_LIMIT,
            "no contiguous read-only table witness space below 2^48")
    return [first * 4096 + off for off in offsets], pages, stop


def emit(fn, abi, namespace, layout, *, author_namespace="", byte_bases=frozenset()):
    for component in (*namespace.split("."), layout, fn.name):
        _ident(component)
    if author_namespace:
        for component in author_namespace.split("."):
            _ident(component)
    owner = f"{author_namespace}.{layout}" if author_namespace else layout
    sites, chunks = _image({fn.name: fn})
    bases, pages, stop = _locations(sites, abi.tables)
    origin = bases[0]
    chunks += (f"\n  if {origin} ≤ i ∧ i < {origin + pages * 4096} then "
               "BitVec.ofNat 8 (i + 7) else")
    # Exercise a crossing read when the existing allocation has room.
    end = origin
    shifted = []
    for t in abi.tables:
        base = end + (15 - end % 16 if t.reg in byte_bases else -end % 8)
        shifted.append(base)
        end = base + t.size * t.extent
    if end <= origin + 4096 * pages:
        bases = shifted
    regs = "(Vector.replicate 31 0)"
    values, grants, inputs = [], [], []
    for t, base in zip(abi.tables, bases, strict=True):
        regs = f"({regs}.setIfInBounds {t.reg} {base})"
        values.append(t.name)
        grants.append(f"grant{t.reg}")
        grant = grant_type(t, byte_bases).format(state="start", base=f"start.regs.gpr[{t.reg}]")
        method, align = ("tableInputAt", " 1") if t.reg in byte_bases else ("tableInput", "")
        inputs.append(f"""abbrev {t.name} := Platform.Linked.tableValues page {base} {t.size} {t.extent}

theorem grant{t.reg} : CertiFFI.Card.Entry.CallSafety.Table.{grant} :=
  Platform.Linked.{method} (d := args) mapping {fn.pc} {base} {t.size} {t.extent}{align}
    rfl (by decide +kernel) (by decide)
""")
    for i, scalar in enumerate(abi.scalars):
        value = 128 + i
        raw = value if scalar.bits == 64 else (1 << 63) + value
        regs = f"({regs}.setIfInBounds {scalar.reg} {raw})"
        values.append(str(value))
    lists = " ".join(t.name for t in abi.tables)
    proofs = "\n".join(inputs)
    return f"""namespace {namespace}.Concrete.{fn.name}.tableCase
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
open _root_.{namespace}.{layout}.{fn.name}
set_option autoImplicit false

{_payload(sites, chunks, 0)}def mapping := Platform.Linked.mapping
  (sites ++ (List.range {pages}).map (fun j => {bases[0]} + 4096 * j)) {origin}
abbrev stopPC := {stop:#x}#64
abbrev machine := Platform.Linked.imageEnv page sites stopPC

theorem checked : Platform.Linked.valid mapping page sites stopPC = true := by decide +kernel

{_entry(fn.pc, regs, False)}
{proofs}
def Result {{model : {abi.domain}}} (_ : Spec image abi model) : Prop :=
  ∃ dst, Run machine steps start dst ∧
    Recorded accessPlan machine (dataScope start) steps start dst ∧
    dst.regs._PC = machine.ret ∧ Done start (model {" ".join(values)}) dst

theorem concrete_run {{model : {abi.domain}}} (h : Spec image abi model) : Result h :=
  h.2 accessPlan machine start {lists} loadedHere (Platform.Linked.safe checked)
    (Platform.Linked.det checked) entered {" ".join(grants)} (by decide +kernel) rfl

theorem witnessed : Result _root_.{owner}.{fn.name}.certified :=
  concrete_run _root_.{owner}.{fn.name}.certified

end {namespace}.Concrete.{fn.name}.tableCase
"""
