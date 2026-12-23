# SPDX-License-Identifier: Apache-2.0
"""Concrete runs of a linked element-wise write: no element, two elements and,
where the header allows it, two elements with a source at the destination."""
from ..encodings import require
from .add_witnesses import _each
from .linked import _ident
from .witnesses import _image, _locations, _payload


def _cells(a, array):
    """Two distinct elements. Each array has its own values."""
    if array.bits < a.dst.bits:
        return [128, 255]
    if array.bits > a.dst.bits:
        return [1 << a.dst.bits, (1 << a.dst.bits) + 255]
    return [1 + 16 * array.index, 2 + 16 * array.index]


def _chunk(base, size, values):
    data = b"".join(v.to_bytes(size, "little") for v in values)
    data += bytes(-len(data) % 4)
    words = ", ".join(str(int.from_bytes(data[i:i+4], "little")) for i in range(0, len(data), 4))
    return f"\n  if {base} ≤ i ∧ i < {base + len(data)} then part [{words}] (i - {base}) else"


def _case(fn, a, owner, places, kind, model):
    n, w = 0 if kind == "empty" else 2, a.size
    dst, size = places[0], w * n
    if kind == "same":
        places = {**places, **{x.index: dst for x in a.sources if x.same}}

    def cells(x):
        # A shared start holds the destination's bytes, whoever reads them.
        return _cells(a, a.dst if places[x.index] == dst else x)[:n]

    def read(base, values, width):
        return lambda j: (f"Platform.Linked.readElement (d := args) mapping {fn.pc} {base+width*j} {width} {values[j]} "
                          "rfl (by decide +kernel) (by decide +kernel)")
    regs = {a.dst.reg: dst, a.bound: dst + size if a.end else n}
    regs |= {x.reg: places[x.index] for x in a.sources}
    regs |= {x.reg: (0x12 << x.bits | 171) % 2**64 for x in a.scalars}
    file = "Vector.replicate 31 0"
    for r, v in regs.items():
        file = f"({file}).setIfInBounds {r} {v}"
    fields = [str(cells(x)) for x in a.lists] or [str(n)]
    request = "⟨" + ", ".join(fields + ["171"] * len(a.scalars)) + "⟩"
    facts = ["rfl", f"by change {dst} + {w} * {n} ≤ 2^55; decide", "rfl"] + ["rfl"] * len(a.lists[1:])
    proofs = []
    if a.dst.view == "rw":
        facts.append("?_")
        proofs.append(_each(n, lambda j: "(" + read(dst, cells(a.dst), w)(j) + ").bytes"))
    for x in a.sources:
        base = places[x.index]
        if base == dst:
            sep = "Or.inr rfl"
        else:
            sep = (f"(show ∀ i < {x.size*n}, {size} ≤ ({base}#64 + BitVec.ofNat 64 i - {dst}#64).toNat by decide)")
            sep = f"Or.inl {sep}" if x.same else sep
        facts += [sep, "rfl", "?_"]
        proofs.append(_each(n, read(base, cells(x), x.size)))
    facts += ["rfl"] * len(a.scalars) + ["?_"]
    proofs.append(_each(n, lambda j: "Platform.Linked.Mapping.outputWindow (d := args) "
                                     f"{fn.pc}#64 writable {dst+w*j} {w} (by decide) (by decide)"))
    body = "\n".join("  · intro i hi\n" + x for x in proofs)
    ty, args = model
    pointer = f"g[{a.dst.reg}] = MapLoop.dest start ∧\n      " if a.returns else ""
    return f"""namespace {kind}Case
abbrev args : SynCore.Input :=
  ⟨page, ({file}).setIfInBounds 30 stopPC, 0x2000, false, 2#2⟩
abbrev start := @Platform.Linked.state args mapping {fn.pc}#64
abbrev req : MapLoop.Request := {request}
abbrev machine := Platform.Linked.outputEnv page sites stopPC {dst} {size}

theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  intro i hi
  have := separated i hi
  omega

theorem entered : At machine (site image 0) start :=
  Platform.Linked.initialAt (d := args) (i := {fn.pc}) rfl checked (by decide +kernel)

theorem grant : MapLoop.Input machine start req := by
  refine ⟨{", ".join(facts)}⟩
{body}

def Result {{model : {ty}}} (_ : Spec image abi model) : Prop :=
  ∃ dst, Run machine (MapLoop.cost req) start dst ∧
    Recorded accessPlan machine (MapLoop.dataScope start req) (MapLoop.cost req) start dst ∧
    dst.regs._PC = machine.ret ∧
    ∃ g V, atState start g start.regs.SP_EL0 none V dst ∧ MapLoop.Same start g ∧
      {pointer}StoreLoop.WordOutput (initial start).V V (MapLoop.dest start) {w} req.count
        (model {args.replace("xs.", "req.")})

theorem concrete_run {{model : {ty}}} (h : Spec image abi model) : Result h :=
  h.2 accessPlan machine start req (loaded link) safe (Platform.Linked.det checked)
    entered grant (by decide +kernel) rfl

theorem witnessed : Result _root_.{owner}.{fn.name}.certified :=
  concrete_run _root_.{owner}.{fn.name}.certified

end {kind}Case
"""


def kinds(a):
    return ("empty", "two", "same") if any(x.same for x in a.sources) else ("empty", "two")


def emit(fn, plan, namespace, layout, *, author_namespace=""):
    from .map_fold import domain
    a = plan.interface
    owners = author_namespace.split(".") if author_namespace else ()
    for component in (*namespace.split("."), layout, fn.name, *owners):
        _ident(component)
    owner = f"{author_namespace}.{layout}" if author_namespace else layout
    sites, chunks = _image({fn.name: fn})
    dst, src, stop = _locations(sites)
    places = {0: dst, **{x.index: src + 64 * i for i, x in enumerate(a.sources)}}
    size = 2 * a.size
    require(size <= 64, "example arrays do not fit")
    held = (a.dst, *a.sources) if a.dst.view == "rw" or any(x.same for x in a.sources) else a.sources
    chunks += "".join(_chunk(places[x.index], x.size, _cells(a, x)) for x in held)
    cases = "\n".join(_case(fn, a, owner, places, kind, domain(a)) for kind in kinds(a))
    return f"""namespace {namespace}.Concrete
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

{_payload(sites, chunks, 0)}def mapping := Platform.Linked.mappingFor sites {src if a.sources else dst} [{dst // 4096}]
abbrev stopPC := {stop:#x}#64
theorem checked : Platform.Linked.valid mapping page sites stopPC = true := by decide +kernel
theorem writable : mapping.outputOK {dst} {size} = true := by decide +kernel
theorem separated : ∀ i ∈ sites, i + 4 ≤ {dst} ∨ {dst} + {size} ≤ i := by
  have ok : (sites.all fun i => decide (i + 4 ≤ {dst} ∨ {dst} + {size} ≤ i)) = true := by
    decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok

namespace {fn.name}
open _root_.{namespace} _root_.{namespace}.{layout}.{fn.name}

theorem link : ∀ i < listing.count, (Platform.Linked.imageEnv page sites stopPC).code
    (site image i) (listing.words i) :=
  Platform.Linked.links (by decide +kernel)

{cases}
end {fn.name}
end {namespace}.Concrete
"""
