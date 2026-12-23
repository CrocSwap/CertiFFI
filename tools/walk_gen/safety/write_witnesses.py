# SPDX-License-Identifier: Apache-2.0
"""Concrete empty and singleton runs of a linked byte fill or disjoint copy."""
from ..encodings import require
from .linked import _ident
from .witnesses import VA_LIMIT, _image, _payload


def _locations(sites):
    """Choose pages outside text for the output, source and return address."""
    busy = {pc // 4096 for pc in sites}
    pages = []
    i = 1
    while len(pages) < 3:
        require(i * 4096 < VA_LIMIT, "no free page in the 48-bit witness address space")
        if i not in busy:
            pages.append(i * 4096)
        i += 1
    return tuple(pages)


def _case(fn, abi, layout, dst, src, n):
    kind = "one" if n else "empty"
    value = 0x12ab if abi.constant else src
    request = f"⟨{n}, 171⟩" if abi.constant else ("[7]" if n else "[]")
    domain = "BitVec 8" if abi.constant else "List (BitVec 8)"
    apply = "req.value" if abi.constant else "req"
    init = "" if abi.constant else """
  · intro i hi
    cases hi"""
    if not abi.constant and n:
        init = f"""
  · intro i hi
    obtain rfl : i = 0 := by change i < 1 at hi; omega
    change 1 ≤ ({src}#64 + BitVec.ofNat 64 0 - {dst}#64).toNat
    decide"""
    read = ""
    if not abi.constant:
        read = f"""
  · intro i hi
    obtain rfl : i = 0 := by change i < 1 at hi; omega
    exact Platform.Linked.readElement (d := args) mapping {fn.pc} {src} 1 7 rfl
      (by decide +kernel) (by decide +kernel)""" if n else """
  · intro i hi
    cases hi"""
    store = f"""obtain rfl : i = 0 := by change i < 1 at hi; omega
    exact Platform.Linked.Mapping.outputWindow (d := args) {fn.pc}#64 writable
      {dst} 1 (by decide) (by decide)""" if n else "cases hi"
    return f"""namespace {kind}Case

abbrev args : SynCore.Input :=
  ⟨page, ((((Vector.replicate 31 0).setIfInBounds {abi.target} {dst}).setIfInBounds
    {abi.argument} {value}).setIfInBounds {abi.length} {n}).setIfInBounds 30 stopPC, 0x2000, false⟩
abbrev start := @Platform.Linked.state args mapping {fn.pc}#64
abbrev req : ByteLoop.Request := {request}
abbrev machine := Platform.Linked.outputEnv page sites stopPC {dst} {n}

theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  intro i hi
  have := separated i hi
  omega

theorem entered : At machine (site image 0) start :=
  Platform.Linked.initialAt (d := args) (i := {fn.pc}) rfl checked (by decide +kernel)

theorem grant : ByteLoop.Input machine start req := by
  refine ⟨rfl, by change {dst} + {n} ≤ 2^55; decide, {"rfl" if abi.constant else "?_, ?_"}, ?_⟩{init}{read}
  · intro i hi
    {store}

def Result {{model : Nat → {domain} → List (BitVec 8)}} (_ : Spec image abi model) : Prop :=
  ∃ dst, Run machine (ByteLoop.cost req) start dst ∧
    Recorded accessPlan machine (ByteLoop.dataScope start req) (ByteLoop.cost req) start dst ∧
    dst.regs._PC = machine.ret ∧
    ∃ g V, atState start g start.regs.SP_EL0 none V dst ∧ ByteLoop.Same start g ∧
      g[{abi.target}] = ByteLoop.dest start ∧
      StoreLoop.ByteOutput (ByteLoop.initial start).V V (ByteLoop.dest start) req.length
        (model req.length {apply})

theorem concrete_run {{model : Nat → {domain} → List (BitVec 8)}} (h : Spec image abi model) :
    Result h :=
  h.2 accessPlan machine start req (loaded link) safe (Platform.Linked.det checked)
    entered grant (by decide +kernel) rfl

theorem witnessed : Result _root_.{layout}.{fn.name}.certified :=
  concrete_run _root_.{layout}.{fn.name}.certified

end {kind}Case
"""


def emit(fn, abi, namespace, layout, *, author_namespace=""):
    for component in (*namespace.split("."), layout, fn.name):
        _ident(component)
    if author_namespace:
        for component in author_namespace.split("."):
            _ident(component)
    owner = f"{author_namespace}.{layout}" if author_namespace else layout
    sites, chunks = _image({fn.name: fn})
    dst, src, stop = _locations(sites)
    data = dst if abi.constant else src
    cases = "\n".join(_case(fn, abi, owner, dst, src, n) for n in (0, 1))
    return f"""namespace {namespace}.Concrete
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

{_payload(sites, chunks, 0 if abi.constant else src)}def mapping := Platform.Linked.mappingFor sites {data} [{dst // 4096}]
abbrev stopPC := {stop:#x}#64
theorem checked : Platform.Linked.valid mapping page sites stopPC = true := by decide +kernel
theorem writable : mapping.outputOK {dst} 1 = true := by decide +kernel
theorem separated : ∀ i ∈ sites, i + 4 ≤ {dst} ∨ {dst} + 1 ≤ i := by
  have ok : (sites.all fun i => decide (i + 4 ≤ {dst} ∨ {dst} + 1 ≤ i)) = true := by
    decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok

namespace {fn.name}
open _root_.{namespace}.{layout}.{fn.name}

theorem link : ∀ i < listing.count, (Platform.Linked.imageEnv page sites stopPC).code
    (site image i) (listing.words i) :=
  Platform.Linked.links (by decide +kernel)

{cases}
end {fn.name}
end {namespace}.Concrete
"""
