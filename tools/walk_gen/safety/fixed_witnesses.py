# SPDX-License-Identifier: Apache-2.0
"""One four-word in-place run with initialized bytes and exact access bounds."""
from .add_witnesses import _each
from .linked import _ident
from .witnesses import _image, _payload
from .write_witnesses import _locations


def emit(fn, plan, namespace, layout, *, author_namespace=""):
    for component in (*namespace.split("."), layout, fn.name):
        _ident(component)
    if author_namespace:
        for component in author_namespace.split("."):
            _ident(component)
    owner = f"{author_namespace}.{layout}" if author_namespace else layout
    sites, chunks = _image({fn.name: fn})
    base, _, stop = _locations(sites)
    target = plan.interface.target
    count = plan.program.paths[0].cost
    chunks += (f"\n  if {base} ≤ i ∧ i < {base+16} then "
               f"part [1, 2, 3, 4] (i - {base}) else")
    reads = _each(4, lambda j:
                  f"(Platform.Linked.readElement (d := args) mapping {fn.pc} {base+4*j} 4 {j+1} "
                  "rfl (by decide +kernel) (by decide +kernel)).bytes")
    return f"""namespace {namespace}.Concrete.{fn.name}.fixedCase
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
open _root_.{namespace}.{layout}.{fn.name}
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

{_payload(sites, chunks, 0)}def mapping := Platform.Linked.mappingFor sites {base} [{base // 4096}]
abbrev stopPC := {stop:#x}#64
abbrev args : SynCore.Input :=
  ⟨page, ((Vector.replicate 31 0).setIfInBounds {target} {base}).setIfInBounds 30 stopPC, 0x2000, false⟩
abbrev start := @Platform.Linked.state args mapping {fn.pc}#64
abbrev req : FixedLoop.Request := [1, 2, 3, 4]
abbrev machine := Platform.Linked.outputEnv page sites stopPC {base} 16

theorem checked : Platform.Linked.valid mapping page sites stopPC = true := by decide +kernel
theorem writable : mapping.outputOK {base} 16 = true := by decide +kernel

theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ {base} ∨ {base} + 16 ≤ i)) = true := by
    decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok

theorem loadedHere : Loaded image accessPlan machine :=
  loaded (Platform.Linked.links (bytes := page) (sites := sites)
    (pc := site image) (words := listing.words) (count := listing.count) (ret := stopPC)
    (by decide +kernel))

theorem entered : At machine (site image 0) start :=
  Platform.Linked.initialAt (d := args) (i := {fn.pc}) rfl checked (by decide +kernel)

theorem grant : FixedLoop.Input machine start req := by
  refine ⟨rfl, by change {base} + 16 ≤ 2^55; decide, rfl, ?_, ?_⟩
  · intro i hi
{reads}
  · intro i n hi _ _
    change WriteNormalOK machine start (BitVec.ofNat 64 {base} + BitVec.ofNat 64 i) n
    rw [← BitVec.ofNat_add]
    exact Platform.Linked.Mapping.outputWindow (d := args) {fn.pc}#64 writable
      ({base} + i) n (by omega) (by omega)

def Result {{model : FixedLoop.Request → FixedLoop.Request}} (_ : Spec image abi model) : Prop :=
  ∃ dst, Run machine {count} start dst ∧
    Recorded accessPlan machine (FixedLoop.scope start) {count} start dst ∧
    dst.regs._PC = machine.ret ∧ FixedLoop.Done start (model req) dst

theorem concrete_run {{model : FixedLoop.Request → FixedLoop.Request}} (h : Spec image abi model) :
    Result h :=
  h.2 accessPlan machine start req loadedHere safe (Platform.Linked.det checked)
    entered grant (by decide +kernel) rfl

theorem witnessed : Result _root_.{owner}.{fn.name}.certified :=
  concrete_run _root_.{owner}.{fn.name}.certified

end {namespace}.Concrete.{fn.name}.fixedCase
"""
