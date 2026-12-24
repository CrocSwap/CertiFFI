# SPDX-License-Identifier: Apache-2.0
"""Derive a local caller frame from the entry card, without redirecting registers."""
from walk_gen.program import program
import re

from walk_gen.function_entry import _camel_name, require


def _input(buffer, position):
    reg = buffer.reg
    require(reg == position and buffer.size == 32 and buffer.mode == "r" and buffer.align == 1
            and buffer.active == ("flag ≠ 0" if position == 3 else "True"), "unexpected input role")
    ptr, low, cover = (
        ("sk", "p.key.low", ".inl ⟨i,hi,rfl⟩"),
        ("msg", "p.msg.low", ".inr (.inl ⟨i,hi,rfl⟩)"),
        ("ndata", "(p.data active).low", ".inr (.inr ⟨x.user.hasNdata_iff.mpr active,i,hi,rfl⟩)"),
    )[position-1]
    activate = "    intro active\n" if position == 3 else ""
    return f"""  span{reg} := by
{activate}    refine ⟨{low}, Nat.mod_one _, ?_⟩
    intro i hi
    have arg : (outer.inner (envBase Load.layout)).init.g[{reg}] = a.{ptr} :=
      (Envelope.innerArg _ outer ⟨{reg},by decide⟩ (by decide) (by decide) (by decide)).trans x.user.x{reg}
    rw [arg]
    exact .inr (.inr (.inl ({cover})))
"""


def emit_entry_grant(plan, children, roles):
    """Bind the entry ABI to named input buffers and the scheduled local calls."""
    name = _camel_name(plan.spec.symbol)
    require(re.fullmatch(r"[A-Za-z]\w*(?:\.[A-Za-z]\w*)*", children.owner), "bad local namespace")
    by_name = {b.name: b for b in plan.spec.buffers}
    require(len(roles) == len(set(roles)) == 4 and set(roles) <= by_name.keys(), "missing entry buffers")
    spans = [_input(by_name[key], i) for i, key in enumerate(roles[:3], 1)]
    const = by_name[roles[-1]]
    require(re.fullmatch(r"[A-Za-z]\w*", const.name) and const.reg is None and const.mode == "r" and const.active == "True" and const.align == 1
            and const.rodata_offset == "layout.sha256KOff" and const.size == 256, "unexpected constant table")
    targets = dict(plan.calls)
    require(children.calls and children.calls.keys() <= targets.keys(), "unlinked local call")
    links = "".join(f"  loc{pc} := by first | same_base | (simp only [Linked.table]; same_base)\n" for pc in children.calls)
    frame = plan.spec.frame
    require(frame > 0 and frame % 16 == 0, "unusable entry frame")
    text = f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import {program().card}.Standalone.{name}Local
public import {program().card}.LiveMapping
public import {program().card}.LoadInner
public import {program().kernel}.ECDSA.LinkedCard

@[expose] public noncomputable section
namespace {program().kernel}.{children.owner}
open CertiFFI.Card.Entry CertiFFI.Card.Interrupt
open {program().card} {program().card}.Standalone
open {program().result}
open {program().result} (Bytes)
open {program().runtime} (LaunchRecord)
open OSWitness.Machine OSWitness.Linux IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private theorem tableSmall :
    decide (CertiFFI.Programs.Signer.Function.Card.CTKernel.witnessLayout.sha256KOff < 2^23 ∧
      256 < 2^23) = true := by decide +kernel

/-- The input registers are preserved by the envelope prologue. The frame and
the byte view are anchored in the same entry state as the child contracts. -/
def LocalFrame.ofEntry {{a : CtSignArgs}} {{F : ArmFull.Feature → Bool}}
    {{sk msg : Bytes 32}} {{nd : Option (Bytes 32)}} {{r : LaunchRecord}} {{k : LinuxK}} {{s : State}}
    {{route : CT0Route.Context}} (hc : route.base = Shared.base)
    (es : EcdsaSpec) (ctx : Bytes 200)
    (x : CtSignX Load.layout a witnessImage F sk msg nd r k s)
    (p : Permissions (imageEnv Load.layout a witnessImage)
      ((entryCall s es ctx sk msg nd).inner (envBase Load.layout))) :
    LocalFrame (Indexed.access route) (imageEnv Load.layout a witnessImage)
      (ctDataScope Load.layout a) (innerBase Load.layout) Linked.scalarBase
      ((entryCall s es ctx sk msg nd).inner (envBase Load.layout)) (Linked.table Linked.shaBase) :=
  let outer := entryCall s es ctx sk msg nd
  {{
  code := linkedCode a
  index := route
  placed := hc
  common := rfl
  linkedBase := by same_base
  memory := x.mappedData
  sep := x.system.rdd
  frame := by
    have wr := (p.locals.write 0 {frame} (by decide)).toWriteOK
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at wr
    exact x.storeCoverage.span wr p.aligned
{spans[0]}  stores := x.storeCoverage
{''.join(spans[1:])}  span{const.name} := by
    refine ⟨Shared.constantLow tableSmall, Nat.mod_one _, ?_⟩
    intro i hi
    refine .inl ⟨Load.layout.sha256KOff + i,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) Load.layout.sha256K_in, ?_⟩
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  {const.name} := Linked.tableLocation
{links}  }}

end {program().kernel}.{children.owner}
end
"""
    prefix, fields = text.split("  {\n", 1)
    entries, tail = fields.split("  }\n", 1)
    return prefix + "  { " + entries.strip().replace("\n", "\n  ") + " }\n" + tail
