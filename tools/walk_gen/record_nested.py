# SPDX-License-Identifier: Apache-2.0
"""Bind live call arguments to a reached snapshot and keep the original owner of writes."""
from .program import program
import re
from dataclasses import dataclass
from .function_entry import lean_header, _camel_name, require


@dataclass(frozen=True)
class Bind:
    inputs: str
    invariant: str
    args: tuple[str, ...]
    scalar: str = ""


def _bind(name, child, idx, bind):
    incoming = f"{name}.Incoming.{child}"
    args = "\n    ".join(bind.args)
    return f"""
theorem World.site{idx} {bind.inputs} {{t : StateSnap}} (h : {bind.invariant}) :
    ctx.Site {idx} t := by
  have hit := ctx.scope.rows {idx} (by decide)
  have branch := ctx.code.bl {incoming}.bl_{idx}
  unfold {incoming}.pc_{idx} at branch
  have self : base = Shared.base Gen.{name}.listing := ctx.linkedBase.trans (by same_base)
  rw [← ctx.linkedBase, ← self] at branch
  refine ⟨_,_,width{name} {idx},branch,hit,by decide +kernel,?_⟩
  intro u v start snap bp run
  have fill := ctx.ready.memory.filled ctx.sep snap
  refine ⟨_,{incoming}.bind_{idx} (snap := t) ctx.ready fill {bind.scalar}
    (h.sp.trans ctx.sp)
    {args}
    u v start snap bp run⟩
""".replace("fill \n", "fill\n")


def world(p, owner, child_symbol, subframe, binds, modules, facts):
    name, child = _camel_name(p.spec.symbol), _camel_name(child_symbol)
    require({i for i, s in p.calls if s == child_symbol} == set(binds), "nested call inventory")
    frame, depth = p.spec.frame, p.depth
    reserve = depth - frame
    require(reserve >= subframe > 0, "nested stack footprint")
    imports = [program().kernel + "." + m for m in modules]
    imports += [program().card + ".LoadInner", program().card + ".MappedWalk", "CertiFFI.Card.Entry.RecordedRecent",
                f"{program().card}.Standalone.{name}Scope", f"{program().card}.Standalone.{name}To{child}",
                f"{program().card}.Standalone.{child}PlacedRegion"]
    text = lean_header().replace(program().card + ".WindowFacts", "\npublic import ".join(imports))
    return text + f"""
namespace {program().kernel}.{owner}
open CertiFFI.Card.Entry CertiFFI.Card.Walk.CalleeFrame
open {program().card}.Standalone.Indexed {program().kernel}.Gen.{name}Blocks
open {program().kernel}.Gen.{name}RecordedBlocks (Scope)
open {program().card}.CT0Route
open {program().result} (Bytes Rfc6979State)

structure World (plan : AccessPlan) (E : Env) (P : BitVec 64 → Prop) (base : BitVec 64) (c : Call) where
  scope : Scope plan E P c.s₀ base
  linkedBase : base = Shared.base Gen.{child}.listing
  code : LinkedCode E
  index : Context
  placed : index.base = Shared.base
  common : plan = Indexed.access index
  args : {name}.Args
  parent : State
  ready : {name}.Ready E P args parent
  sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset parent)
  snap : atSnap c.s₀ c.init parent
  budget : ByteBudget E c.s₀ (c.sp - {reserve}#64) {subframe}

variable {{plan : AccessPlan}} {{E : Env}} {{P : BitVec 64 → Prop}} {{base : BitVec 64}}
  {{c : Call}} (ctx : World plan E P base c)

theorem World.sp : c.sp = ctx.args.stack + {reserve}#64 := by
  have sp := ctx.snap.2.2.1.symm.trans ctx.ready.sp
  rw [Call.sp,sp]
  bv_omega

include ctx in
theorem World.frame : SpanAt P c.sp {frame} 16 :=
  ctx.ready.frame.subspan {reserve} (by decide) ctx.sp (by decide) (by decide)

def World.Site (i : Nat) (t : StateSnap) : Prop :=
  ∃ w imm d, BlSite E (pcAt base i) (Gen.{child}Blocks.pcAt base 0) w imm ∧
    plan (pcAt base i) = some (.bl imm,d) ∧ w.extractLsb' 12 20 ≠ 0xD69F0#20 ∧
    ∀ u v, At E (pcAt base i) u → atSnap ctx.parent t u → BlPost u v imm → Run E 1 u v →
      ∃ a, {child}.Ready E P a v

{facts}
{''.join(_bind(name, child, i, binds[i]) for i in sorted(binds))}
end {program().kernel}.{owner}
end
"""

def nested_site(name, owner, child, child_owner, src, child_frame):
    """Retain the caller's functional projection of the child's postcondition."""
    decl, cut, tail = src.partition("\ntheorem Site.run ")
    require(cut and f"namespace {program().kernel}.{child_owner}\n" in decl, "missing child site")
    decl = tail.split("\nend ", 1)[0]
    args, cut, proof = decl.partition(" := by\n")
    require(cut and "site.requirements pc sp same" in proof, "unexpected child site")
    require("invoke (t := t) site.image h site.ret link resume lowPC rfl" in proof,
            "unrecognized site invocation")
    proj = proof[proof.index("  rintro _ ⟨u,post,snap⟩"):].rstrip()
    args = args[args.index("{k :"):]
    args = args.replace("(link : Link E pc (pcAt base 0) imm)", "(link : ctx.Site i t)")
    args = re.sub(r"\b(s₀|ref|ptr|keys)\b", r"c.\1", args)
    args = args.replace("Contract E ", "RecordedContract plan E P ").replace("atSnap c.s₀", "atSnap ctx.parent")
    args = args.replace("holds c.s₀", "holds ctx.parent")
    args = args.replace("(site : Site ", f"(site : {child_owner}.Site ")
    args = re.sub(r"\bpc\b", "(pcAt base i)", args)
    return f"""
namespace {program().kernel}.{owner}
open {program().result}
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult Walk.Region Walk.CalleeFrame Entry
open Gen.{name}Blocks
open {program().card}.Standalone
open {program().kernel}.{child_owner} (Site ResultOf Access fromCaller Beyond stack Length)
set_option maxRecDepth 16000
variable {{plan : AccessPlan}} {{E : Env}} {{P : BitVec 64 → Prop}} {{base : BitVec 64}}
  {{c : Call}} (ctx : World plan E P base c)

theorem World.run {{w : BitVec 32}} {{i : Nat}} {{t : StateSnap}} {args} := by
  let pc := pcAt base i
  have h := site.requirements pc sp same a key msg n len
  obtain ⟨word,imm,d,branch,row,plain,grant⟩ := link
  have lr : (fromCaller c.s₀ pc t k m c.ptr c.keys).init.g[30] = pc + 4#64 := by
    simp [fromCaller,linked]
  refine RecordedContract.conseq (fun _ p => p)
    (RecordedContract.snapshotCallAt (A := {child_owner}.Post (fromCaller c.s₀ pc t k m c.ptr c.keys))
      site.image.good site.image.det branch row plain ?_) ?_
  · intro u v st snap bp run _ actual
    obtain ⟨arg,ready⟩ := grant u v st snap bp run
    have budget : ByteBudget E c.s₀ (stack (linked pc t) - {child_frame}#64) {child_frame} := by
      simp only [stack,linked,sp,Call.ref]
      rw [BitVec.sub_sub]
      exact ctx.budget
    have start : atSnap c.s₀ (linked pc t) v := ⟨ctx.snap.1.trans actual.1,actual.2⟩
    have im := site.image
    have ret := site.ret
    have s := ctx.scope.stores
    have good := ctx.code
    have hc := ctx.placed
    apply RecordedContract.recentPost ctx.snap.1
    change RecordedContract plan E P _ (pc + 4#64) (atSnap c.s₀ (linked pc t)) _
    rw [← lr,ctx.common]
    rw [ctx.linkedBase] at im ret h
    conv => arg 4; rw [ctx.linkedBase]
    exact Indexed.returned{child} (w := w) hc im h (by rw [lr]; exact resume)
      (by rw [lr]; exact lowPC) ret good s ready start budget
{proj}
end {program().kernel}.{owner}
"""

@dataclass(frozen=True)
class Nested:
    owner: str
    child: str
    child_owner: str
    child_frame: int
    modules: dict
    site: str
    copy: str
    run: str
    binds: dict
    forwards: dict
    facts: str
    cursors: dict
    extra: dict
    support: dict | None = None
    leaves: dict | None = None


def emit_nested(p, spec, *, deck, plans=None):
    from .record_nested_body import _run, nested_body
    from .region_link import emit_placed_region
    from .record_source import lift
    require(len(p.returns) == 1 and all(re.fullmatch(r"[A-Za-z]\w*(?:\.[A-Za-z]\w*)*", m)
            for m in (*spec.modules, spec.owner, spec.child_owner, spec.copy, spec.site, spec.run)),
            "expected one return and valid tracked names")
    name, child = _camel_name(p.spec.symbol), _camel_name(spec.child)
    context = world(p, spec.owner, spec.child, spec.child_frame, spec.binds, spec.modules, spec.facts)
    head = "/- SPDX-License-Identifier: Apache-2.0 -/\nmodule\n"
    site = head + f"""public import {program().card}.Standalone.{name}World
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
""" + nested_site(name, spec.owner, child, spec.child_owner, spec.modules[spec.site], spec.child_frame) + "end\n"
    from .record_leaf_site import byte_sites, attach_bytes
    leaf = {"Leaves": byte_sites(p, spec, plans)} if spec.leaves else {}
    run = (spec.support or spec.modules)[spec.run]
    sources = [s for m, s in spec.modules.items() if m not in (spec.site, spec.copy)]
    owner = spec.owner.rsplit(".", 1)[0]
    link = head
    if leaf:
        link += f"public import {program().card}.Standalone.{name}Leaves\npublic import {program().kernel}.{spec.run}\n"
    link += f"""public import {program().card}.Standalone.{name}Site
public import {program().card}.Standalone.{child}Cursors
@[expose] public noncomputable section
namespace {program().kernel}.{owner}
open {program().result}
open CertiFFI.Card KernelLayout Walk.Region Walk.OpStep Entry
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
{_run(name, run)}
end {program().kernel}.{owner}
"""
    link += lift(name, spec.modules[spec.copy])
    link += nested_body(name, sources, spec.binds, spec.forwards, spec.cursors, spec.extra, p.returns[0],
                        attach_bytes if leaf else None)
    placed = emit_placed_region(p, program().kernel + "." + spec.owner, deck=deck, nested_frame=spec.child_frame,
                                kernel=bool(leaf))
    return {"World": context, **leaf, "Site": site, "Link": link + "end\n", "PlacedRegion": placed}
