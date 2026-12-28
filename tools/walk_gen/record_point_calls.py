# SPDX-License-Identifier: Apache-2.0
"""Bind a placed point or serialization call to the caller's tracked postcondition."""
from .program import program
from dataclasses import dataclass
import re
from textwrap import indent, dedent

from .function_entry import _camel_name, pairs, require
from .record_source import PARAMS, _common


@dataclass(frozen=True)
class PointCalls:
    sources: dict[str, str]
    owner: str
    methods: tuple[str, ...]


def _point_rule(source, frame):
    decl = source.split("theorem pointCall ",1)[1].split("\n\n",1)[0]
    sig = decl.split("    (link :",1)[0]
    inputs = decl[decl.index("    (fit :"):decl.index("    (body :")]
    post = decl[decl.index("    (post :"):decl.index(" := by\n")]
    require(f"k+n ≤ {frame}" in inputs and "resumeView" in decl, "expected frame recovery through return")
    return f"""
theorem recorded_pointCall {PARAMS} {sig.rstrip()}
    {{w : BitVec 32}} {{imm : BitVec 26}} {{d : Nat}}
    (site : BlSite E (pcAt base i) target w imm)
    (placed : plan (pcAt base i) = some (.bl imm,d))
    (plain : w.extractLsb' 12 20 ≠ 0xD69F0#20)
{inputs}    (body : ∀ z, atSnap s (linked (pcAt base i) t) z → At E target z →
      ∀ before, BlPost before z imm →
      ∃ l u, Run E l z u ∧ At E (pcAt base (i+1)) u ∧ R u ∧ CalleeSavedEq z u ∧
        MemAgreeOn (Protected t.sp k n depth) z u ∧ Recorded plan E P l z u)
{post.replace('Contract E ', 'RecordedContract plan E P ')} := by
  rw [nextPC]
  refine RecordedContract.snapshotCallExact im.good im.det site placed plain ?_
  intro before z _ _ bp _ atZ st
  intro state _ eq
  subst state
  obtain ⟨l,u,run,atU,r,saved,mem,log⟩ := body z st atZ before bp
  obtain ⟨w,hw,eff⟩ := resumeView (k := k) (n := n) (depth := depth) fit bound st run saved mem
  rw [nextPC] at atU
  exact ⟨l,u,run,atU,⟨w,post u w hw (unlinked eff) r,hw⟩,log⟩
"""


def _ready(child, pc, decl):
    spec = child.spec
    name = _camel_name(spec.symbol)
    offsets = re.findall(r"\((\w+) : t.g\[(\d+)\] = t.sp \+ (\d+)#64\)", decl)
    buffers = list(spec.buffers)
    require([b.reg for b in buffers] == [int(r) for _,r,_ in offsets]
            and all(b.active == "True" for b in buffers), "expected placed local buffers")
    local = [int(off) for _,_,off in offsets]
    budget = re.search(r"live.nested access (\d+) (\d+) ",decl)
    require(budget and int(budget[1]) == child.depth, "missing nested byte budget")
    args = [f"(t.sp + {off}#64)" for off in local]
    facts = ["by rw [sp]; dsimp only [zargs]; bv_omega", "lr", "childBudget", "childFrame",
             "world.memory.walk world.sep st.1"]
    for b, (eq, r, off) in zip(buffers,offsets):
        facts.extend([f"h{r}.trans {eq}",
                      f"locals.subspan {off} (by decide) rfl (by decide) (by decide)",
                      f"by left; change (t.sp - {child.depth}#64).toNat + {child.depth} ≤ "
                      f"(t.sp + {off}#64).toNat; rw [withinNat locals {off} (by decide)]; omega"])
        if b.writable:
            facts.append(f"slices ((live.stack access).carry st.1) {off} (by decide)")
    for a,b,rule in pairs(spec):
        require(rule == "apart", "unexpected separation rule")
        facts.append(f"Apart.localSlots locals {local[a.reg]} {local[b.reg]} (by decide) (by decide) "
                     "(by decide)")
    regs = ",".join(f"h{i}" if i < len(buffers) else "_" for i in range(3))
    return f"""  intro z st atZ before bp
  obtain ⟨{regs},lr,sp⟩ := linkRegs st
  rw [gprAt_eq_getElem (by decide)] at {' '.join('h'+str(i) for i in range(len(buffers)))} lr
  have childRoot := live.nested access {child.depth} {budget[2]} (by decide)
  have childBudget := childRoot.carry st.1
  have childFrame := budgetSpan world.stores childRoot
  have locals := budgetSpan world.stores (live.stack access)
  have bottom := childFrame.low
  change (t.sp - {child.depth}#64).toNat + {child.depth} ≤ 2^55 at bottom
  rw [BitVec.toNat_sub,BitVec.toNat_ofNat] at bottom
  let zargs : Standalone.{name}.Args :=
    ⟨t.sp - {child.depth}#64,pcAt base {pc+1},{','.join(args)}⟩
  have ready : Standalone.{name}.Ready E P zargs z := by
    exact ⟨""" + ",\n      ".join(facts).replace("; omega","; rw [BitVec.toNat_sub,BitVec.toNat_ofNat]; omega") + "⟩\n"


def _site(parent, child, pc, decl):
    name, target = map(_camel_name,(parent.spec.symbol, child.spec.symbol))
    inc = f"Standalone.{name}.Incoming.{target}"
    args = re.findall(r"(\w+)\.actual \(t := linked ", decl)
    can = re.findall(r"\((\w+) : GejCanonical ", decl)
    require(len(args) == len(child.spec.buffers)-1 and len(can) == (2 if len(args)==2 else 0),
            "missing point arguments")
    data = " ".join(f"({a}.actual (t := linked (pcAt base {pc}) t) st)" for a in args)
    return _ready(child, pc, decl) + f"""  have back : zargs.lr = {inc}.pc_{pc} + 4#64 := by
    dsimp only [zargs]
    rw [show base = Shared.base Gen.{name}.listing from world.linkedBase.trans (by same_base)]
    show Shared.base Gen.{name}.listing + Gen.{name}.listing.entry + BitVec.ofNat 64 {4*(pc+1)} =
      Shared.base Gen.{name}.listing + Gen.{name}.listing.entry + BitVec.ofNat 64 {4*pc} + BitVec.ofNat 64 4
    by_distance
  obtain ⟨count,out,path,exit,⟨_,value,saved,agree⟩,log⟩ :=
    {inc}.site_{pc} world.placed pt.compat pt.fermat world.k im.good im.det world.code
      back ready {data} {' '.join(can)} atZ
  rw [world.common]
  exact ⟨count,out,path,exit,value,saved,(by rw [sp] at agree; exact agree),log⟩
"""


def _bytes(parent, child, pc, decl):
    outer = _camel_name(parent.spec.symbol)
    name = _camel_name(child.spec.symbol)
    target = _camel_name(child.calls[0][1])
    end, = child.returns
    require("ToBytesState" in decl and "    change u.regs.SP_EL0" in decl,
            "expected serialized output")
    after = decl.split("    change u.regs.SP_EL0",1)[1].split("\n  · intro u w",1)[0]
    after = "    change u.regs.SP_EL0"+after
    after = after.replace("⟨n,u,r,atU,mem,", "⟨n+1,u,r.append last,atU,mem,").replace("⟩,?_⟩","⟩,?_,log⟩")
    after = after.replace("out.r.low","ready.span0.low").replace("child.low","ready.frame.low")
    return _ready(child, pc, decl) + f"""  have clear : Standalone.{name}.Live.Clear zargs.lr := by
    dsimp only [zargs]
    rw [show base = Shared.base Gen.{outer}.listing from world.linkedBase.trans (by same_base)]
    exact Standalone.{name}.Live.clearAt (Shared.base Gen.{outer}.listing + Gen.{outer}.listing.entry
      + BitVec.ofNat 64 {4*(pc+1)}) (by decide +kernel)
  have cont : ∃ w, E.code zargs.lr w := im.code.2 {pc+1} (by decide)
  have low : zargs.lr.toNat < 2^55 := im.low {pc+1} (by decide)
  obtain ⟨n,mid,u,r,cur,out,last,atU,_,log⟩ :=
    Standalone.{name}.internalResult world.k im.good im.det world.code ready
      (rd.actual (t := linked (pcAt base {pc}) t) st) clear low cont
      (Standalone.{name}.placedIndexed world.placed)
      (Standalone.{target}.placedIndexed world.placed) bp atZ
  have rp := returnedPost world.k im.good im.det
    (pc := Standalone.{name}.Live.loc {end}) (lr := zargs.lr)
    ⟨Standalone.{name}.Live.lookup world.code {end} (by decide),cont,low⟩ cur
    ((out.2.1 30 (by decide) (by decide)).trans ready.lr) last
  have post : ToBytesState E zargs.p0 zargs.p1 zargs.stack x z u {end} := by
    obtain ⟨usp,regs,mem,stk,wr,agree⟩ := out
    exact ⟨rp.sp.trans usp, fun i hi lo => rp.gpr.symm ▸ regs i hi lo,
      mem.mono (fun j hj => by rw [rp.frame _,el0ReadByte_seeReset]),
      stk.carry last.walk,wr.carry last.walk,
      fun q hq ho hs => by rw [rp.frame q,el0ReadByte_seeReset,agree q hq ho hs]⟩
  rw [world.common]
""" + indent(dedent(after),"  ") + "\n"


def _wrap(parent, rows, plans, key, decl, imports, visited, mult):
    name = _camel_name(parent.spec.symbol)
    sig, block = decl.split(" := by\n",1)
    index = re.search(r"Contract E \(pcAt base (\w+)\)",sig)[1]
    multiple = not index.isnumeric()
    sites = [int(x) for x in re.findall(rf"\b{index} = (\d+)",sig)] if multiple else [int(index)]
    require(sites and "refine pointCall " in block, "missing concrete point calls")
    args = re.search(r"\(k := \d+\) \(n := \d+\) \(depth := \d+\)",block)[0]
    relation = re.search(r"\(R := .*?\)(?=\s+im )",block)
    post = re.search(r"\(jpost .*\)",block)
    require(bool(post) != bool(relation), "expected a single child projection")
    end = re.search(r"(?m)^  · r?intro u w .*",block)
    require(post or end, "missing child postcondition")
    lifted = []
    for pc in sites:
        require(pc not in visited and rows[pc].tag == "bl", "expected distinct linked calls")
        visited.add(pc)
        child = plans[dict(parent.calls)[pc]]
        target = _camel_name(child.spec.symbol)
        imm, = rows[pc].fields
        origin = f"Standalone.{name}.Incoming.{target}"
        imports.append(f"{program().card}.Standalone.{name}To{target}")
        if child.spec.loops:
            imports.append(f"{program().card}.Standalone.{target}LimbEntry")
            payload = mult(parent, child, pc, decl)
        elif "ToBytesState" in decl:
            sub = _camel_name(child.calls[0][1])
            imports += [f"{program().card}.Standalone.{target}"+m for m in ("Clear","Placed")]
            imports.append(f"{program().card}.Standalone.{sub}Placed")
            payload = _bytes(parent, child, pc, decl)
        else:
            imports.append(f"{program().card}.Standalone.{name}Resume{target}")
            payload = _site(parent, child, pc, decl)
        bound = f"  have small : {pc+1} < Gen.{name}.count := by decide\n" if " small" in payload else ""
        branch = bound + f"""  have branch : BlSite E (pcAt base {pc}) (Standalone.{target}.Live.loc 0)
      (Gen.{name}.words {pc}) {imm}#26 := by
    rw [show base = Shared.base Gen.{name}.listing by rw [world.linkedBase]; same_base]
    exact world.code.bl {origin}.bl_{pc}
  refine recorded_pointCall (i := {pc}) {args}
    {relation[0] if relation else ""} im (by decide) branch (scope.rows {pc} (by decide)) (by decide +kernel)
    (by decide) (by decide) ?_ {post[0] if post else "?_"}
"""
        if post:
            branch += payload
        else:
            branch += "  · "+indent(dedent(payload),"    ").lstrip()+decl_tail(block[end.start():])
        lifted.append(branch.rstrip())
    extra = " (hb : b = world.point)" if "table : TableView" in sig else ""
    bind = f"{PARAMS}\n    (scope : Scope plan E P s base) (world : BodyEnv plan E P s base){extra}"
    sig = _common(sig, name).replace(f"theorem {key} ", f"theorem recorded_{key} {bind}\n    ")
    split = ("  rcases site with "+" | ".join(["rfl"]*len(sites))+"\n") if multiple else ""
    proofs = ["  · "+indent(dedent(x),"    ").lstrip() if multiple else x for x in lifted]
    return sig+" := by\n"+split+"\n".join(proofs)+"\n"


def decl_tail(t):
    return "\n"+t.strip("\n")+"\n"


def emit_point_calls(plan, rows, spec, plans):
    from .record_point_mult import body
    name = _camel_name(plan.spec.symbol)
    imports = [program().kernel+"."+k for k in spec.sources]
    imports += [program().card+".Standalone.BodyEnv",program().card+".NestedWindows",program().card+".MappedWalk",
                f"{program().card}.Standalone.{name}Scope","CertiFFI.Card.Entry.RecordedSnapshotCall",
                "CertiFFI.Card.Entry.RecordedExit"]
    common, = [s for s in spec.sources.values() if "theorem pointCall " in s]
    rules = [_point_rule(common, plan.spec.frame)]
    visited = set()
    for key in spec.methods:
        src, = [s for s in spec.sources.values() if "theorem "+key+" " in s]
        decl = "theorem "+key+" "+src.split("theorem "+key+" ",1)[1].split("\n\n",1)[0]
        rules.append(_wrap(plan,rows,plans,key,decl,imports,visited,body))
    require(visited == {pc for pc, sym in plan.calls if not program().is_scalar(sym)},
            "point coverage disagrees with the scheduled calls")
    opens = dict.fromkeys(l for src in spec.sources.values() for l in src.splitlines() if l.startswith("open "))
    code = "/- SPDX-License-Identifier: Apache-2.0 -/\nmodule\n"
    code += "".join("public import "+x+"\n" for x in dict.fromkeys(imports))
    code += f"""
@[expose] public noncomputable section
namespace {program().kernel}.{spec.owner}
""" + "\n".join(opens) + f"""
open CertiFFI.Card.Entry CertiFFI.Card.Interrupt
open CertiFFI.Card.Walk (BlPost)
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open {program().card} {program().card}.Standalone {program().card}.Shared
open Gen.{name}RecordedBlocks (Scope)
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

variable {{E : Env}} {{base b fe : BitVec 64}} {{s : State}} {{v t : StateSnap}}
  {{α : Type}} [FieldLaw Fp] {{x : Limbs4}} {{j l : GejVal}} {{a : GeVal}}

"""+"\n".join(rules)+f"""
end {program().kernel}.{spec.owner}
end
"""
    return {"PointCalls":code}
