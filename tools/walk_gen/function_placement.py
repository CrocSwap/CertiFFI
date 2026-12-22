# SPDX-License-Identifier: Apache-2.0
"""Discharge pre-RET FE linkage from the transitive decoded call schedule."""
import re

from .ct0 import _camel_name
from .encodings import require
from .function_entry import CARD, HEADER, ROOT, active


def emit_placement(plan, plans):
    """The linked FE adapters currently have a single nested call chain."""
    chain = [plan]
    while chain[-1].calls:
        require(len(chain[-1].calls) == 1, "need multi-edge linked adapter")
        nxt = plans[chain[-1].calls[0][1]]
        require(nxt not in chain, "cycle in body closure")
        chain.append(nxt)
    spec = plan.spec
    require(spec.symbol.startswith("ct_fe_") and spec.pre and spec.post, "missing FE predicates")
    names = [_camel_name(p.spec.symbol) for p in chain]
    name = names[0]
    ns = f"{CARD}.Standalone.{name}"
    imports = [f"{CARD}.StoppedPlacement", f"{ROOT}.CTKernel.Gen.{name}Blocks", f"{CARD}.Standalone.{name}Entry"]
    members = [f"  here : ∀ i < {name}.count, loc i ≠ lr"]
    away = ["fun i hi => Standalone.safe.miss _ _ (placed i hi)"]
    if plan.calls:
        pc, _ = plan.calls[0]
        child = names[1]
        imports += [f"{CARD}.Standalone.{name}Call{pc}", f"{CARD}.Standalone.{child}Placement"]
        members.append(f"  child : Standalone.{child}.Outside lr")
        away.append(f"Standalone.{child}.terminalOutside")
    hdr = HEADER.replace(f"{CARD}.WindowFacts", "\npublic import ".join(imports))
    text = hdr + f"""
namespace {ns}
open FunctionEntry CertiFFI.Card.Entry CertiFFI.Math.Limbs4 FE
open CertiFFI.Card.Rules.Release.Export.KitMem

def loc (i : Nat) : VA := base {name}.listing + {name}.entry + BitVec.ofNat 64 (4 * i)

theorem placed (i : Nat) (hi : i < {name}.count) : env.code (loc i) ({name}.words i) :=
  Shared.code {name}.listing (by repeat first | exact .head _ | apply List.Mem.tail) i hi

theorem code : {name}Blocks.CodeAt env (base {name}.listing) := by
  first
  | exact placed
  | exact ⟨fun i hi => placed i
      ((by decide +kernel : ∀ k ∈ {name}Blocks.blockIndices, k < {name}.count) i hi),
      fun i hi => ⟨_,placed i hi⟩⟩

structure Outside (lr : VA) : Prop where
""" + "\n".join(members) + f"""

theorem terminalOutside : Outside env.ret := ⟨{','.join(away)}⟩

variable {{lr : VA}}
theorem Outside.lookup (clear : Outside lr) (i : Nat) (hi : i < {name}.count) :
    (stopAt env lr).code (loc i) ({name}.words i) :=
  ⟨placed i hi,clear.here i hi⟩

theorem textLow : (base {name}.listing + {name}.entry).toNat + 4 * {name}.count ≤ 2^55 := by
  decide +kernel
"""
    if plan.calls:
        text += f"""
theorem childOutside_{pc} : Standalone.{child}.Outside (pc_{pc} + 4#64) := by
"""
        for j, sub in enumerate(names[1:]):
            if j + 2 < len(names):
                text += "  refine ⟨?_,?_⟩\n"
            else:
                text += "  refine ⟨?_⟩\n"
            text += f"  · exact outsideText _ _ _ Standalone.{sub}.textLow (by decide +kernel)\n"
        text += f"""
theorem Outside.bl (clear : Outside lr) :
    BlSite (stopAt env lr) (loc {pc}) (Standalone.{child}.loc 0)
      ({name}.words {pc}) (({name}.words {pc}).extractLsb' 0 26) :=
  stoppedBl bl_{pc} (clear.here {pc} (by decide)) (clear.child.here 0 (by decide))

theorem Outside.resume (clear : Outside lr) :
    (stopAt env lr).code (loc {pc+1}) ({name}.words {pc+1}) :=
  clear.lookup {pc+1} (by decide)

theorem resumeLow : (loc {pc+1}).toNat < 2^55 := by decide +kernel
"""
    return text + _functional(plan, chain, names) + f"\nend {ns}\nend\n"


def _functional(plan, chain, names):
    spec, name = plan.spec, names[0]
    bufs = sorted(active(spec), key=lambda b: b.reg)
    args = [f"z.p{b.reg}" for b in bufs]
    vals = [b.name.removesuffix("Ptr") for b in bufs if b.mode == "r" or len(bufs) == 1]
    off = plan.depth - spec.frame
    sp = f"(z.stack + {off}#64)" if off else "z.stack"
    subst = {"E": "env", "s₀": "s₀", "sp1": sp}
    subst.update({b.name: f"z.p{b.reg}" for b in bufs})
    subst.update({x.name: f"z.x{x.reg}.toNat" for x in spec.scalars})

    def resolve(term):
        return re.sub(r"\w+", lambda m: subst.get(m[0], m[0]), term)

    text = f"""
theorem Ready.input {{P : VA → Prop}} {{z : Args}} {{s₀ : State}}
    (h : Ready env P z s₀) : ∃ {' '.join(vals)}, ({resolve(spec.pre)}) s₀ := by
  have stk := h.budget.toStackBudget
  have hsp := h.sp
"""
    if off:
        text += f"""  have bot : z.stack + {off}#64 - {off}#64 = z.stack := BitVec.add_sub_cancel _ _
  have sp₁ : z.stack + {off}#64 + {spec.frame}#64 = z.stack + {plan.depth}#64 := by
    rw [BitVec.add_assoc]; rfl
"""
    for b in bufs:
        r = b.reg
        text += f"""  have x{r} := h.reg{r}
  have read{r} := h.memory.read h.span{r}
  have in{r} := h.apart{r}.excludes h.frame h.span{r}
"""
        if b.writable:
            text += f"""  have wr{r} := fieldWrite h.span{r} h.writeSlice{r}
  have out{r} := h.apart{r}.flip.excludes h.span{r} h.frame
"""
        v = b.name.removesuffix("Ptr")
        if v in vals:
            text += f"  obtain ⟨{v},bytes{r}⟩ := h.memory.value h.span{r}\n"
    for scalar in spec.scalars:
        text += f"  have count{scalar.reg} := h.scalar{scalar.reg}\n"
    text += "  refine ⟨" + ",".join(vals) + ",?_⟩\n"
    pred = re.search(r"FE\.(\w+State)\b", spec.pre)
    if pred:
        rules = [pred[1]] + (["bot", "sp₁"] if off else [])
        if spec.scalars:
            rules += ["BitVec.ofNat_toNat", "BitVec.setWidth_eq"]
        text += "  simp only [" + ",".join(rules) + "]\n"
    text += "  repeat' first | assumption | (intros; exact True.intro) | (intros; rfl) | constructor\n"
    text += f"""
theorem restored {{P : VA → Prop}} {{z : Args}} {{s₀ : State}}
    (h : Ready env P z s₀) ({' '.join(vals)} : Limbs4)
    (t : State) (post : ({resolve(spec.post)}) t) : t.regs.gpr[30] = z.lr := by
  apply Eq.trans _ h.lr
  first
  | exact post.callee 30 (by decide) (by decide)
  | exact post.1.callee 30 (by decide) (by decide)
  | exact post.2.1 30 (by decide) (by decide)
  | exact post.2.2.1 30 (by decide) (by decide)

theorem functional {{P : VA → Prop}} {{z : Args}} {{s₀ : State}}
    (h : Ready env P z s₀) (clear : Outside z.lr) ({' '.join(vals)} : Limbs4) :
    Contract (stopAt env z.lr) (loc 0) (loc ({name}.count - 1))
      ({resolve(spec.pre)})
      ({resolve(spec.post)}) := by
"""
    if not plan.calls:
        text = text.replace("(h : Ready env P z s₀) (clear", "(_h : Ready env P z s₀) (clear")
    body = "linked_body" if plan.calls else "contract"
    parts = [f"FE.{spec.symbol}_{body} (stopAt env z.lr)",
             "(stopAt_safe Standalone.safe _) (stopAt_det Standalone.det _)"]
    parts.extend(f"(base {n}.listing)" for n in names)
    if not plan.calls:
        parts.append("clear.lookup")
    parts.extend(args)
    if plan.calls:
        parts.append(sp)
    parts.extend(vals)
    parts.extend(f"z.x{x.reg}.toNat z.x{x.reg}.isLt" for x in spec.scalars)
    sites = [p.calls[0][0] for p in chain[:-1]]
    for n, pc in zip(names, sites):
        parts.append(f"({n}.words {pc}) (({n}.words {pc}).extractLsb' 0 26)")
    parts.append("s₀")
    if plan.calls:
        for j, n in enumerate(names):
            c = "clear" + ".child" * j
            if j == len(sites):
                parts.append(f"{c}.lookup")
            else:
                # Both legacy code shapes are projections of the same full listing.
                parts.append(f"""(by
        first
        | exact fun i hi _ => {c}.lookup i hi
        | exact ⟨⟨fun i hi => {c}.lookup i
            ((by decide +kernel : ∀ k ∈ {n}Blocks.blockIndices, k < {n}.count) i hi),
            fun i hi => ⟨_,{c}.lookup i hi⟩⟩,
            {c}.lookup ({n}.count - 1) (by decide)⟩)""")
        parts.extend("clear" + ".child"*j + ".bl" for j in range(len(sites)))
        if spec.loops:
            parts.append("textLow")
        parts.extend(f"Standalone.{n}.resumeLow" for n in names[:-1])
        if off or not any(b.writable for b in bufs):
            for b in bufs:
                if b.mode == "r":
                    parts.append(f"(by\n          try rw [BitVec.add_sub_cancel]\n          exact h.apart{b.reg}.excludes h.frame h.span{b.reg})")
        for b in bufs:
            if not b.writable:
                continue
            r = b.reg
            if off and spec.loops:
                parts.append(f"""((h.apart{r}.suffix (off := {off}) (size := {spec.frame}) h.frame (by decide)).flip.excludes
        h.span{r} (h.frame.subspan {off} (by decide) rfl (d := 16) (by decide) (by decide)))""")
            else:
                parts.append(f"(by\n          try rw [BitVec.add_sub_cancel]\n          exact h.apart{r}.flip.excludes h.span{r} h.frame)")
    return text + "  refine Contract.conseq ?_ (" + "\n    ".join(parts) + """) ?_
  all_goals
    intro t orig
    first
    | simpa only [IsZeroState,SqrState,SqrNFrontState,SqrNTailState,
        stackStop,writeStop,outStop,normStop] using orig
    | cases orig
      constructor <;> first
        | assumption
        | apply stackStop.mpr; assumption
        | apply (stackStop (lr := z.lr)).mp; assumption
        | apply writeStop.mpr; assumption
        | apply (writeStop (lr := z.lr)).mp; assumption
"""
