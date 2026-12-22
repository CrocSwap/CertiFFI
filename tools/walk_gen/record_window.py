# SPDX-License-Identifier: Apache-2.0
"""Reuse the scheduled child-entry projection over an anchored permissions budget."""
import re

from .function_entry import _camel_name, active, addr, emit_call, key, require


def windows(parent, children, names):
    top = parent.depth - parent.spec.frame
    offset = children.reserve - top
    require(offset >= 0 and offset % 16 == 0, "unaligned caller grant")
    return f"""
theorem LocalFrame.budget (p : Permissions E c) :
    ByteBudget E c.s₀ (c.sp - {top}#64) {parent.depth} := by
  have b := p.stack.slice {offset//16} {parent.depth} (by decide)
  rw [show c.sp - {children.reserve}#64 + BitVec.ofNat 64 (16 * {offset//16}) =
    c.sp - {top}#64 by bv_omega] at b
  exact b

theorem LocalFrame.outside (ctx : LocalFrame plan E P base {names})
    (p : Permissions E c) {{q : VA}} {{n d : Nat}} (span : SpanAt P q n d)
    (pos : 0 < n) (sep : ∀ j, j < n → c.outside (q + BitVec.ofNat 64 j)) :
    Apart (c.sp - {top}#64) {parent.depth} q n := by
  have full := budgetSpan ctx.stores p.stack
  have away := Apart.outside full span (by decide) pos (by
    intro j hj
    have h := sep j hj
    unfold Call.outside at h
    rw [show c.sp - {children.reserve}#64 = c.init.sp - {children.reserve+parent.spec.frame}#64 by
      unfold Call.sp; bv_omega]
    exact h)
  have sub := away.subwindows full span {offset} 0 (u := {parent.depth}) (v := n)
    (by decide) (by omega)
  rw [show c.sp - {children.reserve}#64 + BitVec.ofNat 64 {offset} =
    c.sp - {top}#64 by bv_omega] at sub
  simpa using sub
"""


def ready(parent, child, rows, pc, children, bind, fields):
    vals, needs, args = emit_call(parent.spec, child.spec, rows, pc, child.depth,
                                 caller_depth=parent.depth, projection=True)
    top = parent.depth - parent.spec.frame
    child_name = _camel_name(child.spec.symbol)
    require(len(needs) == len(bind.pointers)+1 and needs[0].startswith("(sp : "),
            "unexpected parent snapshot signature")
    def subst(text):
        text = text.replace("a.stack", f"(c.sp - {top}#64)").replace("pc + 4#64","lr")
        text = re.sub(r"a\.p(\d+)",r"c.init.g[\1]",text)
        text = re.sub(r"a\.x(\d+)",r"(WordResult.low c.init.g[\1])",text)
        return text.replace("snap.", bind.snap+".")
    require(bind.site and bind.locate and ".Post (" in bind.post, "expected a placed call")
    loc = bind.post.split(".Post ",1)
    fn = loc[1][1:].split()[0]
    text = f"""  have loc := {bind.locate} base tab h
  have budget := LocalFrame.budget (c := c) p
  have frame := budgetSpan ctx.stores budget
  have sp : {subst(needs[0][6:-1])} := by
    exact h.sp.trans (by bv_omega)
"""
    for need, field in zip(needs[1:], bind.pointers):
        name, ty = subst(need[1:-1]).split(" : ")
        require(name.startswith(("arg","low")), "expected register evidence")
        text += f"  have {name} : {ty} := by\n"
        if "→" in ty:
            text += "    intro _\n"
        unfold = f"{fn},linked,Vector.getElem_setIfInBounds"
        if "c.sp -" in ty:
            slot = re.search(r" \+ (\d+)#64$", ty)
            require(slot and int(slot[1]) >= top, "expected local offset")
            unfold += f",{loc[0]}.Call.{field}"
            text += f"""    have val := loc.{field}
    simp only [{unfold}] at val
    refine val.trans ?_
    change c.sp + {int(slot[1])-top}#64 = _
    bv_omega
"""
        else:
            reg = re.fullmatch(r"(?:arg|low)(\d+)", name)
            require(reg and int(reg[1]) < 30, "expected non-link register")
            text += f"    simpa only [{unfold},if_neg (by decide : (30 : Nat) ≠ {reg[1]}),WordResult.low] using loc.{field}\n"
    args[0] = "by rw [bp.sp,atU.2.2.1,sp]; dsimp only [z]; bv_omega"
    joined = ",\n    ".join(args)
    joined = joined.replace("(h.memory.atSnapshot atU filled).jump bp run", "ctx.memory.walk ctx.sep snap.1")
    joined = joined.replace("start.1","st.1").replace("h.budget.carry w","budget.carry snap.1").replace("h.frame","frame")
    joined = joined.replace("(by simp)", "(by simp [z])")
    for b in active(parent.spec):
        r = key(b)
        if f"h.span{r}" not in joined:
            continue
        value = addr(b) if b.reg is None else f"c.init.g[{r}]"
        guard = "c.a.nd.isSome → " if b.active != "True" else ""
        fields[r] = f"  span{r} : {guard}SpanAt P {value} {b.size} {b.align}"
        if b.reg is None:
            fields["table"] = f"  {r} : tab.ptr = {value}"
            sep = f"(by rw [← ctx.{r}]; exact site.table)"
        else:
            require(0 < b.reg <= len(children.apart), "missing input separation")
            sep = children.apart[b.reg-1]
        if guard:
            require(len(parent.spec.scalars) == 1 and parent.spec.scalars[0].bits == 32,
                    "expected one low-word option flag")
            flag = parent.spec.scalars[0].reg
            text += f"""  have span{r} (g : (WordResult.low c.init.g[{flag}]).toNat ≠ 0) :=
    ctx.span{r} (a.flag.mp (fun e => g (by rw [e]; rfl)))
  have apart{r} (g : (WordResult.low c.init.g[{flag}]).toNat ≠ 0) :=
    ctx.outside p (span{r} g) (by decide) ({sep} (a.flag.mp (fun e => g (by rw [e]; rfl))))
"""
            joined = joined.replace(f"h.span{r}", f"span{r}")
        else:
            text += f"  have apart{r} := ctx.outside p ctx.span{r} (by decide) {sep}\n"
            joined = joined.replace(f"h.span{r}", f"ctx.span{r}")
        joined = joined.replace(f"h.apart{r}", f"apart{r}")
    require("h." not in joined, "unbound parent projection")
    return text + f"""  let z : {child_name}.Args := ⟨{','.join(subst(v) for v in vals)}⟩
  have ready : {child_name}.Ready E P z s := by
    exact ⟨{joined}⟩
"""
