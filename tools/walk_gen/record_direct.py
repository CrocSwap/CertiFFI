# SPDX-License-Identifier: Apache-2.0
"""Lift direct contract consumers without changing tuple patterns or loop induction."""
from .program import program
from dataclasses import dataclass
import re

from .function_entry import _camel_name, require
from .region_link import _end


@dataclass(frozen=True)
class Direct:
    module: str
    source: str
    callee: str
    kind: str
    # Expressions at the header giving the index, bound, walk, SP, cursor and snapshot.
    cursor: tuple[str, ...]
    names: tuple[str, ...]


def _blocks(text, plan, *, extras=None):
    """Move the boundary between block parameters and proof application to Scope."""
    seen = set()
    for m in reversed(list(re.finditer(r"\b(block(\d+)(?:_taken|_fall)?) E ", text))):
        k = int(m[2])
        require(k < len(plan.blocks), "unknown direct block")
        seen.add(m[1])
        parenthesized = text[m.start()-1] == "("
        if parenthesized:
            end = _end(text, m.start()-1)
        else:
            # A direct application runs on a state, its cursor and a snapshot.
            line = re.search(r" \w+ hAt[\w']* h\w+\s*(?:\n|$)", text[m.end():])
            require(line, "unrecognized direct block application")
            end = m.end() + line.start()
        proof = text[m.start():end]
        extra = " route.frame" if plan.blocks[-1].idx == k else ""
        if extras is not None:
            extra = extras.get(k, "")
        text = (text[:m.start()] + "(RecordedPath.ofContract (Scope." + proof +
                " route.scope" + extra + "))" + text[end:])
    expected = {f"block{b.idx}{suffix}" for b in plan.blocks
                for suffix in (("_taken", "_fall") if b.kind in ("cbz", "condBranch") else ("",))}
    require(seen == expected, "missing direct block")
    return text


def _path(text):
    return re.sub(r"\bContract E ", "RecordedPath (Indexed.access deck) E data ", text)


def _callee(source, kind):
    m = re.search(rf"^def {kind}CmovCalleeContract \(E : Env\) \((\w+) : BitVec 64\).*? :=\n(.*?)\n\n",
                  source, re.M | re.S)
    require(m and "Contract E " in m[2], "missing move contract")
    return _path(m[2].replace(m[1], "target").replace("stackDepth", "depth"))


def _move(spec, parent, child, pc, imm, depth):
    """Specialize a typed move to a reached entry, keeping the caller's preservation set."""
    kind = spec.kind
    incoming = f"Standalone.{parent}.Incoming.{child}"
    dst = f"Standalone.{child}"
    return f"""
private def Bound (E : Env) (data : VA → Prop) (pc : VA) (v : State) : Prop :=
  ∃ z : {dst}.Args, z.lr = pc + 4#64 ∧ {dst}.Ready E data z v

private structure Invocation (deck : CT0Route.Context) (E : Env) (data : VA → Prop)
    (pc target : VA) (depth : Nat) (Pre : VA → VA → State → Prop) (u : State) where
  baseEq : deck.base = Shared.base
  linux : LinuxK
  code : LinkedCode E
  source : pc = {incoming}.pc_{pc}
  dest : target = {dst}.Live.loc 0
  stack : depth = {depth}
  preEq : Pre = {kind}CmovPre E 0 (CmovAccess E)
  placed : Indexed.access deck pc = some (.bl {imm}#26,8)
  bind : ∀ v, At E pc u → BlPost u v {imm}#26 → Run E 1 u v → Bound E data pc v

private theorem Invocation.useSite {{deck : CT0Route.Context}} {{E : Env}} {{data : VA → Prop}}
    {{pc target : VA}} {{depth : Nat}} {{Pre : VA → VA → State → Prop}} {{u : State}}
    (inv : Invocation deck E data pc target depth Pre u)
    (good : E.Safe) (det : CodeDet E.code) :
{_callee(spec.callee,kind).replace('(s0 : State)', '(s0 : State) (_bound : Bound E data pc s0)')} := by
  intro v bound lr dst src flag r a P low away scratch t start h
  obtain ⟨rfl,pre,x0,x1,x2,x30,memR,memA⟩ := h
  obtain ⟨z,link,ready⟩ := bound
  have d : dst = z.p0 := x0.symm.trans ((gprAt_eq_getElem (by decide)).trans ready.reg0)
  have b : src = z.p1 := x1.symm.trans ((gprAt_eq_getElem (by decide)).trans ready.reg1)
  have f : flag = z.x2 := by
    rw [← x2,gprAt_eq_getElem (by decide)]
    simpa using ready.scalar2
  have l : lr = z.lr := x30.symm.trans ((gprAt_eq_getElem (by decide)).trans ready.lr)
  subst d b f l
  rw [inv.preEq] at pre
  rw [inv.dest] at start
  rw [inv.stack] at scratch
  obtain ⟨n,y,run,atY,⟨_,val,saved,mem⟩,log⟩ :=
    {incoming}.site_{pc} (r := r) (a := a) inv.baseEq inv.linux good det inv.code
      (link.trans (by rw [inv.source])) ready ⟨pre,memR,memA⟩ start
  exact ⟨n,y,⟨run,log⟩,atY,val,saved,fun q hq => mem q ⟨low q hq,away q hq,scratch q hq⟩⟩
"""


def _route(plan, spec, parent, child, pc, imm, depth):
    """Bind the indexed header to the BL at the reached snapshot."""
    loop, = plan.spec.loops
    block, = [b for b in plan.blocks if b.end == pc]
    require(block.start == loop.head and isinstance(loop.count, int), "expected indexed header")
    tab, = [b for b in plan.spec.buffers if b.rodata_offset]
    addr = f"(Load.layout.rodataBase + BitVec.ofNat 64 ({tab.rodata_offset.replace('layout.', 'Load.layout.')}))"
    kind = spec.kind
    ns = f"Standalone.{parent}"
    incoming = f"{ns}.Incoming.{child}"
    reg, = re.findall(r"gprAt s (\d+) = " + re.escape(tab.name) + r" \+", loop.invariant)
    return f"""
structure Route (deck : CT0Route.Context) (E : Env) (data : VA → Prop)
    (s₀ : State) (base table : VA) where
  baseEq : deck.base = Shared.base
  linux : LinuxK
  code : LinkedCode E
  origin : base = Shared.base Gen.{parent}.listing
  address : table = {addr}
  scope : Scope (Indexed.access deck) E data s₀ base
  sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s₀)
  args : {ns}.Args
  ready : {ns}.Ready E data args s₀

variable {{deck : CT0Route.Context}} {{data : VA → Prop}}

private theorem Route.frame {{E : Env}} {{s₀ : State}} {{base table : VA}}
    (route : Route deck E data s₀ base table) :
    SpanAt data (s₀.regs.SP_EL0 - {plan.spec.frame}#64) {plan.spec.frame} 16 := by
  exact route.ready.frame.subspan {depth} (by decide)
    (by rw [route.ready.sp]; bv_omega) (by decide) (by decide)

private def Route.invoke {{E : Env}} {{s₀ : State}} {{base table : VA}}
    (route : Route deck E data s₀ base table) (i : Nat) (hi : i < {loop.count})
    {{r u : State}} (walk : Walks (seeReset s₀) (seeReset r))
    (sp : r.regs.SP_EL0 = s₀.regs.SP_EL0 - {plan.spec.frame}#64)
    (cursor : gprAt r {reg} = table + BitVec.ofNat 64 ({tab.size // loop.count} * i))
    (snap : atSnap r (block{block.idx}_out base r.regs.gpr r.regs.SP_EL0 none
      (el0ReadByte? (seeReset r))) u) :
    Invocation deck E data (pcAt base {pc}) (Standalone.{child}.Live.loc 0) {depth}
        ({kind}CmovPre E 0 (CmovAccess E)) u := by
  refine ⟨route.baseEq,route.linux,route.code,?_,rfl,rfl,rfl,
    route.scope.rows {pc} (by decide),?_⟩
  · rw [route.origin]; rfl
  intro v atU bp step
  rw [route.address] at cursor
  rw [route.origin] at snap atU ⊢
  have ready := {incoming}.fromLoop_{pc}
    route.ready i hi walk sp cursor (route.ready.memory.walk route.sep walk).present
    atU snap bp step
  refine ⟨_,?_,ready⟩
  exact rfl
"""


def _call(text, parent, child, pc):
    sig, sep, body = text.partition(" := by\n")
    require(sep and body.count("stepBlCall good det site") == 1, "expected snapshot call")
    # The typed site supplies the original callee contract with a reached-state binding.
    match = re.search(r"\(site : BlSite E (\w+) (\w+)\) \(hCallee : \w+CalleeContract E \w+ (\w+) (\w+)\)", sig)
    require(match, "missing typed callee")
    src, target, depth, pre = match.groups()
    sig = sig.replace(match[0], "").replace("(s₀ s_entry : State)",
        f"(s₀ s_entry : State)\n    (inv : Invocation deck E data {src} {target} {depth} {pre} s_entry)")
    body = body.replace("have cCall := stepBlCall good det site", f"""have actual := inv.code.bl Standalone.{parent}.Incoming.{child}.bl_{pc}
  rw [← inv.source] at actual
  have actual' := inv.dest
  have cCall := RecordedPath.call good det actual inv.placed (by decide) inv.bind""")
    body = body.replace("exact site.resume", f"rw [inv.source]; exact ⟨_,inv.code _ _ Standalone.{parent}.Incoming.{child}.continuation_{pc}⟩")
    body = body.replace("fun s_pre hSt_pre =>", "fun s_pre hSt_pre bound =>")
    body = body.replace("have hc := hCallee s_pre", "have hc := inv.useSite good det s_pre bound")
    body = body.replace("refine Contract.conseq", "rw [actual'] at hc\n      refine RecordedPath.conseq")
    body = body.replace("cCall s_entry hAt", "cCall hAt")
    return re.sub(r"\n +\n", "\n", sig + sep + body)


def _lift(spec, plan, text, parent, child, pc, depth):
    """Carry the route through each proof that consumes a contract."""
    target, stack, pre, table = spec.names
    callee = f"{spec.kind}CmovCalleeContract"
    edge = rf"\s+\((\w+) : BlSite E \(pcAt base {pc}\) {target}\)\s+\((\w+) : {callee} E {target} {stack} {pre}\)"
    match = re.search(edge, text)
    require(match, "missing header call")
    args = " ".join(match.groups())
    chunks = re.split(r"(?m)(?=^(?:private )?(?:theorem|structure|def) )", text)
    lifted, glue, names = [], None, {}
    for d in chunks:
        if not re.search(r"\bContract E ", d):
            lifted.append(d)
            continue
        fn = re.match(r"(?:private )?theorem (\w+) ", d)
        require(fn, "expected direct theorem")
        if "stepBlCall good det site" in d:
            require(glue is None, "multiple call styles")
            glue = fn[1]
            lifted.append(_path(_call(d, parent, child, pc)))
            continue
        names[fn[1]] = bool(re.search(r'\(s₀ \w+ : State\)', d.split(' := by')[0]))
        d = re.sub(edge, "", d)
        d = d.replace(f" {target} : BitVec 64", " : BitVec 64")
        d = re.sub(rf"\s+\{{{stack} : Nat\}} \{{{pre} : [^}}]+\}}", "", d)
        d = re.sub(rf"\b{stack}\b", str(depth), d)
        d = re.sub(rf"\b{pre}\b", f"({spec.kind}CmovPre E 0 (CmovAccess E))", d)
        binder = f"(route : Route deck E data s₀ base {table})"
        d, n = re.subn(r"\(s₀(?: \w+)? : State\)", rf"\g<0> {binder}", d, count=1)
        require(n == 1, "missing route anchor")
        d = d.replace("intro s₀ ", "intro s₀ route ")
        if glue and f"{glue} good det {args} " in d:
            invoke = "(route.invoke " + " ".join(spec.cursor) + ")"
            d, n = re.subn(rf"({glue} good det) {args} (s₀ \w+) ", rf"\1 \2 {invoke} ", d)
            require(n == 1, "missing reached child")
        d = d.replace(f" {args} s₀ ", " s₀ ")
        for theorem, pair in names.items():
            anchor = r"s₀ \w+" if pair else "s₀"
            d = re.sub(rf"({theorem} good det hCode(?: hRetCode)? {anchor})\b", r"\1 route", d)
        d = d.replace("stepRetSnap good det hRetCode",
                      f"RecordedPath.ret (scope := data) good det (route.scope.rows {plan.returns[0]} (by decide)) hRetCode")
        lifted.append(_path(d))
    out = _blocks("".join(lifted), plan)
    require(glue and list(names)[-1] == plan.spec.symbol + "_contract" and
            out.count("RecordedPath.ret ") == 1 and out.count("route.invoke ") == 1 and
            not re.search(rf"\b(Contract|stepBlCall|stepRetSnap|{callee})\b", out), "incomplete direct lift")
    return out


def emit_direct(plan, rows, spec):
    """Read the private helpers from the tracked module, reusing its public predicates."""
    require(len(plan.calls) == len(plan.returns) == len(plan.spec.loops) == 1,
            "expected one indexed child loop")
    pc, symbol = plan.calls[0]
    require(rows[pc].tag == "bl" and rows[plan.returns[0]].tag == "ret", "expected BL and RET")
    imm, = rows[pc].fields
    parent, child = _camel_name(plan.spec.symbol), _camel_name(symbol)
    depth = plan.depth - plan.spec.frame
    require(depth > 0 and spec.kind in ("Ge", "Gej") and child == "Ct" + spec.kind + "Cmov",
            "unsupported indexed child")
    require(re.fullmatch(r"EC\.\w+", spec.module), "unexpected direct module")
    base = program().kernel + ".EC"
    ns = base + ".Recorded" + parent
    head, sep, content = spec.source.partition("namespace " + base + "\n")
    require(sep and "public noncomputable section" in head, "unexpected EC module")
    content, sep, _ = content.rpartition("\nend " + base)
    require(sep, "missing namespace end")
    prefix, sep, body = content.partition("\nprivate ")
    require(sep, "missing private helpers")
    opens = "\n".join(line for line in prefix.splitlines()
                      if line.startswith(("open ", "set_option ", "attribute ")))
    imports = [program().kernel + "." + spec.module, "CertiFFI.Card.Entry.RecordedPath",
               program().card + ".MappedWalk", f"{program().card}.Standalone.{parent}Scope",
               f"{program().card}.Standalone.{parent}Resume{child}"]
    code = "/- SPDX-License-Identifier: Apache-2.0 -/\nmodule\n"
    code += "".join(f"public import {m}\n" for m in imports)
    code += f"""
@[expose] public noncomputable section
namespace {ns}
{opens}
open CertiFFI.Card.Entry CertiFFI.Card.Interrupt
open {program().card} {program().card}.Standalone
open {program().kernel}.Gen.{parent}RecordedBlocks (Scope)
set_option maxRecDepth 40000
"""
    code += _move(spec, parent, child, pc, imm, depth)
    code += _route(plan, spec, parent, child, pc, imm, depth)
    code += _lift(spec, plan, "\nprivate " + body, parent, child, pc, depth)
    entry = f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import {program().card}.Standalone.{parent}Direct
public import {program().card}.Standalone.{parent}Live
public import {program().kernel}.EC.Addresses
public import {program().card}.LoadInner

@[expose] public noncomputable section
namespace {ns}
{opens}
open CertiFFI.Card.Entry CertiFFI.Card.Interrupt
open {program().card} {program().card}.Standalone
open {program().kernel}.Gen.{parent}RecordedBlocks (Scope)
set_option maxRecDepth 40000
variable {{deck : CT0Route.Context}} {{data : VA → Prop}}
"""
    entry += _entry(plan, spec, parent)
    close = f"\n\nend {ns}\nend\n"
    return {"Direct": code.rstrip() + close, "DirectEntry": entry.rstrip() + close}


def _entry(plan, spec, name):
    """Project the existing typed pre/post and index domain at the linked entry."""
    out, table = plan.spec.buffers
    index, = plan.spec.scalars
    end, = plan.returns
    require(out.reg == 0 and out.mode == "w" and table.rodata_offset and
            (index.reg, index.bits) == (1, 64) and index.domain == f"{index.name} < {plan.spec.loops[0].count + 1}",
            "expected a bounded index and a single point result")
    ns = f"Standalone.{name}"
    predicate = re.search(r"∧ (EC\.\w+Pre) E base (\w+) tbl (\w+) (\w+) (\w+) s ∧", plan.spec.pre)
    require(predicate and predicate[2] == table.name and predicate[5] == out.name,
            "unrecognized indexed functional input")
    depth = plan.depth - plan.spec.frame
    result = plan.spec.post.replace(index.name + ".toNat", "z.x1.toNat").replace(out.name, "z.p0")
    addr = f"(Load.layout.rodataBase + BitVec.ofNat 64 ({table.rodata_offset.replace('layout.', 'Load.layout.')}))"
    return f"""
theorem linkedAddress : tableAddress (Shared.base Gen.{name}.listing) = {addr} :=
  Shared.tableAt _ (by decide +kernel)

theorem sameRun {{E : Env}} {{s₀ : State}} {{z : {ns}.Args}} {{tbl : Nat → {spec.kind}Val}}
    (hc : deck.base = Shared.base) (linux : LinuxK) (good : E.Safe) (det : CodeDet E.code)
    (code : LinkedCode E) (inside : ∀ q, E.writes q → data q)
    (h : {ns}.Ready E data z s₀)
    (input : {predicate[1]} E (Shared.base Gen.{name}.listing)
      (tableAddress (Shared.base Gen.{name}.listing)) tbl {depth}
      ({spec.kind}CmovPre E 0 (CmovAccess E)) z.p0 s₀)
    (P : VA → Prop) (low : ∀ q, P q → Untagged q)
    (away : ∀ q, P q → ¬ InRange z.p0 {out.size} q)
    (scratch : ∀ q, P q → ¬ InStackScratch s₀.regs.SP_EL0 {plan.depth} q)
    (start : At E ({ns}.Live.loc 0) s₀) :
    ∃ n t, Run E n s₀ t ∧ At E z.lr t ∧
      (Mapped data t ∧ ({result}) t) ∧
      Recorded (Indexed.access deck) E data n s₀ t := by
  have sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s₀) := by
    obtain ⟨_,_,_,cur⟩ := start
    exact cur.sep
  let route : Route deck E data s₀ (Shared.base Gen.{name}.listing)
      (tableAddress (Shared.base Gen.{name}.listing)) :=
    ⟨hc,linux,code,rfl,linkedAddress,
      Scope.ofIndexed hc ⟨inside,h.memory.low,h.memory.normal⟩ rfl,sep,z,h⟩
  have path := {plan.spec.symbol}_contract (tbl := tbl) good det ({ns}.Live.code code)
    ({ns}.Live.lookup code {end} (by decide)) s₀ route z.lr z.p0 z.x1 P h.domain1 low away scratch
  obtain ⟨n,t,log,exit,post⟩ := path s₀ start
    ⟨rfl,input,(gprAt_eq_getElem (by decide)).trans h.reg0,
      (gprAt_eq_getElem (by decide)).trans (by simpa using h.scalar1),
      (gprAt_eq_getElem (by decide)).trans h.lr⟩
  exact ⟨n,t,log.run,exit,⟨h.memory.afterRun start log.run,post⟩,log.log⟩
"""
