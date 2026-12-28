# SPDX-License-Identifier: Apache-2.0
"""Generate placed entries and BL argument joins from the shared ABI.

A rejected description requires extending the joint.
A suggested binding never substitutes for an equality at the live BL.
"""
from .program import program
import re
from itertools import combinations
from .ct0 import _camel_name
from .encodings import require


def lean_header():
    return f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import {program().card}.WindowFacts

@[expose] public noncomputable section
open CertiFFI.Card.Walk IsaWitness.Release.Export.Walk CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Walk.Region
open IsaWitness.Release.Export.Walk.CalleeFrame (retX30Fields)
open CertiFFI.Card.Interrupt CertiFFI.Card.Walk.OpStep
open {program().kernel} {program().gen}
open {program().card} {program().card}.Shared {program().card}.Standalone
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
"""


def active(spec):
    for b in spec.buffers:
        if b.size == 0 or b.active == "False":
            continue
        require((b.reg is None or b.reg < 30) and 16 % b.align == 0,
                f"{b.name}: unsupported standalone placement")
        yield b


def key(b):
    return b.reg if b.reg is not None else b.name


def located(b):
    """Offsets of constants are fields of the layout at the address of `Load`."""
    return re.sub(r"\blayout\.", "Load.layout.", b.rodata_offset)


def addr(b):
    return f"a.p{b.reg}" if b.reg is not None else f"(Load.layout.rodataBase + BitVec.ofNat 64 ({located(b)}))"


def capacity(b):
    if isinstance(b.size, int):
        return b.size
    require(b.capacity is not None, f"{b.name}: missing standalone capacity")
    return b.capacity


def expr(term, spec, prefix="a."):
    subst = {s.name: f"{prefix}x{s.reg}.toNat" for s in spec.scalars}
    return re.sub(r"\w+", lambda m: subst.get(m[0], m[0]), str(term))


def layout(spec, depth):
    """Allocate exact-alias groups above SP, keeping actual byte residues."""
    require(spec.frame <= depth <= 4096 and depth % 16 == 0, "bad stack reservation")
    bufs = [b for b in active(spec) if b.reg is not None]
    groups = {b.name: b.name for b in bufs}
    for x, y in spec.exact:
        if x in groups and y in groups:
            a, b = groups[x], groups[y]
            groups = {k: a if v == b else v for k, v in groups.items()}
    allowed = spec.exact + spec.aliases + spec.disjoint_or_same
    for a, b in combinations(groups, 2):
        if groups[a] == groups[b]:
            require((a,b) in allowed or (b,a) in allowed, "exact alias violates separation")
    slots, top = {}, 4096
    for group in dict.fromkeys(groups.values()):
        members = [b for b in bufs if groups[b.name] == group]
        size = max(map(capacity, members))
        residue = members[0].residue
        require(all(b.residue == residue for b in members), "inconsistent exact-alias offsets")
        top = (top - size - residue) // 16 * 16
        slots[group] = top + residue
    require(depth <= top, f"{spec.symbol}: frame and buffers exceed private stack")
    return top, {b.reg: slots[groups[b.name]] for b in bufs}


def relation(spec, a, b):
    pair = ((a.name, b.name), (b.name, a.name))
    for k in ("aliases", "exact", "disjoint_or_same"):
        if any(p in getattr(spec, k) for p in pair):
            return k
    return "apart"


def pairs(spec):
    for a, b in combinations(active(spec), 2):
        rule = relation(spec, a, b)
        if rule != "aliases":
            yield a, b, rule


def emit_entry(spec, depth, *, with_field=None):
    """Standalone entry with a free LR and public scalar parameters."""
    from .active_buffers import active_premise
    name = _camel_name(spec.symbol)
    sp, slots = layout(spec, depth)
    bot = sp - depth
    regs = {r: f"slot {off}" for r, off in slots.items()}
    params, args, domains = " (lr : VA)", " lr", ""
    for s in spec.scalars:
        require(s.reg < 30, "reserved scalar register")
        params += f" (x{s.reg} : BitVec {s.bits})"
        args += f" x{s.reg}"
        regs[s.reg] = f"x{s.reg}.zeroExtend 64"
        if s.domain != "True":
            domains += f" (domain{s.reg} : {expr(s.domain,spec,'')})"
    bank = "".join(f"if j.val = {r} then {value} else\n    " for r, value in regs.items())
    ns = f"{program().card}.Standalone.{name}"
    site = f"(site{args})"
    start = f"({site}.start i)"
    fields = ["stack : VA", "lr : VA"]
    values = [f"slot {bot}", "lr"]
    pre, whole = [], []
    simp = "by simp [FunctionEntry.start,site,redirectAt]"

    def add(prop, term, *bs):
        if bs:
            label, body = prop.split(" : ", 1)
            guarded = active_premise(bs, body)
            prop = label + " : " + expr(guarded, spec)
            if guarded != body:
                term = "fun " + "_ " * (guarded.count("→") - body.count("→")) + "=> " + term
        pre.append((prop, term))

    add(f"sp : s.regs.SP_EL0 = a.stack + {depth}#64",
        f"by change slot {sp} = slot {bot} + {depth}#64; decide +kernel")
    add("lr : s.regs.gpr[30] = a.lr", f"{site}.link i")
    add(f"budget : ByteBudget E s a.stack {depth}", f"{site}.grant i {bot//16} {depth} (by decide)")
    add(f"frame : SpanAt P a.stack {depth} 16",
        f"{site}.span i {bot} {depth} 16 (by decide) (by decide) (by decide)")
    add("memory : Mapped P s", f"mapped {site} i")
    positions = {}
    for b in active(spec):
        r, n, al, p = key(b), b.size, b.align, addr(b)
        cap = capacity(b)
        dyn = isinstance(n, str)
        if dyn:
            domains += f" (fit{r} : {expr(n,spec,'')} ≤ {cap})"
        if b.reg is None:
            require(b.rodata_offset and not dyn and not b.writable, "missing static rodata window")
            pos = p
            span = f"rodata ({located(b)}) {cap} {al} (by decide +kernel) (by decide +kernel) (by decide +kernel)"
        else:
            off = slots[r]
            pos = f"(slot {off})"
            fields.append(f"p{r} : VA")
            values.append(f"slot {off}")
            add(f"reg{r} : s.regs.gpr[{r}] = {p}", simp + "; rfl", b)
            span = f"{site}.span i {off} {cap} {al} (by decide) (by decide) (by decide)"
            if dyn:
                span = f"({span}).subspan 0 (by simpa [fixture] using fit{r}) (by simp [fixture]) (by decide) (by decide)"
        positions[r] = pos
        add(f"span{r} : SpanAt P {p} {n} {al}", span, b)
        full = f"(show Apart (slot {bot}) {depth} {pos} {cap} from by unfold Apart; decide +kernel)"
        add(f"apart{r} : Apart a.stack {depth} {p} {n}",
            full + (f".shrink (by decide) fit{r}" if dyn else ""), b)
        if b.writable:
            fit = f"(by exact Nat.le_trans (Nat.add_le_add_left fit{r} {off}) (by decide))" if dyn else "(by decide)"
            add(f"writeSlice{r} : ∀ off m, off + m ≤ {n} → "
                f"WriteNormalOK E s ({p} + BitVec.ofNat 64 off) m",
                f"slices ({site}.stack i) {off} {fit}", b)
            if not dyn and b.active == "True":
                whole.append(f"""
theorem Ready.write{r} {{E : Env}} {{P : VA → Prop}} {{a : Args}} {{s : State}}
    (h : Ready E P a s) : WriteNormalOK E s {p} {n} := by
  simpa using h.writeSlice{r} 0 {n} (by decide)
""")
    for s in spec.scalars:
        fields.append(f"x{s.reg} : BitVec {s.bits}")
        values.append(f"x{s.reg}")
        add(f"scalar{s.reg} : s.regs.gpr[{s.reg}].extractLsb' 0 {s.bits} = a.x{s.reg}",
            simp.replace("site,", "site,fixture,") + " <;> apply BitVec.eq_of_toNat_eq <;> simp <;> omega")
        if s.domain != "True":
            add(f"domain{s.reg} : {expr(s.domain,spec)}", f"domain{s.reg}")
    for a, b, rule in pairs(spec):
        l, r = key(a), key(b)
        eq = f"{addr(a)} = {addr(b)}"
        apart = f"Apart {addr(a)} {a.size} {addr(b)} {b.size}"
        proof = (f"(show Apart {positions[l]} {capacity(a)} {positions[r]} {capacity(b)} "
                 "from by unfold Apart; decide +kernel)")
        if any(isinstance(x.size, str) for x in (a,b)):
            proof += ".shrink " + " ".join(f"fit{key(x)}" if isinstance(x.size,str) else "(by decide)" for x in (a,b))
        if rule == "exact":
            apart, proof = eq, "rfl"
        elif rule == "disjoint_or_same":
            apart, proof = eq + " ∨ " + apart, "Or.inr " + proof
        add(f"alias{l}_{r} : " + apart, proof, a, b)
    hdr = lean_header().replace(".WindowFacts", ".PlacementFacts")
    if any("SHA.Hmac." in s.domain for s in spec.scalars):
        hdr = hdr.replace("@[expose]", f"public import {program().kernel}.SHA.Hmac\n\n@[expose]")
    static = any(b.rodata_offset for b in spec.buffers)
    text = hdr + f"""
namespace {ns}
open FunctionEntry
structure Args where
  """ + "\n  ".join(fields) + f"""

{"section" + chr(10) + "variable [Load]" + chr(10) + chr(10) if static else ""}structure Ready (E : Env) (P : VA → Prop) (a : Args) (s : State) : Prop where
  """ + "\n  ".join(p for p, _ in pre) + f"""

{''.join(whole)}
{'end' + chr(10) + chr(10) if static else ''}section
variable [Load]

theorem textCode (j : Nat) (hj : j < {name}.count) :
    env.code (base {name}.listing + {name}.entry + BitVec.ofNat 64 (4 * j)) ({name}.words j) :=
  code {name}.listing (by repeat first | exact .head _ | apply List.Mem.tail) j hj

end

section
attribute [local instance] Load.signed

def site{params} : FunctionEntry lr :=
  ⟨base {name}.listing + {name}.entry + BitVec.ofNat 64 (4 * 0),slot {sp},
   Vector.ofFn (fun j => {bank}if j.val = 30 then lr else 0),
   ⟨_,textCode 0 (by decide)⟩,by simp⟩

def fixture{params} : Args := ⟨{','.join(values)}⟩

theorem ready{params}{domains} (i : Fin 2) :
    Ready env scope (fixture{args}) {start} := by
  refine ⟨""" + ",\n    ".join(t for _, t in pre) + "⟩\n\nend\n"
    if with_field is None:
        with_field = program().is_field(spec.symbol) and spec.pre
    if with_field:
        text = text.replace("@[expose]", f"public import {program().card}.StoppedPlacement\n\n@[expose]")
        text += "\nopen CertiFFI.Math.Limbs4 FE CertiFFI.Card.Rules.Release.Export.KitMem\n"
        text += "\nsection\nvariable [Load]\n" + field_input(spec, depth) + "\nend\n"
        text += "\nsection\nattribute [local instance] Load.signed\n"
        text += field_entry(spec, depth, sp, slots, params, args, site, start) + "\nend\n"
    return text + f"\nend {ns}\nend\n"


def field_terms(spec, depth, *, env="env"):
    bufs = sorted(active(spec), key=lambda b: b.reg)
    args = [f"z.p{b.reg}" for b in bufs]
    vals = [b.name.removesuffix("Ptr") for b in bufs if b.mode == "r" or len(bufs) == 1]
    off = depth - spec.frame
    sp = f"(z.stack + {off}#64)" if off else "z.stack"
    subst = {"E": env, "s₀": "s₀", "sp1": sp}
    subst.update({b.name: f"z.p{b.reg}" for b in bufs})
    subst.update({x.name: f"z.x{x.reg}.toNat" for x in spec.scalars})

    def resolve(term):
        return re.sub(r"\w+", lambda m: subst.get(m[0], m[0]), term)

    return bufs, args, vals, off, sp, resolve


def field_input(spec, depth, *, live=False):
    env = "E" if live else "env"
    theorem = "chainInput {E : Env}" if live else "input"
    bufs, _, vals, off, _, resolve = field_terms(spec, depth, env=env)
    text = f"""
theorem Ready.{theorem} {{P : VA → Prop}} {{z : Args}} {{s₀ : State}}
    (h : Ready {env} P z s₀) : ∃ {' '.join(vals)}, ({resolve(spec.pre)}) s₀ := by
  have stk := h.budget.toStackBudget
  have hsp := h.sp
"""
    if off:
        text += f"""  have bot : z.stack + {off}#64 - {off}#64 = z.stack := BitVec.add_sub_cancel _ _
  have sp₁ : z.stack + {off}#64 + {spec.frame}#64 = z.stack + {depth}#64 := by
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
    return text


def field_entry(spec, depth, sp, slots, params, args, site, start):
    """Instantiate the existing FE.Workspace adapter selected by the symbol."""
    bufs = sorted(active(spec), key=lambda b: b.reg)
    require(all(b.size == 32 and b.align == 8 for b in bufs), "need FE byte adapter")
    locs = [slots.get(i, slots[0]) for i in range(3)]
    pos = " ".join(f"(slot {v})" for v in [sp, *locs])
    operands = [f"FE.operandAt ({site}.stack i) {sp//16} {v//8} (by decide) (by decide)" for v in locs]
    text = f"""
theorem access{params} (i : Fin 2) :
    FE.CallAccess env {start} {pos} {depth} := by
  apply FE.Workspace.access
  exact ⟨FE.scratchAt ({site}.stack i) {sp//16} {depth} (by decide) (by decide) (by decide),
    """ + ",\n    ".join(operands) + "⟩\n"
    names = {"E": "env", "s₀": start, "sp1": f"(slot {sp} - {spec.frame}#64)"}
    names.update({b.name: f"(slot {slots[b.reg]})" for b in bufs})
    names.update({s.name: f"x{s.reg}.toNat" for s in spec.scalars})
    pred = re.sub(r"\w+", lambda m: names.get(m[0], m[0]), spec.pre)
    inputs = [b for b in bufs if "r" in b.mode and (b.mode == "r" or len(bufs) == 1)]
    vals = [b.name.removesuffix("Ptr") for b in inputs]
    text += f"""
theorem joint{params} (i : Fin 2) :
    At env {site}.pc {start} ∧
    Ready env scope (fixture{args}) {start} ∧
    FE.CallAccess env {start} {pos} {depth} ∧
    ∃ {' '.join(vals)}, ({pred}) {start} := by
  have h := ready{args} i
  refine ⟨{site}.initial i,h,access{args} i,?_⟩
"""
    off = depth - spec.frame
    bot = f"slot {sp-depth}" + (f" + {off}#64" if off else "")
    if "sp1" in spec.pre:
        text += f"  rw [show slot {sp} - {spec.frame}#64 = {bot} by decide +kernel]\n"
    return text + "  exact h.input\n"


def pointers(caller, rows, pc, depth):
    """Compute candidate live bindings. The emitted theorem checks them on the snapshot."""
    require(0 <= pc < len(rows) - 1 and rows[pc].tag == "bl", "expected BL and continuation")
    regs = {b.reg: (b.reg, 0) for b in active(caller) if b.reg is not None}
    regs[31] = (None, depth)

    def transfer(dst, src, delta):
        if src in regs:
            root, off = regs[src]
            regs[dst] = root, off + delta
        else:
            regs.pop(dst, None)

    for i, row in enumerate(rows[:pc]):
        tag, f = row.tag, row.fields
        if tag in ("addImm", "subImm"):
            sf, dst, src, n, shift = f
            if sf:
                transfer(dst, src, (1 if tag == "addImm" else -1) * (n << (12 * shift)))
            else:
                regs.pop(dst, None)
        elif tag == "stpPre":
            sf, imm, _, rn, _ = f
            require(sf and rn == 31 and imm >= 64, "unsupported pair writeback")
            transfer(31, 31, 8 * (imm - 128))
        elif tag == "ldp":
            regs.pop(f[2], None)
            regs.pop(f[4], None)
        elif tag == "orr" and f[:2] == (1, 0) and f[3:5] == (0, 31) and f[2] < 31:
            transfer(f[5], f[2], 0)
        elif tag == "orrImm" and f[:4] == (1, 1, 0, 0) and f[4] in regs:
            root, off = regs[f[4]]
            require(root is None, "unknown low bit")
            regs[f[5]] = root, off | 1
        elif tag == "adrp":
            # The relocation and live equation must still agree at the BL.
            globals_ = [b for b in active(caller) if b.reg is None]
            if len(globals_) == 1 and i+1 < pc and rows[i+1].tag == "addImm" and (
                    rows[i+1].fields[1:3] == (f[-1],f[-1])):
                regs[f[-1]] = globals_[0].name, -rows[i+1].fields[3]
            else:
                regs.pop(f[-1], None)
        elif tag in ("ldrbPost", "strbPost"):
            regs.pop(f[1], None)
            if tag == "ldrbPost":
                regs.pop(f[2], None)
        elif tag in ("ldrU","ldrbU","sbc","lsrv","eorShift","andShift","andsShift",
                     "addsImm","subShift","movn","subsShift","ubfm","bfm","rev","eorImm",
                     "bic","sbfm","mrs","orrImm","andImm","adc", "adcs", "addsShift", "addShift", "csinc", "csel", "madd",
                     "movk", "movz", "orr", "umulh", "subsImm"):
            if (row.word & 31) != 31:
                regs.pop(row.word & 31, None)
        elif tag == "bl":
            regs = {r: value for r, value in regs.items() if 19 <= r <= 29 or r == 31}
        # Unsigned offset stores update memory without writing the base or source.
        elif tag not in ("cbz", "condBranch", "jump", "stp", "strU", "strbU", "msr", "msrImm", "sb"):
            raise ValueError(f"{caller.symbol}[{i}]: unsupported pointer transfer {tag}")
    return regs


def _separate(caller,parent,left,right,rule,ref):
    l,i,u,fi,le,x = left
    r,j,v,fj,ri,y = right
    if rule == "exact" or (x == y and rule == "disjoint_or_same"):
        require(x == y, "missing exact alias witness")
        return "rfl" if rule == "exact" else "Or.inl rfl"
    eq_case = ""
    if l == r:
        if all(t.isdecimal() for t in (i,j,u,v)):
            require(int(i)+int(u) <= int(j) or int(j)+int(v) <= int(i), "overlapping child")
        sep = "(Or.inl (by decide))" if i.isdecimal() and j.isdecimal() and u.isdecimal() and int(i)+int(u) <= int(j) else "(by decide)"
        term = f"Apart.localSlots {le} {i} {j} (u := {u}) (v := {v}) {fi} {fj} {sep}"
    else:
        if None in (l,r):
            root = l if r is None else r
            sep = ref(f"apart{root}",parent[root]) + (".swap" if r is None else "")
        else:
            a,b = parent[l],parent[r]
            kind = relation(caller,a,b)
            require(kind != "aliases", "missing separation")
            rev = list(parent).index(l) > list(parent).index(r)
            alias = f"h.alias{r}_{l}" if rev else f"h.alias{l}_{r}"
            if kind != "apart":
                require(i == j and rule == "disjoint_or_same", "ambiguous child alias")
                eq = "same.symm" if rev else "same"
                if kind == "exact":
                    return f"Or.inl (by rw [{alias}])"
                eq_case = f"by rcases {alias} with same | sep; exact Or.inl (by rw [{eq}]); exact "
                alias = "sep"
            sep = alias + (".swap" if rev else "")
        term = f"{sep}.subwindows {le} {ri} {i} {j} (u := {u}) (v := {v}) {fi} {fj}"
    if rule == "disjoint_or_same":
        eq_case += "Or.inr ("
    return eq_case + f"by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using ({term})" + (")" if rule == "disjoint_or_same" else "")


def scalar_source(rows, pc, reg, bits, caller):
    """Follow moves up to a literal or forwarded parameter. Other values stay live."""
    for row in reversed(rows[:pc]):
        tag, f = row.tag, row.fields
        if tag == "bl" and reg in caller.clobbers:
            return None
        if tag in ("stp","stpPre","strU","strbU","strbPost","stpPost","bl","cbz","condBranch","jump"):
            continue
        if tag == "ldp" and reg in (f[2], f[4]):
            return None
        if (row.word & 31) != reg:
            continue
        if tag == "movz":
            return f"{(f[2] << (16*f[1])) % (1 << bits)}#{bits}"
        if tag == "orr" and not f[1] and f[3:5] == (0,31) and (bits == 32 or f[0]):
            reg = f[2]
        else:
            return None
    if any(s.reg == reg and s.bits == bits for s in caller.scalars):
        return f"a.x{reg}"
    return None


def emit_call(caller, callee, rows, pc, child_depth, *, caller_depth=None, batch=None, scope="", projection=False):
    """Bind the child Ready from live register equations and projected subwindows."""
    from .active_buffers import active_premise
    depth = caller.frame + child_depth if caller_depth is None else caller_depth
    require(depth >= caller.frame and depth % 16 == child_depth % 16 == 0, "invalid depth")
    regs = pointers(caller, rows, pc, depth)
    require(31 in regs and regs[31][0] is None, "unknown stack pointer")
    top = regs[31][1]
    slack = top - child_depth
    require(0 <= slack <= top <= depth and slack % 16 == 0, "child exceeds reservation")
    parent = {key(b): b for b in active(caller)}
    name, child = _camel_name(caller.symbol), _camel_name(callee.symbol)
    ns = f"{program().card}.Standalone.{name}{scope}"
    target = f"Standalone.{child}"
    imm, = rows[pc].fields
    site = f"{name}.listing"
    dest = f"{child}.listing"
    origin = f"base {site} + {name}.entry"
    hdr = lean_header().replace(f"public import {program().card}.WindowFacts",
        f"public import {program().card}.Standalone.{name}Entry\npublic import {program().card}.Standalone.{child}Entry")
    vals = [f"a.stack + {slack}#64" if slack else "a.stack", "pc + 4#64"]
    needs = [f"(sp : snap.sp = a.stack + {top}#64)"]
    params, actual, aux = [], [], []
    args = [("by rw [bp.sp,atU.2.2.1,sp,BitVec.add_assoc]; rfl" if slack else
             "bp.sp.trans (atU.2.2.1.trans sp)"), "Standalone.link bp start.1",
            f"by simpa using ((h.budget.carry w).slice {slack//16} {child_depth} (by decide))",
            f"h.frame.subspan {slack} (by decide) {'rfl' if slack else '(by simp)'} (by decide) (by decide)",
            "(h.memory.atSnapshot atU filled).jump bp run"]
    scalars = {}
    for s in callee.scalars:
        val = scalar_source(rows,pc,s.reg,s.bits,caller)
        if val is None:
            val = f"x{s.reg}"
            params.append(f"({val} : BitVec {s.bits})")
            actual.append(val)
        scalars[s.name] = val

    def sub(term):
        return re.sub(r"\w+", lambda m: f"({scalars[m[0]]}).toNat" if m[0] in scalars else m[0], str(term))

    def guard(bs):
        return sub(active_premise(bs, "True"))[:-4]

    def wrap(bs, proof):
        count = guard(bs).count("→")
        return ("fun " + " ".join(f"g{i}" for i in range(count)) + " => " if count else "") + proof

    def ref(field, b):
        if b is None:
            return f"h.{field}"
        pre = expr(active_premise((b,), "True"),caller)[:-4]
        if not pre:
            return f"h.{field}"
        return f"(h.{field} (by first | assumption | omega))"

    from .function_binding import indexed_offsets
    offsets = indexed_offsets(caller, callee, rows, pc, regs)
    windows = {}
    for buf in active(callee):
        r, n = key(buf), sub(buf.size)
        if buf.reg is None:
            require(r in parent and parent[r].rodata_offset == buf.rodata_offset, "global not forwarded")
            src, off = r, 0
        else:
            require(r in regs, f"no live origin for X{r}")
            src, off = regs[r]
        require(off >= 0, "negative pointer offset")
        b = parent.get(src)
        if b is None:
            require(src is None and top <= off, "argument below caller SP")
            root, al, size, view = "a.stack", 16, depth, "h.frame"
        else:
            require(not buf.writable or b.writable, "write through read-only parameter")
            root, al, size, view = addr(b), b.align, b.size, ref(f"span{src}",b)
        require(al % buf.align == off % buf.align == 0, "misaligned argument")
        delta = str(off)
        if r in offsets:
            j, delta = offsets[r]
            params.append(f"({j} : Nat)")
            actual.append(j)
        val = root
        if delta != str(off):
            val += f" + BitVec.ofNat 64 {delta}"
        elif off or src is None:
            val += f" + {off}#64"
        if buf.reg is not None:
            vals.append(val)
            needs.append(f"(arg{r} : {guard((buf,))}snap.g[{r}] = {val})")
            x = f"arg{r}" + "".join(f" g{i}" for i in range(guard((buf,)).count("→")))
            args.append(wrap((buf,), f"Standalone.arg bp {r} (by decide) (by rw [atU.2.1]; exact {x})"))
        fit = f"(by decide : {delta} + {n} ≤ {size})"
        if delta != str(off) or isinstance(size,str) or (isinstance(buf.size,str) and
                any(s in actual for s in scalars.values())):
            needs.append(f"(fit{r} : {delta} + {n} ≤ {expr(size,caller)})")
            fit = f"fit{r}"
        elif isinstance(buf.size,int):
            require(off + buf.size <= size, "argument outside source window")
        align = "(by decide)" if delta == str(off) else "(by simp <;> omega)"
        start = "rfl" if val != root else "(by simp)"
        span = f"{view}.subspan {delta} {fit} {start} (by decide) {align}"
        window = (src,delta,n,fit,view,val)
        windows[r] = window
        child_stack = (None,str(slack),str(child_depth),"(by decide)","h.frame",vals[0])
        args.extend([wrap((buf,),span), wrap((buf,),_separate(caller,parent,child_stack,window,"apart",ref))])
        if buf.writable:
            if b is None:
                write = f"slices (h.budget.carry w) {off} {fit}"
            else:
                write = f"forwardWrite {ref(f'writeSlice{src}',b)} w {delta} {fit}"
                if val == root:
                    write = f"by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using ({write} (m := {n}))"
            args.append(wrap((buf,),write))
    for s in callee.scalars:
        val = scalars[s.name]
        vals.append(val)
        needs.append(f"(low{s.reg} : snap.g[{s.reg}].extractLsb' 0 {s.bits} = {val})")
        args.append(f"scalarAt bp {s.reg} (by decide) (by rw [atU.2.1]; exact low{s.reg})")
        if s.domain != "True":
            needs.append(f"(domain{s.reg} : {sub(s.domain)})")
            args.append(f"domain{s.reg}")
    for a,b,rule in pairs(callee):
        proof = _separate(caller,parent,windows[key(a)],windows[key(b)],rule,ref)
        args.append(wrap((a,b),proof))
    if projection:
        require(not params, "need a static caller projection")
        return vals, needs, args
    parameters = "".join(" "+v for v in params)
    arguments = "".join(" "+v for v in actual)
    # Distances inside the image decide both facts, so they hold at every load address.
    placed = (f"(Shared.siteLow {dest} (4 * 0) (by decide +kernel)) "
              f"(Shared.siteTarget {name}.listing {dest} (4 * {pc}) (4 * 0) _ (by decide +kernel))")
    if batch:
        hdr = ""
        site_proof = f"""  exact placedBL {batch} {pc} (by decide) (textCode {pc} (by decide))
    ⟨_,{target}.textCode 0 (by decide)⟩ (by decide +kernel) {placed}"""
    else:
        site_proof = f"""  exact ⟨textCode {pc} (by decide),
    ⟨_,{target}.textCode 0 (by decide)⟩,continues_of_ok (by decide +kernel),
    by decide +kernel,by decide +kernel,by decide +kernel,{placed.replace('kernel)) (','kernel)),(')}⟩"""
    return hdr + f"""
namespace {ns}
open FunctionEntry
variable [Load]

abbrev pc_{pc} := {origin} + BitVec.ofNat 64 (4 * {pc})

theorem bl_{pc} : BlSite env pc_{pc} (base {dest} + {child}.entry + BitVec.ofNat 64 (4 * 0))
    ({name}.words {pc}) {imm}#26 := by
{site_proof}

theorem continuation_{pc} : env.code (pc_{pc} + 4#64) ({name}.words {pc+1}) := by
  have eq : pc_{pc} + 4#64 = {origin} + BitVec.ofNat 64 (4 * {pc+1}) := by
    unfold pc_{pc}
    rw [BitVec.add_assoc]
    rfl
  rw [eq]
  exact textCode {pc+1} (by decide)

def child_{pc} (a : Args) (pc : VA){parameters} : {target}.Args :=
  ⟨{','.join(vals)}⟩

theorem bind_{pc} {{E : Env}} {{P : VA → Prop}} {{a : Args}} {{s : State}} {{snap : StateSnap}}
    {{pc : VA}} (h : Ready E P a s) (filled : Filled P snap.V){parameters}
    """ + "\n    ".join(needs) + f"""
    (u v : State) (start : At E pc u) (atU : atSnap s snap u)
    (bp : BlPost u v {imm}#26) (run : Run E 1 u v) :
    {target}.Ready E P (child_{pc} a pc{arguments}) v := by
  have w := atU.1.trans run.walk
  unfold child_{pc}
  exact ⟨""" + ",\n    ".join(args) + f"""⟩

end {ns}
{'end' if not batch else ''}
"""


def result_view(spec):
    """Read the declared register and memory results from a single live snapshot."""
    if not spec.result:
        return ""
    name = _camel_name(spec.symbol)
    ns = f"{program().card}.Standalone.{name}"
    buffers = {b.name: b for b in active(spec)}
    fields, values, conditions, proofs = [], [], [], []
    memory = False
    for loc in spec.result:
        if loc in buffers:
            memory = True
            b = buffers[loc]
            require(b.writable and isinstance(b.size, int) and b.active == "True",
                    "expected an active fixed-size output")
            fields.append(f"out{b.reg} : Fin {b.size} → BitVec 8")
            values.append(f"fun j => (snap.V (a.p{b.reg} + BitVec.ofNat 64 j.val)).getD 0")
            conditions.append(f"ResultBytes t a.p{b.reg} out.out{b.reg}")
            proofs.append(f"readResult h.memory hs fill h.span{b.reg}")
        else:
            require(re.fullmatch(r"[wx]\d+", loc), "inactive result")
            bits = 32 if loc[0] == "w" else 64
            fields.append(f"{loc} : BitVec {bits}")
            suffix = ".extractLsb' 0 32" if bits == 32 else ""
            values.append(f"snap.g[{loc[1:]}]{suffix}")
            conditions.append(f"t.regs.gpr[{loc[1:]}]{suffix} = out.{loc}")
            proofs.append("by rw [hs.2.1]")
    args = "(a : Args) " if memory else ""
    actual = "a " if memory else ""
    ctx = ("{E : Env} {P : VA → Prop} {a : Args} (h : Ready E P a s) (fill : Filled P snap.V) "
           if memory else "")
    proof = proofs[0] if len(proofs) == 1 else "⟨" + ",".join(proofs) + "⟩"
    return f"""
namespace {ns}
structure Results where
  """ + "\n  ".join(fields) + f"""

def results {args}(snap : StateSnap) : Results :=
  ⟨{', '.join(values)}⟩

def Observed {args}(t : State) (out : Results) : Prop :=
  """ + " ∧\n  ".join(conditions) + f"""

theorem observe {{s t : State}} {{snap : StateSnap}}
    {ctx}(hs : atSnap s snap t) :
    Observed {actual}t (results {actual}snap) := by
  unfold Observed results
  exact {proof}

end {ns}
"""


def emit_calls(plan, plans, rows, *, reuse_site=False):
    """One module per caller, sharing the BL form checks across all siblings."""
    name = _camel_name(plan.spec.symbol)
    wanted = [i for i, r in enumerate(rows) if r.tag == "bl"]
    require(wanted == [i for i,_ in plan.calls], "missing or duplicate BL")
    imports = [f"{program().card}.PlacedBL", f"{program().card}.ResultWindow", f"{program().card}.Standalone.{name}Entry"]
    imports += [f"{program().card}.Standalone.{_camel_name(c)}Entry" for c in dict.fromkeys(c for _, c in plan.calls)]
    if reuse_site:
        require(len(wanted) == 1, "expected one existing call site")
        imports.append(f"{program().card}.Standalone.{name}Call{wanted[0]}")
    text = lean_header().replace(f"{program().card}.WindowFacts", "\npublic import ".join(imports))
    text += result_view(plan.spec)
    if reuse_site:
        return text + "end\n"
    if wanted:
        text += f"""
namespace {program().card}.Standalone.{name}
private theorem checkedCalls :
    {wanted}.all (fun i => blCheck ({name}.words i)) = true := by decide +kernel
end {program().card}.Standalone.{name}
"""
    for pc,c in plan.calls:
        text += emit_call(plan.spec, plans[c].spec, rows, pc, plans[c].depth,
                          caller_depth=plan.depth, batch="checkedCalls")
    return text + "end\n"


def emit_binding(caller, callee, rows, pc, child_depth, *, caller_depth=None, bundled=False, scope=""):
    """Prove the live pointer equations on the exact generated pre-BL snapshot."""
    from .emit_block import split_basic_blocks
    name = _camel_name(caller.symbol)
    child = _camel_name(callee.symbol)
    module = "Calls" if bundled else f"Call{pc}"
    depth = caller.frame + child_depth if caller_depth is None else caller_depth
    ns = f"{program().card}.Standalone.{name}{scope}"
    hdr = lean_header().replace(f"public import {program().card}.WindowFacts",
        f"public import {program().card}.Standalone.{name}{module}\n"
        f"public import {program().gen}.{name}Blocks\n"
        f"public import {program().kernel}.EC.BlockGlue")
    if scope:
        hdr = ""
    block, = (b for b in split_basic_blocks(rows) if b.end == pc)
    k, first = block.idx, block.start
    steps = range(first, pc)
    from .function_binding import block_loads, scalar_argument, split_stack
    reads = block_loads(rows, block)
    split = split_stack(rows, block, depth, caller.frame)
    stores = [i for i in steps if rows[i].tag in ("stp", "stpPre", "strU", "strbU", "strbPost")]
    loads = "".join(" " + n for n, _ in reads)
    if all(t == "BitVec 64" for _, t in reads):
        params = f" ({loads.strip()} : VA)" if loads else ""
    else:
        params = "".join(f" ({n} : {t})" for n,t in reads)
    root = "r" if first else "s"
    mem = "mem" if first else "h.memory"
    sp = f"a.stack + {depth - caller.frame}#64"
    if first:
        params = f"""
    (r : State) (front : Walks (seeReset s) (seeReset r)) (mem : Mapped P r)
    (sp : r.regs.SP_EL0 = {sp})""" + params
    data = f"base {root}.regs.gpr {root}.regs.SP_EL0 none (el0ReadByte? (seeReset {root})){loads}"
    snap = f"block{k}_out {data}"
    imm, = rows[pc].fields
    from .function_binding import forwarded_scalar, indexed_offsets, pointer_proofs
    regs = pointers(caller, rows, pc, depth)
    offsets = indexed_offsets(caller, callee, rows, pc, regs)
    parent = {key(b): b for b in active(caller)}
    arguments = []
    from .scalar_domain import live_word, masked_index, predicate
    scalar_params = domain_text = domain_lemmas = ""
    forwarded, dynamic = {}, {}
    for scalar in callee.scalars:
        argument = scalar_argument(caller, scalar, rows, pc, snap)
        if argument is not None:
            dynamic[scalar.name] = scalar
            if scalar.domain != "True":
                if scalar.bits == 64:
                    live, proof = masked_index(rows, block, scalar)
                else:
                    live, proof = live_word(rows, block, scalar, data)
                    # Keep the concrete register computation out of the Ready
                    # application. Match the extractLsb' syntax of child exactly.
                    require(not loads, "unexpected load in word-domain block")
                    r = scalar.reg
                    domain_lemmas += f"""
private theorem wordDomain_{pc}_{r} (base : VA) ({root} : State){live} :
    {predicate(scalar)} (({snap}).g[{r}].extractLsb' 0 32).toNat := by
  let snap := {snap}
{proof}  unfold WordResult.low at domain{r}
  exact domain{r}
"""
                    saved = f" savedDomain{r}" if live else ""
                    proof = f"  have domain{r} := wordDomain_{pc}_{r} base {root}{saved}\n"
                scalar_params += live
                domain_text += proof
            arguments.append(argument)
            continue
        value = scalar_source(rows, pc, scalar.reg, scalar.bits, caller)
        if value.startswith("a.x") and scalar.domain == "True":
            live, forwarded[scalar.reg] = forwarded_scalar(rows, block, scalar, value)
            scalar_params += live
    for buf in active(callee):
        if buf.reg in offsets:
            j, delta = offsets[buf.reg]
            require(isinstance(buf.size, int), "expected fixed-size indexed slice")
            size = expr(parent[regs[buf.reg][0]].size, caller)
            params += f"\n    ({j} : Nat) (fit{buf.reg} : {delta} + {buf.size} ≤ {size})"
            arguments.append(j)
    fits = {}
    for buf in active(callee):
        if dynamic and isinstance(buf.size, str):
            require(buf.size in dynamic and buf.reg in regs, "expected a live scalar size")
            scalar = dynamic[buf.size]
            pred = predicate(scalar)
            src, off = regs[buf.reg]
            size = depth if src is None else parent[src].size
            require(isinstance(size, int), "expected fixed source window for scalar domain")
            fits[buf.reg] = f"fit{buf.reg}"
            domain_lemmas += f"""
private theorem domainFit_{pc}_{buf.reg} (n : Nat) : {pred} n → {off} + n ≤ {size} := by
  intro hn
  unfold {pred} at hn
  omega
"""
            domain_text += f"  have fit{buf.reg} := domainFit_{pc}_{buf.reg} _ domain{scalar.reg}\n"
    extra, pointer_text, proofs = pointer_proofs(caller, callee, rows, pc, depth, block, regs, fits=fits)
    opens = ""
    words = "WordResult." in pointer_text or any("WordResult." in v for v in forwarded.values())
    if domain_text or words:
        opens = "\nopen CertiFFI.Card.Rules.Release.Export IsaWitness.Forms.Impl.Forms"
        if hdr and (words or any(s.bits == 32 and s.domain != "True" for s in dynamic.values())):
            hdr = hdr.replace("module\n", "module\npublic import CertiFFI.Card.Walk.WordResult\n")
    params += extra + scalar_params
    actual = "".join(" " + v for v in arguments)
    text = hdr + f"""
namespace {ns}
open {name}Blocks EC IsaWitness.Std.Translate{opens}{domain_lemmas}

theorem blockBind_{pc} {{E : Env}} {{P : VA → Prop}} {{a : Args}} {{s : State}} {{pc : VA}}
    (h : Ready E P a s) (base : VA){params}
    (u v : State) (start : At E pc u)
    (atU : atSnap {root} ({snap}) u)
    (bp : BlPost u v {imm}#26) (run : Run E 1 u v) :
    Standalone.{child}.Ready E P (child_{pc} a pc{actual}) v := by
  let snap := {snap}
  have fill : Filled P snap.V := by
"""
    if stores:
        text += f"    simp only [snap,block{k}_out," + ",".join(f"b{k}_V_{i+1}" for i in stores) + "]\n"
        text += f"    iterate {len(stores)} apply Filled.patchAt\n"
    text += f"    exact {mem}.present\n"
    if split:
        i, saved = split
        text += f"""  have savedSP : b{k}_sp_1 {data} = a.stack + {saved}#64 := by
    simp only [b{k}_sp_1,h.sp,BitVec.add_assoc]
    rfl
"""
    text += f"  have stack : snap.sp = {sp} := by\n"
    if first:
        text += "    exact sp\n"
    elif split:
        text += f"""    simp only [snap,block{k}_out,b{k}_sp_{i+1},subImm_sp_val,savedSP]
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
"""
    else:
        tag = rows[0].tag
        require(tag in ("stpPre","subImm"), "unsupported stack adjustment")
        text += f"    simp only [snap,block{k}_out,b{k}_sp_1"
        if tag == "subImm":
            text += ",subImm_sp_val,h.sp]\n"
            text += f"    change a.stack + {depth}#64 - {caller.frame}#64 = _\n    bv_omega\n"
        else:
            text += ",h.sp,BitVec.add_assoc]\n    rfl\n"
    text += pointer_text + domain_text
    for scalar in callee.scalars:
        r = scalar.reg
        val = scalar_source(rows, pc, r, scalar.bits, caller)
        if val is None:
            proofs.append("rfl")
            if scalar.domain != "True":
                proofs.append(f"domain{r}")
            continue
        if r in forwarded:
            text += forwarded[r]
            proofs.append(f"low{r}")
            continue
        require(val and "#" in val, "expected literal scalar")
        proofs.append(f"low{r}")
        if scalar.domain != "True":
            proofs.append(f"(by unfold {predicate(scalar)}; decide +kernel)")
        text += f"  have low{r} : snap.g[{r}].extractLsb' 0 {scalar.bits} = {val} := by\n"
        text += f"    simp only [snap,block{k}_out]\n"
        for i in reversed(steps):
            row = rows[i]
            if i in stores:
                continue
            text += f"    unfold b{k}_g_{i+1}\n"
            if (row.word & 31) == r:
                require(row.tag == "movz", "expected MOVZ")
                fields = ", ".join(map(str, row.fields))
                text += "    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide)]\n"
                text += f"    change (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨{fields}⟩ "
                text += f"(Vector.replicate 31 0#64)).extractLsb' 0 {scalar.bits} = _\n    decide +kernel\n"
                break
            text += "    rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]\n"
        else:
            raise ValueError("no scalar definition in this block")
    source = "⟨front.trans atU.1,atU.2⟩" if first else "atU"
    bound = "snap"
    if domain_lemmas:
        # Abstract the entire reached snapshot before applying bind. Reducing
        # a concrete CSEL/flags term during scalar unification can exceed 4M.
        local = ["fill", "stack", *(f"x{b.reg}" for b in active(callee) if b.reg is not None)]
        facts = [*local, "atU", *fits.values(),
                 *(f"domain{s.reg}" for s in dynamic.values() if s.domain != "True"),
                 *(f"low{s.reg}" for s in callee.scalars if s.name not in dynamic)]
        text += f"  dsimp only [snap] at {' '.join(local)}\n"
        text += f"  generalize {snap} = reached at {' '.join(facts)} ⊢\n"
        bound = "reached"
        actual = actual.replace(f"({snap}).g[", "reached.g[")
    text += f"  exact bind_{pc} (snap := {bound}) h fill{actual} stack {' '.join(proofs)} u v start {source} bp run\n"
    return text + f"\nend {ns}\n" + ("" if scope else "end\n")


def emit_incoming(parent, child, rows):
    """One caller/callee pair, no sibling proofs or caller run."""
    name, target = _camel_name(parent.spec.symbol), _camel_name(child.spec.symbol)
    sites = [i for i, c in parent.calls if c == child.spec.symbol]
    require(sites and len(set(sites)) == len(sites) and all(rows[i].tag == "bl" for i in sites),
            "expected distinct incoming BL sites")
    imports = [f"{program().card}.PlacedBL", f"{program().card}.Standalone.{name}Entry", f"{program().card}.Standalone.{target}Entry",
               f"{program().gen}.{name}Blocks", f"{program().kernel}.EC.BlockGlue"]
    if any(s.bits == 32 for s in child.spec.scalars) or any(r.tag == "orrImm" for r in rows):
        imports.append("CertiFFI.Card.Walk.WordResult")
    text = lean_header().replace(f"{program().card}.WindowFacts", "\npublic import ".join(imports))
    scope = f".Incoming.{target}"
    ns = f"{program().card}.Standalone.{name}{scope}"
    text += f"""
namespace {ns}
private theorem checkedCalls :
    {sites}.all (fun i => blCheck ({name}.words i)) = true := by decide +kernel
end {ns}
"""
    for pc in sites:
        args = parent.spec, child.spec, rows, pc, child.depth
        text += emit_call(*args, caller_depth=parent.depth, batch="checkedCalls", scope=scope)
        text += emit_binding(*args, caller_depth=parent.depth, scope=scope)
    return text + "end\n"
