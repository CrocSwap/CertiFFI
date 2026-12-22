# SPDX-License-Identifier: Apache-2.0
"""Generate placed entries and BL argument joins from the shared ABI.

Static sizes only. A rejected description requires extending the joint.
A suggested binding never substitutes for an equality at the live BL.
"""
import re
from itertools import combinations
from .ct0 import _camel_name
from .encodings import require

ROOT = "CertiFFI.Programs.Signer.Function"
CARD = ROOT + ".Card.CTKernel"
HEADER = f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import {CARD}.WindowFacts

@[expose] public noncomputable section
open CertiFFI.Card.Walk CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Walk.Region
open CertiFFI.Card.Interrupt CertiFFI.Card.Walk.OpStep
open {ROOT}.CTKernel {ROOT}.CTKernel.Gen
open {CARD} {CARD}.Shared {CARD}.Standalone
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
"""


def active(spec):
    for b in spec.buffers:
        if b.size == 0 or b.active == "False":
            continue
        require(isinstance(b.size, int) and b.active == "True" and b.reg is not None,
                f"{spec.symbol}: dynamic or global buffer {b.name}")
        require(b.reg < 30 and 16 % b.align == 0, f"{b.name}: unsupported standalone placement")
        yield b


def layout(spec, depth):
    """Allocate one slot per exact-alias group above SP, below public spills."""
    require(spec.frame <= depth <= 4096 and depth % 16 == 0, "bad stack reservation")
    bufs = list(active(spec))
    groups = {b.name: b.name for b in bufs}
    for x, y in spec.exact:
        if x in groups and y in groups:
            a, b = groups[x], groups[y]
            groups = {k: a if v == b else v for k, v in groups.items()}
    for a, b in combinations(groups, 2):
        if groups[a] == groups[b]:
            require((a,b) in spec.exact + spec.aliases or (b,a) in spec.exact + spec.aliases,
                    "exact alias violates separation")
    slots, top = {}, 4096
    for key in dict.fromkeys(groups.values()):
        size = max(b.size for b in bufs if groups[b.name] == key)
        top = (top - size) // 16 * 16
        slots[key] = top
    require(depth <= top, f"{spec.symbol}: frame and buffers exceed private stack")
    return top, {b.reg: slots[groups[b.name]] for b in bufs}


def pairs(spec):
    for a, b in combinations(active(spec), 2):
        pair = ((a.name, b.name), (b.name, a.name))
        if not any(p in spec.aliases for p in pair):
            yield a, b, any(p in spec.exact for p in pair)


def emit_entry(spec, depth):
    """Standalone entry with a free LR and arbitrary low scalar words."""
    name = _camel_name(spec.symbol)
    sp, slots = layout(spec, depth)
    bot = sp - depth
    regs = {r: f"slot {off}" for r, off in slots.items()}
    params = " (lr : VA)"
    args = " lr"
    for s in spec.scalars:
        require(s.domain == "True" and s.reg < 30, "need scalar domain witness")
        params += f" (x{s.reg} : BitVec {s.bits})"
        args += f" x{s.reg}"
        regs[s.reg] = f"x{s.reg}.zeroExtend 64"
    bank = "".join(f"if j.val = {r} then {value} else\n    " for r, value in regs.items())
    ns = f"{CARD}.Standalone.{name}"
    site = f"(site{args})"
    start = f"({site}.start i)"
    fields = ["stack : VA", "lr : VA"]
    values = [f"slot {bot}", "lr"]
    pre, whole = [], []
    simp = "by simp [FunctionEntry.start,site,redirectAt]"

    def add(prop, term):
        pre.append((prop, term))

    add(f"sp : s.regs.SP_EL0 = a.stack + {depth}#64",
        f"by change slot {sp} = slot {bot} + {depth}#64; decide +kernel")
    add("lr : s.regs.gpr[30] = a.lr", f"{site}.link i")
    add(f"budget : ByteBudget E s a.stack {depth}", f"{site}.grant i {bot//16} {depth} (by decide)")
    add(f"frame : SpanAt P a.stack {depth} 16",
        f"{site}.span i {bot} {depth} 16 (by decide) (by decide) (by decide)")
    add("memory : Mapped P s", f"mapped {site} i")
    for b in active(spec):
        r, n, al = b.reg, b.size, b.align
        off = slots[r]
        fields.append(f"p{r} : VA")
        values.append(f"slot {off}")
        add(f"reg{r} : s.regs.gpr[{r}] = a.p{r}", simp + "; rfl")
        add(f"span{r} : SpanAt P a.p{r} {n} {al}",
            f"{site}.span i {off} {n} {al} (by decide) (by decide) (by decide)")
        add(f"apart{r} : Apart a.stack {depth} a.p{r} {n}",
            f"by change Apart (slot {bot}) {depth} (slot {off}) {n}; unfold Apart; decide +kernel")
        if b.writable:
            add(f"writeSlice{r} : ∀ off m, off + m ≤ {n} → "
                f"WriteNormalOK E s (a.p{r} + BitVec.ofNat 64 off) m",
                f"slices ({site}.stack i) {off} (by decide)")
            whole.append(f"""
theorem Ready.write{r} {{E : Env}} {{P : VA → Prop}} {{a : Args}} {{s : State}}
    (h : Ready E P a s) : WriteNormalOK E s a.p{r} {n} := by
  simpa using h.writeSlice{r} 0 {n} (by decide)
""")
    for s in spec.scalars:
        fields.append(f"x{s.reg} : BitVec {s.bits}")
        values.append(f"x{s.reg}")
        add(f"scalar{s.reg} : s.regs.gpr[{s.reg}].extractLsb' 0 {s.bits} = a.x{s.reg}",
            simp.replace("site,", "site,fixture,") + " <;> apply BitVec.eq_of_toNat_eq <;> simp <;> omega")
    for a, b, exact in pairs(spec):
        l, r = a.reg, b.reg
        add(f"alias{l}_{r} : " + (f"a.p{l} = a.p{r}" if exact else
            f"Apart a.p{l} {a.size} a.p{r} {b.size}"), "rfl" if exact else
            f"by change Apart (slot {slots[l]}) {a.size} (slot {slots[r]}) {b.size}; unfold Apart; decide +kernel")
    text = HEADER + f"""
namespace {ns}
open FunctionEntry
structure Args where
  """ + "\n  ".join(fields) + f"""

structure Ready (E : Env) (P : VA → Prop) (a : Args) (s : State) : Prop where
  """ + "\n  ".join(p for p, _ in pre) + f"""

{''.join(whole)}
def site{params} : FunctionEntry lr :=
  ⟨base {name}.listing + {name}.entry + BitVec.ofNat 64 (4 * 0),slot {sp},
   Vector.ofFn (fun j => {bank}if j.val = 30 then lr else 0),
   ⟨_,code {name}.listing (by repeat first | exact .head _ | apply List.Mem.tail) 0 (by decide)⟩,by simp⟩

def fixture{params} : Args := ⟨{','.join(values)}⟩

theorem ready{params} (i : Fin 2) :
    Ready env scope (fixture{args}) {start} := by
  refine ⟨""" + ",\n    ".join(t for _, t in pre) + "⟩\n"
    if spec.symbol.startswith("ct_fe_") and spec.pre:
        text += field_entry(spec, depth, sp, slots, params, args, site, start)
    return text + f"\nend {ns}\nend\n"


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
    meth = _camel_name(spec.symbol.removeprefix("ct_fe_"))
    meth = meth[0].lower() + meth[1:]
    text += f"""
theorem joint{params} (i : Fin 2) :
    At env {site}.pc {start} ∧
    Ready env scope (fixture{args}) {start} ∧
    FE.CallAccess env {start} {pos} {depth} ∧
    ∃ {' '.join(vals)}, ({pred}) {start} := by
  have h := ready{args} i
  refine ⟨{site}.initial i,h,access{args} i,?_⟩
"""
    for b, v in zip(inputs, vals):
        text += f"  obtain ⟨{v},m{v}⟩ := {site}.fieldValue i {slots[b.reg]} (by decide)\n"
    proof = [f"FE.Workspace.{meth}"]
    if spec.frame:
        proof.append(f"(show {start}.regs.SP_EL0 = slot {sp} from rfl)")
    proof.append(f"(access{args} i).toWorkspace")
    proof += [f"h.reg{b.reg}" for b in bufs]
    proof += [f"(by simpa [fixture] using h.scalar{s.reg})" for s in spec.scalars]
    proof += ["m"+v for v in vals]
    return text + "  exact ⟨" + ",".join(vals) + ",\n    " + " ".join(proof) + "⟩\n"


def pointers(caller, rows, pc, depth):
    """Compute candidate live bindings. The emitted theorem checks them on the snapshot."""
    require(0 <= pc < len(rows) - 1 and rows[pc].tag == "bl", "expected BL and continuation")
    regs = {b.reg: (b.reg, 0) for b in active(caller)}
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
        elif tag in ("adc", "adcs", "addsShift", "addShift", "csinc", "csel", "madd",
                     "movk", "movz", "orr", "umulh", "subsImm"):
            if (row.word & 31) != 31:
                regs.pop(row.word & 31, None)
        elif tag == "bl":
            regs = {r: value for r, value in regs.items() if 19 <= r <= 29 or r == 31}
        elif tag not in ("cbz", "condBranch", "stp"):
            raise ValueError(f"{caller.symbol}[{i}]: unsupported pointer transfer {tag}")
    return regs


def emit_call(caller, callee, rows, pc, child_depth, *, caller_depth=None):
    """Bind the child Ready from the generated caller snapshot at one decoded BL."""
    depth = caller.frame + child_depth if caller_depth is None else caller_depth
    require(depth == caller.frame + child_depth and child_depth % 16 == 0,
            "need a shifted child slice")
    regs = pointers(caller, rows, pc, depth)
    require(regs.get(31) == (None, child_depth), "SP does not match declared depth")
    require(not callee.scalars, "need child scalar transfer")
    parent = {b.reg: b for b in active(caller)}
    name, child = _camel_name(caller.symbol), _camel_name(callee.symbol)
    ns = f"{CARD}.Standalone.{name}"
    target = f"Standalone.{child}"
    imm, = rows[pc].fields
    site = f"{name}.listing"
    dest = f"{child}.listing"
    origin = f"base {site} + {name}.entry"
    membership = "(by repeat first | exact .head _ | apply List.Mem.tail)"
    hdr = HEADER.replace(f"public import {CARD}.WindowFacts",
        f"public import {CARD}.Standalone.{name}Entry\npublic import {CARD}.Standalone.{child}Entry")
    vals = ["a.stack", "pc + 4#64"]
    sp = f"a.stack + {child_depth}#64"
    needs = [f"(sp : snap.sp = {sp})"]
    args = ["bp.sp.trans (atU.2.2.1.trans sp)", "Standalone.link bp start.1",
            f"by simpa using ((h.budget.carry w).slice 0 {child_depth} (by decide))",
            "h.frame.subspan 0 (by decide) (by simp) (by decide) (by decide)",
            "(h.memory.atSnapshot atU filled).jump bp run"]
    bound = {}
    for buf in active(callee):
        r = buf.reg
        require(r in regs, f"no live origin for X{r}")
        src, off = regs[r]
        require(off >= 0, "negative pointer offset")
        if src is None:
            require(child_depth <= off and off + buf.size <= depth and off % buf.align == 0,
                    "argument outside caller frame or misaligned")
            val = f"a.stack + {off}#64"
            span = f"h.frame.subspan {off} (by decide) rfl (by decide) (by decide)"
            sep = f"Apart.slot h.frame {off} (by decide) (by decide)"
            write = f"slices (h.budget.carry w) {off} (by decide)"
        else:
            b = parent[src]
            require(off == 0 and b.size == buf.size and b.align % buf.align == 0,
                    "incompatible forwarded buffer")
            require(not buf.writable or b.writable, "write through read-only parameter")
            val = f"a.p{src}"
            span = f"h.span{src}.subspan 0 (by decide) (by simp) (by decide) (by decide)"
            sep = f"h.apart{src}.prefix (by decide)"
            write = f"fun j k fit => carryWrite (h.writeSlice{src} j k fit) w"
        vals.append(val)
        bound[r] = val
        needs.append(f"(x{r} : snap.g[{r}] = {val})")
        args.extend([f"Standalone.arg bp {r} (by decide) (by rw [atU.2.1]; exact x{r})", span, sep])
        if buf.writable:
            args.append(write)
    for a, b, exact in pairs(callee):
        require(exact and bound[a.reg] == bound[b.reg], "no child alias witness")
        args.append("rfl")
    return hdr + f"""
namespace {ns}
open FunctionEntry

def pc_{pc} := {origin} + BitVec.ofNat 64 (4 * {pc})

theorem bl_{pc} : BlSite env pc_{pc} (base {dest} + {child}.entry + BitVec.ofNat 64 (4 * 0))
    ({name}.words {pc}) {imm}#26 := by
  exact ⟨code {site} {membership} {pc} (by decide),
    ⟨_,code {dest} {membership} 0 (by decide)⟩,continues_of_ok (by decide +kernel),
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem continuation_{pc} : env.code (pc_{pc} + 4#64) ({name}.words {pc+1}) := by
  have eq : pc_{pc} + 4#64 = {origin} + BitVec.ofNat 64 (4 * {pc+1}) := by
    unfold pc_{pc}
    rw [BitVec.add_assoc]
    rfl
  rw [eq]
  exact code {site} {membership} {pc+1} (by decide)

def child_{pc} (a : Args) (pc : VA) : {target}.Args :=
  ⟨{','.join(vals)}⟩

theorem bind_{pc} {{E : Env}} {{P : VA → Prop}} {{a : Args}} {{s : State}} {{snap : StateSnap}}
    {{pc : VA}} (h : Ready E P a s) (filled : Filled P snap.V)
    """ + "\n    ".join(needs) + f"""
    (u v : State) (start : At E pc u) (atU : atSnap s snap u)
    (bp : BlPost u v {imm}#26) (run : Run E 1 u v) :
    {target}.Ready E P (child_{pc} a pc) v := by
  have w := atU.1.trans run.walk
  unfold child_{pc}
  exact ⟨""" + ",\n    ".join(args) + f"""⟩

end {ns}
end
"""


def emit_binding(caller, callee, rows, pc, child_depth):
    """Prove the live pointer equations on the exact generated pre-BL snapshot."""
    from .emit_block import split_basic_blocks
    name = _camel_name(caller.symbol)
    child = _camel_name(callee.symbol)
    ns = f"{CARD}.Standalone.{name}"
    hdr = HEADER.replace(f"public import {CARD}.WindowFacts",
        f"public import {CARD}.Standalone.{name}Call{pc}\n"
        f"public import {ROOT}.CTKernel.Gen.{name}Blocks\n"
        f"public import {ROOT}.CTKernel.EC.BlockGlue")
    block, = (b for b in split_basic_blocks(rows) if b.end == pc)
    k, first = block.idx, block.start
    steps = range(first, pc)
    pairs = [i for i in steps if rows[i].tag == "ldp"]
    stores = [i for i in steps if rows[i].tag in ("stp", "stpPre")]
    loads = "".join(f" lo_{i} hi_{i}" for i in pairs)
    params = f" ({loads.strip()} : VA)" if loads else ""
    root = "r" if first else "s"
    mem = "mem" if first else "h.memory"
    sp = f"a.stack + {child_depth}#64"
    if first:
        params = f"""
    (r : State) (front : Walks (seeReset s) (seeReset r)) (mem : Mapped P r)
    (sp : r.regs.SP_EL0 = {sp})""" + params
    data = f"base {root}.regs.gpr {root}.regs.SP_EL0 none (el0ReadByte? (seeReset {root})){loads}"
    snap = f"block{k}_out {data}"
    imm, = rows[pc].fields
    text = hdr + f"""
namespace {ns}
open {name}Blocks EC IsaWitness.Std.Translate

theorem blockBind_{pc} {{E : Env}} {{P : VA → Prop}} {{a : Args}} {{s : State}} {{pc : VA}}
    (h : Ready E P a s) (base : VA){params}
    (u v : State) (start : At E pc u)
    (atU : atSnap {root} ({snap}) u)
    (bp : BlPost u v {imm}#26) (run : Run E 1 u v) :
    Standalone.{child}.Ready E P (child_{pc} a pc) v := by
  let snap := {snap}
  have fill : Filled P snap.V := by
"""
    if stores:
        text += f"    simp only [snap,block{k}_out," + ",".join(f"b{k}_V_{i+1}" for i in stores) + "]\n"
        text += f"    iterate {len(stores)} apply Filled.patchAt\n"
    text += f"    exact {mem}.present\n"
    text += f"  have stack : snap.sp = {sp} := by\n"
    if first:
        text += "    exact sp\n"
    else:
        tag = rows[0].tag
        require(tag in ("stpPre","subImm"), "unsupported stack adjustment")
        text += f"    simp only [snap,block{k}_out,b{k}_sp_1"
        if tag == "subImm":
            text += ",subImm_sp_val,h.sp]\n"
            text += f"    change a.stack + {caller.frame+child_depth}#64 - {caller.frame}#64 = _\n    bv_omega\n"
        else:
            text += ",h.sp,BitVec.add_assoc]\n    rfl\n"
    regs = pointers(caller, rows, pc, child_depth + caller.frame)
    proofs = []
    for b in active(callee):
        r = b.reg
        src, off = regs[r]
        val = f"a.stack + {off}#64" if src is None else f"a.p{src}"
        proofs.append(f"x{r}")
        text += f"  have x{r} : snap.g[{r}] = {val} := by\n"
        text += f"    simp only [snap,block{k}_out]\n"
        done = False
        for i in reversed(steps):
            row = rows[i]
            if i in stores or (row.tag in ("subImm", "addImm") and row.fields[1] == 31):
                continue
            text += f"    unfold b{k}_g_{i+1}\n"
            dsts = [row.fields[2], row.fields[4]] if row.tag == "ldp" else [row.word & 31]
            for dst in dsts:
                if dst != r:
                    text += "    rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]\n"
                    continue
                text += "    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide)]\n"
                if row.tag == "orr":
                    text += f"    rw [mov_orr_val _ _ _ (by decide)]\n    exact h.reg{src}\n"
                else:
                    require(row.tag == "addImm" and row.fields[2:4] == (31, 0), "need address transfer")
                    text += "    rw [addImm_sp_val]\n    change _ + 0#64 = _\n    rw [BitVec.add_zero]\n    exact stack\n"
                done = True
                break
            if done:
                break
        if not done:
            require(not first and src == r, "need loop argument invariant")
            text += f"    exact h.reg{r}\n"
    source = "⟨front.trans atU.1,atU.2⟩" if first else "atU"
    text += f"  exact bind_{pc} (snap := snap) h fill stack {' '.join(proofs)} u v start {source} bp run\n"
    return text + f"\nend {ns}\nend\n"
