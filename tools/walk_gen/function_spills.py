# SPDX-License-Identifier: Apache-2.0
"""Generate saved-register invariants and specialize the actual block snapshots."""
from .program import program
import re
from .function_entry import lean_header, _camel_name, require
from .record_segments import _terms
from .encodings import signed
from .ct0_widths import width


def access(row):
    tag, f = row.tag, row.fields
    require(f[0] == 1, "need 64-bit access")
    if tag in ("strU", "ldrU"):
        return f[2], 8*f[1], (f[3],)
    require(tag in ("stp", "stpPre", "ldp", "ldpPost"), "unsupported spill access")
    off = 8*signed(f[1], 7) if tag in ("stp", "ldp") else 0
    return f[3], off, (f[4], f[2])


def _layout(plan, rows):
    """Return the initial allocation, extra space below it and split SP sites."""
    first, last = plan.blocks[0], plan.blocks[-1]
    n = plan.spec.frame
    require(first.idx == first.start == 0 and plan.returns == (last.end,),
            "need one final return")
    if not n:
        require(not last.idx and not plan.calls, "expected straight-line leaf")
        return 0, 0, None
    a, b = rows[0], rows[last.end-1]
    def delta(row, tag, pair, sign):
        f = row.fields
        if row.tag == tag and f[:3] == (1,31,31) and f[4] == 0:
            return f[3]
        if row.tag == pair and f[0] and f[3] == 31:
            return sign * signed(f[1],7)*8
        return 0
    initial = delta(a,"subImm","stpPre",-1)
    require(0 < initial <= n and initial == delta(b,"addImm","ldpPost",1),
            "frame mismatch")
    extra = n - initial
    if extra:
        require(a.tag == "stpPre" and b.tag == "ldpPost", "unsupported split frame")
    if not extra:
        return initial, 0, None
    down = [i for i in range(1,first.end) if delta(rows[i],"subImm",None,-1) == extra]
    up = [i for i in range(last.start,last.end-1) if delta(rows[i],"addImm",None,1) == extra]
    require(last.idx and len(down) == len(up) == 1, "split frame mismatch")
    return initial, extra, (down[0],up[0])


def schedule(plan, rows, fields):
    require(plan.blocks, "need a block before return")
    first, last = plan.blocks[0], plan.blocks[-1]
    # Offsets are always relative to the deepest SP, including split frames.
    initial, extra, split = _layout(plan, rows)
    if not initial:
        return {}, {}, {}, {}
    stores, saves, loads, writes = {}, {}, {}, {}
    for i in range(first.end):
        if f"hWr_{i}" not in fields[0][0]:
            continue
        # In a one-block leaf the same block also contains output stores.
        if rows[i].tag in ("stp", "strU", "strbU") and rows[i].fields[-2] != 31:
            if last.idx:
                stores[i] = None, width(rows[i]) * (2 if rows[i].tag == "stp" else 1)
            continue
        reg, off, regs = access(rows[i])
        size = 8*len(regs)
        require(reg == 31 and 0 <= off <= initial-size, "store outside frame")
        require(not split or i < split[0], "store after split allocation")
        off += extra
        stores[i] = off, size
        for j in saves:
            x, w = stores[j]
            require(x+w <= off or off+size <= x, "live spill overwritten")
        if all(19 <= r <= 30 for r in regs) and not any(r in rs for rs in saves.values() for r in regs):
            saves[i] = regs
    for i in range(last.start,last.end):
        ok = fields[last.idx][0]
        if f"hWr_{i}" in ok and (last.idx or i not in stores):
            row = rows[i]
            require(row.tag in ("strbU","strU","stp"), "unsupported output store")
            writes[i] = width(row) * (2 if row.tag == "stp" else 1)
        if f"hRead_{i}" in ok and rows[i].tag in ("ldp","ldpPost","ldrU") and rows[i].fields[0]:
            reg, off, regs = access(rows[i])
            if reg == 31 and any(19 <= r <= 30 for r in regs):
                require(not split or i > split[1], "reload before split release")
                off += extra
                match = [j for j in saves if saves[j] == regs and stores[j][0] == off]
                require(len(match) == 1, "reload does not match save")
                loads[i] = match[0]
    require(last.idx or (saves and max(stores) < min(loads,default=0)
                         and max(stores) < min(writes,default=last.end)), "interleaved leaf stores")
    require(saves and sorted(loads.values()) == sorted(saves) and
            (not plan.calls or any(30 in rs for rs in saves.values())),
            "missing reload or LR")
    return stores, saves, loads, writes


def emit_spills(plan, rows, fields):
    stores, saves, loads, writes = schedule(plan,rows,fields)
    initial, extra, split = _layout(plan,rows)
    last = plan.blocks[-1]
    k = last.idx
    name = _camel_name(plan.spec.symbol)
    n = plan.spec.frame
    ns = f"{program().card}.Standalone.{name}.Spills"
    text = lean_header().replace(f"public import {program().card}.WindowFacts",
        f"public import {program().card}.RegisterSpill\npublic import CertiFFI.Card.Entry.AccessSpan\npublic import {program().gen}.{name}Blocks")
    text += f"""
namespace {ns}
open {name}Blocks EC IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export KitMem IsaWitness.Release.Export.KitMem SvebM1b IsaWitness.Release.Export.SvebM1b
open IsaWitness.Forms.Impl.Forms
"""
    args = "(base : VA) (g : Vector VA 31) (sp : VA) (fl : Option (BitVec 4)) (V : CertiFFI.Card.Walk.Bytes)"
    def bind(params):
        return "".join(f" ({v} : {t})" for v,t in params)
    ok, params = fields[0]
    vals = [v for v,_ in params]
    xs = " ".join(["base g sp fl V", *vals])
    if not n:
        return text + f"""
theorem restore {args}{bind(params)} :
    (block0_out {xs}).sp = sp := by rfl
end {ns}
end
"""
    text += f"""
structure Saved (V : CertiFFI.Card.Walk.Bytes) (p : VA) (entry : Vector VA 31) : Prop where
"""
    data = {}
    for j, regs in saves.items():
        off, size = stores[j]
        words = [f"entry[{r}]" for r in regs]
        data[j] = words[0] if size == 8 else "(pair16 " + " ".join(words) + ")"
        text += f"  slot{j} : Spill V (p + {off}#64) {size} {data[j]}\n"
    # With no block boundary use the byte view immediately after the saves.
    saved_view = f"(block0_out {xs}).V" if k else f"(b0_V_{max(stores)+1} {xs})"
    # Writes through non-SP bases need explicit separation from earlier saves.
    outside = ""
    for i, (off, size) in stores.items():
        if off is None:
            addr = list(_terms(ok[f"hWr_{i}"]))[3]
            outside += f"\n    (write{i} : SpanAt P {addr} {size} {width(rows[i])})"
            for j in saves:
                if j < i:
                    x, w = stores[j]
                    outside += f"\n    (apart{i}_{j} : Apart {addr} {size} (p + {x}#64) {w})"
    text += f"""
theorem save {{P : VA → Prop}} {args}{bind(params)}
    (p : VA) (alloc : sp - {n}#64 = p) (scope : SpanAt P p {n} 16){outside} :
    Saved {saved_view} p g := by
  have bottom : b0_sp_1 {xs} = p{f" + {extra}#64" if extra else ""} := by
"""
    if rows[0].tag == "subImm":
        text += "    simp only [b0_sp_1,subImm_sp_val]\n    exact alloc\n"
    else:
        text += f"    change sp + {2**64-initial}#64 = _\n    bv_omega\n"
    for i,(off,size) in stores.items():
        if off is None:
            continue
        addr = list(_terms(ok[f"hWr_{i}"]))[3]
        text += f"  have addr{i} : {addr} = p + {off}#64 := by\n"
        if i == 0:
            text += "    exact bottom\n" if extra else "    rw [BitVec.add_zero]; exact bottom\n"
        else:
            text += f"    change b0_sp_1 {xs} + {off-extra}#64 = _\n    rw [bottom]\n"
            if extra:
                text += "    bv_omega\n"
        text += f"  have span{i} : SpanAt P (p + {off}#64) {size} 8 := scope.subspan {off} (by decide) rfl (by decide) (by decide)\n"
    text += "  constructor\n"
    ne = "    rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]\n"
    def updates(i):
        row = rows[i]
        if row.tag.startswith("st") or (row.tag in ("subImm","addImm") and row.fields[1]==31):
            return 0
        return 2 if row.tag.startswith("ldp") else 1
    for j, regs in saves.items():
        text += "  · simp only [block0_out]\n" if k else "  · skip\n"
        for i in reversed(stores):
            text += f"    unfold b0_V_{i+1}\n"
            if stores[i][0] is None:
                text += f"    apply Spill.keep _ span{j} write{i} apart{i}_{j}\n"
                continue
            text += f"    rw [addr{i}]\n"
            if i == j:
                break
            text += f"    apply Spill.keep _ span{j} span{i} (Apart.slices scope {stores[i][0]} {stores[j][0]} (by decide) (by decide))\n"
        if len(regs)==1:
            text += f"    rw [show LoadStore.StrImmU.dsz ⟨{', '.join(map(str,rows[j].fields))}⟩ = 64 by decide]\n"
        text += "    rw [storeData_64_onGpr _ _ (by decide)]\n"*len(regs)
        for i in reversed(range(j)):
            if updates(i):
                text += f"    unfold b0_g_{i+1}\n" + ne*(updates(i)*len(regs))
        text += "    exact Spill.store (by decide)\n"
    text += f"""
theorem Saved.carry {{P : VA → Prop}} {{s u t : State}} {{snap : StateSnap}}
    {{p dst stack : VA}} {{depth width a : Nat}} {{entry : Vector VA 31}}
    (h : Saved snap.V p entry) (atU : atSnap s snap u)
    (mem : Mapped P t) (scope : SpanAt P p {n} 16)
    (output : SpanAt P dst width a) (budget : SpanAt P stack depth 16)
"""
    slots = ""
    for j in saves:
        x,w = stores[j]
        slots += f"    (out{j} : Apart dst width (p + {x}#64) {w}) (stk{j} : Apart stack depth (p + {x}#64) {w})\n"
    text += slots + """    (frame : ∀ x, Untagged x → ¬ InFoot dst width x → ¬ InFoot stack depth x →
      el0ReadByte? t x = el0ReadByte? u x) :
    Saved (el0ReadByte? (seeReset t)) p entry := by
  constructor
"""
    for j in saves:
        text += f"  · exact h.slot{j}.carry atU mem (scope.subspan (d := 8) {stores[j][0]} (by decide) rfl (by decide) (by decide)) output budget out{j} stk{j} frame\n"
    text += f"""
theorem Saved.resume {{E : Env}} {{P : VA → Prop}} {{s u t : State}} {{snap : StateSnap}}
    {{p dst stack : VA}} {{depth a : Nat}} {{entry : Vector VA 31}}
    (h : Saved snap.V p entry) (atU : atSnap s snap u)
    (child : Returns E P dst stack depth u t) (scope : SpanAt P p {n} 16)
    (output : SpanAt P dst 32 a) (budget : SpanAt P stack depth 16)
"""
    text += slots.replace("dst width", "dst 32")
    text += "    : Saved (el0ReadByte? (seeReset t)) p entry :=\n"
    text += "  h.carry atU child.mem scope output budget "
    text += " ".join(f"out{j} stk{j}" for j in saves) + " child.frame\n"
    ok, params = fields[k]
    # Explicit Fin indices avoid repeating implicit getElem bound searches
    # throughout the write separation hypotheses of long epilogues.
    def value(r):
        return f"(entry.get ⟨{r}, by decide⟩)"
    repl = {}
    for i,j in loads.items():
        labels = ["d"] if len(saves[j])==1 else ["lo","hi"]
        repl.update({f"{lab}_{i}":value(r) for lab,r in zip(labels,saves[j])})
    def sub(expr):
        return re.sub(r"\b(?:d|lo|hi)_\d+\b",lambda m:repl.get(m[0],m[0]),expr)
    xs = sub(" ".join(["base g sp fl V", *(v for v,_ in params)]))
    decl = f"{args} (entry : Vector VA 31)" + bind([(v,t) for v,t in params if v not in repl])
    view0 = "V" if k else f"(b0_V_{max(stores)+1} {xs})"
    bottom = "sp" if k else f"(b0_sp_1 {xs})"
    text += f"""
theorem Saved.reads {{P : VA → Prop}} {{s : State}} {decl}
    (h : Saved {view0} {bottom} entry) (mem : Mapped P s) (scope : SpanAt P {bottom} {n} 16)
"""
    for i,w in writes.items():
        if i >= max(loads):
            continue
        addr = sub(list(_terms(ok[f"hWr_{i}"]))[3])
        text += f"    (write{i} : SpanAt P {addr} {w} {width(rows[i])})\n"
        for z,j in loads.items():
            if i < z:
                x,slot_size = stores[j]
                text += f"    (apart{i}_{j} : Apart {addr} {w} ({bottom} + {x}#64) {slot_size})\n"
    reads = []
    for i,j in loads.items():
        view,addr = map(sub,list(_terms(ok[f"hRead_{i}"]))[2:4])
        reads.append(f"ReadOK s {view} {addr} {stores[j][1]} {data[j]}")
    text += "    : " + " ∧\n      ".join(reads) + " := by\n"
    if len(loads) > 1:
        text += "  refine ⟨" + ",".join(["?_"]*len(loads)) + "⟩\n"
    for i,j in loads.items():
        x,w = stores[j]
        view,addr = map(sub,list(_terms(ok[f"hRead_{i}"]))[2:4])
        text += f"""  · have span : SpanAt P ({bottom} + {x}#64) {w} 8 := scope.subspan {x} (by decide) rfl (by decide) (by decide)
    have atSlot : {addr} = {bottom} + {x}#64 := by """
        if split:
            rel = f"b{k}_sp_{split[1]+1}"
            add = "" if rows[i].tag=="ldpPost" else f" + {x-extra}#64"
            text += f"\n      change {rel} {xs}{add} = _\n      unfold {rel}\n      rw [addImm_sp_val]\n      bv_omega\n"
        else:
            text += "rw [BitVec.add_zero]\n" if rows[i].tag=="ldpPost" else "rfl\n"
        text += "    rw [atSlot]\n    apply Spill.read _ mem span\n"
        for z in reversed(writes):
            if z < i:
                text += f"    unfold b{k}_V_{z+1}\n    apply Spill.keep _ span write{z} apart{z}_{j}\n"
        text += f"    exact h.slot{j}\n"
    out = f"(block{k}_out {xs})"
    eqs = [f"{out}.g[{r}] = {value(r)}" for j in loads.values() for r in saves[j]]
    eqs.append(f"{out}.sp = sp + {n}#64" if k else f"{out}.sp = sp")
    text += f"\ntheorem restore {decl} :\n    " + " ∧\n    ".join(eqs) + " := by\n"
    text += f"  simp only [block{k}_out]\n  refine ⟨" + ",".join(["?_"]*len(eqs)) + "⟩\n"
    for i,j in loads.items():
        for pos,r in enumerate(saves[j]):
            proof = ""
            for z in reversed(range(i,last.end)):
                if updates(z):
                    proof += f"    unfold b{k}_g_{z+1}\n" + ne*(updates(z) if z>i else len(saves[j])-1-pos)
            proof += "    rw [getElem_setIfInBounds_eq _ (by decide)]\n"
            if len(saves[j])==1:
                proof += "    exact loadVal_64_id _\n"
            text += "  · " + proof.lstrip()
    text += f"  · unfold b{k}_sp_{last.end}\n"
    if not k:
        text += f"    change sp + {2**64-initial}#64 + {initial}#64 = sp\n    bv_omega\n"
    elif split:
        text += f"    change b{k}_sp_{split[1]+1} {xs} + {initial}#64 = _\n    unfold b{k}_sp_{split[1]+1}\n    rw [addImm_sp_val]\n    bv_omega\n"
    else:
        text += "    rw [addImm_sp_val]; rfl\n" if rows[last.end-1].tag=="addImm" else "    rfl\n"
    return text + f"end {ns}\nend\n"


def render_spills(kernel, starts, specs, *, roots):
    """Return just the spill modules relative to Function/ for isolated builds.

    Validate the full schedule, but do not require the child bindings or loop
    invariants used by the joint renderer. Both paths consume the same fields.
    """
    from .function_prefix import fields_for
    from .function_schedule import schedules

    plans = schedules(kernel, starts, specs)
    roots = tuple(roots)
    require(roots and len(set(roots)) == len(roots) and set(roots) <= plans.keys(),
            "expected distinct scheduled roots")
    files = {}
    for sym in roots:
        plan, rows = plans[sym], kernel.rows[sym]
        fields = fields_for(plan, rows, starts[sym])
        name = f"Card/CTKernel/Standalone/{_camel_name(sym)}Spills.lean"
        require(name not in files, f"duplicate module {name}")
        files[name] = emit_spills(plan, rows, fields)
    return files
