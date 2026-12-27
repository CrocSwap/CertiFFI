# SPDX-License-Identifier: Apache-2.0
"""Supply recorded prefixes with current-view pair loads and proven store slices."""
from .program import program
from .function_entry import lean_header, _camel_name, require
from .record_segments import _terms
import re
from .emit_block import render_blocks
from .render import EmitConfig, Span


def fields_for(plan, rows, addr, *, records=None, segment_body=False, body_only=False):
    spec = plan.spec
    name = _camel_name(spec.symbol)
    span = Span(name, spec.symbol, len(rows), len(rows), name+"Text", spec.symbol, "")
    ns = program().function+".CTKernel.Gen"
    fields = {}
    render_blocks(EmitConfig(ns=ns, import_prefix=ns, static_import="", static_open=""),
                  span, addr, rows, records=records, snapshot_fields=fields, segment_body=segment_body,
                  body_only=body_only)
    return fields


def emit_prefix(plan, rows, block, fields, *, leaf=None, isolated=False, keep_pair=False, raw=False):
    """The initial register bindings and current view are supplied by Ready."""
    spec = plan.spec
    name = _camel_name(spec.symbol)
    k = block.idx
    start = block.start
    end = block.end - int(block.kind != "fall")
    own = plan.depth - spec.frame
    require(start == 0, "need intermediate frame")
    split = None
    if plan.calls and rows[0].tag == "stpPre":
        from .function_binding import split_stack
        split = split_stack(rows, block, plan.depth, spec.frame)
        if split:
            # The first allocation holds the saves. The second reserves locals.
            own = split[1]
    ns = f"{program().card}.Standalone.{name}" + (".LiveLeaf" if isolated else "")
    record = "LiveRecord" if isolated else "Record"
    ok, params = fields[k]
    vals = [n for n, _ in params]
    actual = "base s.regs.gpr s.regs.SP_EL0 none (el0ReadByte? (seeReset s))"
    xs = " ".join([actual, *vals])
    exists = f" ({' '.join(vals)} : VA)" if vals else ""
    header = lean_header().replace(f"public import {program().card}.WindowFacts",
        f"public import {program().card}.Standalone.{name}Entry\n"
        f"public import {program().gen}.{name}{record}{k}\n"
        f"public import {program().kernel}.EC.BlockGlue\n"
        f"public import {program().card}.StoppedPlacement\npublic import {program().card}.SavedPair\n"
        "public import CertiFFI.Card.Entry.AccessSpan")
    save = [i for i in range(start, end) if rows[i].tag in ("stp", "stpPre")
            and rows[i].fields[2:] == (30, 31, 29)]
    if leaf:
        if not keep_pair:
            save = []
        header = header.replace("public import CertiFFI.Card.Entry.AccessSpan",
                                "public import CertiFFI.Card.Entry.AccessSpan\n"
                                "public import CertiFFI.Card.Entry.RecordedContract")
    require((leaf and not keep_pair) or len(save) == int(bool(spec.frame)), "expected one FP/LR save in a framed prefix")
    extra = ""
    if save:
        at, = save
        slot = own + (0 if rows[at].tag == "stpPre" else rows[at].fields[1] * 8)
        extra = f" ∧\n      SavedPair (block{k}_out {xs}).V (a.stack + {slot}#64) s.regs.gpr[29] a.lr"
    framed = getattr(leaf, "pair_frame", False)
    if raw:
        require(save and not framed and slot == 0 and plan.depth == 16, "expected one saved pair")
        extra += """ ∧
      (∀ i (hi : i < 29), 19 ≤ i → t.regs.gpr[i]'(by omega) = s.regs.gpr[i]'(by omega))"""
    if framed or raw:
        stack = "¬ InFoot a.stack 16 q → " if raw else ""
        extra += " ∧\n      (∀ q, Untagged q → ¬ InFoot a.p0 32 q → " + stack + "el0ReadByte? t q = el0ReadByte? s q)"
    widths = getattr(leaf, "widths", ())
    width = f"Indexed.width{name} i" if widths else "8"
    if widths:
        header = header.replace("public import CertiFFI.Card.Entry.AccessSpan",
                                f"public import {program().card}.Standalone.{name}IndexedRows\n"
                                "public import CertiFFI.Card.Entry.AccessSpan")
    limit = str(end) if leaf else f"{name}.count"
    text = header + f"""
namespace {ns}
open {name}Blocks {name}Records EC IsaWitness.Std.Translate
open CertiFFI.Card.Entry CertiFFI.Card.Rules.Release.Export KitMem IsaWitness.Release.Export.KitMem SvebM1b
open IsaWitness.Forms.Impl.Forms

theorem prefix{k} {{E : Env}} {{P : VA → Prop}} {{a : Args}} {{s : State}} {{plan : AccessPlan}}
    (h : Ready E P a s) (base : VA) (good : E.Safe) (det : CodeDet E.code)
    (code : CodeAt E base) (atPC : At E (pcAt base {start}) s)
    (placed : ∀ i < {limit}, plan (pcAt base i) = some ({name}.operands i,{width})) :
    ∃{exists} (t : State), Run E {end-start} s t ∧ At E (pcAt base {end}) t ∧
      atSnap s (block{k}_out {xs}) t ∧ Recorded plan E P {end-start} s t ∧
      Filled P (block{k}_out {xs}).V{extra} := by
  let g := s.regs.gpr
  let sp := s.regs.SP_EL0
  let fl : Option (BitVec 4) := none
  let V := el0ReadByte? (seeReset s)
  have filled : Filled P V := h.memory.present
"""
    seg_args, terms = [], {}
    stores = []
    copies = {}
    loads = []
    for i in range(start, end):
        row = rows[i]
        rd = f"hRead_{i}" in ok
        wr = f"hWr_{i}" in ok
        if not (rd or wr):
            continue
        require(not split or i < split[0], "prefix memory after second allocation")
        scalar = row.tag in ("ldrU", "strU")
        post = row.tag == "ldpPost"
        pre = row.tag == "stpPre"
        byte = row.tag == "strbU" and bool(widths)
        require(byte or (row.fields[0] == 1 and (row.tag in ("ldp", "stp", "stpPre")
                or (leaf and (post or scalar)))), "expected X access or byte store")
        reg = row.fields[-2]
        if widths and reg != 31 and not any(b.reg == reg for b in spec.buffers):
            reg, copies[i] = leaf.copied_base(i, reg)
        align = widths[i] if widths else 8
        imm = row.fields[1]
        size = 1 if byte else 8 if scalar else 16
        off = row.fields[0] if byte else 0 if post else 8 * (imm if scalar or imm < 64 else imm-128)
        stack = reg == 31
        offset = (plan.depth if pre else own) + off if stack else off
        require(offset >= 0, "outside window")
        if leaf:
            require(not (pre or post) or stack, "non-stack writeback")
            if stack:
                require(own <= offset and offset + size <= plan.depth, "invalid frame slice")
            else:
                buf, = [b for b in spec.buffers if b.reg == reg]
                require(buf.active == "True" and type(buf.size) is int and
                        offset + size <= buf.size and buf.align % align == 0 and
                        (not wr or buf.writable), "invalid data slice")
        src = "h.frame" if stack else f"h.span{reg}"
        ptr = "a.stack" if stack else f"a.p{reg}"
        addr = f"({ptr} + {offset}#64)"
        text += f"  have span{i} : SpanAt P {addr} {size} {align} := {src}.subspan {offset} (by decide) rfl (by decide) (by decide)\n"
        seg_args.append(f"(by rw [addr{i}]; exact span{i})")
        if wr:
            proof = "h.budget.write" if stack else f"h.writeSlice{reg}"
            text += f"  have w{i} := {proof} {offset} {size} (by decide)\n"
            stores.append(i)
            if ok[f"hWr_{i}"].startswith("WriteOK "):
                seg_args.append(f"(by rw [addr{i}]; exact w{i})")
        else:
            view = list(_terms(ok[f"hRead_{i}"]))[2]
            # The block definitions share all load parameters. Later loads
            # cannot occur in this view and reduce away definitionally.
            view = re.sub(r"\b(?:lo|hi|d)_\d+\b", lambda m: m[0] if m[0] in loads else "0#64", view)
            text += f"  have f{i} : Filled P {view} := by\n"
            if stores:
                text += "    simp only [" + ",".join(f"b{k}_V_{z+1}" for z in stores)+"]\n"
                text += f"    iterate {len(stores)} apply Filled.patchAt\n"
            bind = [f"d_{i}"] if scalar else [f"lo_{i}", f"hi_{i}"]
            packed = "packedBytes (n := 8)" if scalar else "pairBytes"
            text += f"""    exact filled
  obtain ⟨{','.join(bind)},bytes{i}⟩ := CT0Decode.{packed} (f := fun j =>
    {view} ({addr} + BitVec.ofNat 64 j)) (fun j hj => f{i} _ (span{i}.covers j hj))
"""
            loads.extend(bind)
        expr = list(_terms(ok[f"hRead_{i}" if rd else f"hWr_{i}"]))[3]
        terms[i] = (expr, addr, reg, off, pre, rd)
    require(loads == vals, "incomplete reads")
    full = " ".join(["base g sp fl V", *vals])
    if spec.frame:
        text += f"  have bottom : b{k}_sp_1 {full} = a.stack + {own}#64 := by\n"
        if rows[start].tag == "subImm":
            text += f"    simp only [b{k}_sp_1,subImm_sp_val,sp,h.sp]\n    change a.stack + {plan.depth}#64 - {spec.frame}#64 = _\n    bv_omega\n"
        else:
            text += f"    simp only [b{k}_sp_1,sp,h.sp,BitVec.add_assoc]\n    rfl\n"
    for i, (expr, addr, reg, off, pre, rd) in terms.items():
        text += f"  have addr{i} : {expr} = {addr} := by\n"
        if pre or rows[i].tag == "ldpPost":
            text += "    exact bottom\n"
        elif reg == 31:
            text += f"    change b{k}_sp_1 {full} + {off}#64 = _\n    rw [bottom,BitVec.add_assoc]\n    rfl\n"
        else:
            text += "    rw [baseOf_gpr _ _ _ (by decide)]\n"
            if leaf:
                text += copies[i] if i in copies else leaf.preserve(i, reg, off)
            for z in range(i-1, start-1, -1) if not leaf else ():
                prev = rows[z]
                if prev.tag.startswith("st") or (prev.tag in ("subImm", "addImm") and prev.fields[1] == 31):
                    continue
                text += f"    unfold b{k}_g_{z+1}\n"
                writes = 2 if prev.tag == "ldp" else 1
                text += "    rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]\n" * writes
            text += f"    change s.regs.gpr[{reg}] + {off}#64 = _\n    rw [h.reg{reg}]\n"
    text += f"  have ok : Block{k}Ok E s {full} := by\n    constructor\n"
    for field in ok:
        kind, num = field.split("_")
        i = int(num)
        _, _, reg, off, pre, rd = terms[i]
        if kind == "hSp":
            if rows[i].tag == "ldpPost":
                text += f"    · rw [bottom]; exact h.budget.alignBits {own//16} (by decide)\n"
            elif pre:
                text += f"    · unfold sp; rw [h.sp]; exact h.budget.alignBits {plan.depth//16} (by decide)\n"
            else:
                text += f"    · intro _; rw [bottom]; exact h.budget.alignBits {own//16} (by decide)\n"
            continue
        if kind == "hRead":
            proof = f"⟨bytes{i},fun j hj => h.memory.normal _ (span{i}.covers j hj),span{i}.low⟩"
        elif kind == "hWr":
            proof = f"w{i}" + (".toWriteOK" if ok[field].startswith("WriteOK ") else "")
        elif kind == "hAl":
            proof = f"h.budget.align16_at {own//16}" if pre else f"beq_iff_eq.mpr span{i}.aligned"
        else:
            raise ValueError(field)
        text += f"    · rw [addr{i}]; exact {proof}\n"
    segment = f"seg{k}Body E good det s s" if leaf else f"seg{k} E good det s"
    place = "(fun j hj => placed (0+j) (by omega))" if leaf else "placed"
    aligner = f"Indexed.width{name}" if widths else "(fun _ => 8)"
    positive = "(fun _ _ => by decide)"
    if widths:
        positive = (f"(fun i hi => (by decide +kernel : ∀ j : Fin {len(widths)}, "
                    f"0 < Indexed.width{name} j.val) ⟨i,hi⟩)")
    text += f"""  obtain ⟨t,r,cur,out,log⟩ := {segment} {full} code ok atPC
    ⟨.refl _,rfl,rfl,True.intro,fun _ _ => rfl⟩ plan {aligner} {place} {positive} P
    """+"\n    ".join(seg_args)+f"""
  have fill : Filled P (block{k}_out {full}).V := by
    simp only [block{k}_out,""" + ",".join(f"b{k}_V_{i+1}" for i in stores) + f"""]
    iterate {len(stores)} apply Filled.patchAt
    exact filled
"""
    result = vals + ["t", "r", "cur", "out", "log", "fill"]
    if save:
        text += f"  have saved : SavedPair (block{k}_out {full}).V (a.stack + {slot}#64) s.regs.gpr[29] a.lr := by\n"
        text += "    simp only [block0_out]\n"
        for i in reversed(stores):
            text += f"    unfold b{k}_V_{i+1}\n    rw [addr{i}]\n"
            if i == at:
                break
            _, _, reg, off, _, _ = terms[i]
            if reg == 31:
                sep = f"Apart.slots h.frame {own+off} {slot} (by decide) (by decide)"
            else:
                sep = f"Apart.windows h.apart{reg}.flip h.span{reg} h.frame {off} {slot} (by decide)"
            text += f"    apply SavedPair.keep _ span{at} span{i} ({sep})\n"
        text += """    rw [← h.lr,storeData_64_onGpr _ _ (by decide),storeData_64_onGpr _ _ (by decide)]
"""
        for i in reversed(range(start, at)):
            if rows[i].tag in ("stp","subImm"):
                continue
            text += f"    unfold b{k}_g_{i+1}\n"
            text += "    rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]\n" * (4 if rows[i].tag == "ldp" else 2)
        text += "    exact SavedPair.store\n"
        result.append("saved")
    if raw:
        from .function_leaf import _writes
        text += """  have kept : ∀ i (hi : i < 29), 19 ≤ i →
      t.regs.gpr[i]'(by omega) = s.regs.gpr[i]'(by omega) := by
    intro i hi ge
    rw [out.2.1]
"""
        for idx, n in reversed(_writes(rows, end)):
            text += f"    unfold b0_g_{idx}\n"
            # Conditional instructions expose Rd through a decoder projection.
            dest = f"change {rows[idx-1].word & 31} ≠ i; " if n == 1 else ""
            text += f"    rw [getElem_setIfInBounds_ne _ (by omega) (by {dest}omega)]\n" * n
        result.append("kept")
    if framed or raw:
        stack = "¬ InFoot a.stack 16 q → " if raw else ""
        text += f"""
  have same : ∀ q, Untagged q → ¬ InFoot a.p0 32 q → {stack}el0ReadByte? t q = el0ReadByte? s q := by
    intro q low miss{" scratch" if raw else ""}
    letI := IsaWitness.Release.Export.SveV1Closed.step_StepFacts
    rw [← IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset t,out.2.2.2.2 q low,
      ← IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset s]
    change b{k}_V_{stores[-1]+1} {full} q = V q
"""
        for i in reversed(stores):
            _, _, reg, off, pre, _ = terms[i]
            require(not raw or (reg in (0,31) and rows[i].tag in ("stp","stpPre")), "expected pair store")
            if pre:
                off += plan.depth
            ptr, away = ("a.stack", "scratch") if reg == 31 else ("a.p0", "miss")
            text += f"""    have no{i} : ¬ EC.InRange ({ptr} + {off}#64) 16 q := by
      rintro ⟨j,hj,eq⟩
      exact disj_sub_window (off := {off}) (subSize := 16) (by decide) {away}
        ⟨j,hj,by rw [eq]; rfl⟩
    unfold b{k}_V_{i+1}
    rw [addr{i},patch_outside no{i}]
"""
        text += "    <;> rfl\n"
        result.append("same")
    text += f"  exact ⟨{','.join(result)}⟩\n"
    if leaf:
        text = leaf.finish(text, name, end)
    return text + f"end {ns}\nend\n"
